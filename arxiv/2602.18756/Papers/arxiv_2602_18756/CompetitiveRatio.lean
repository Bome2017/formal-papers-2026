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

public import Papers.arxiv_2602_18756.CompetitiveRatioBasic
public import Papers.arxiv_2602_18756.Defs
public import Papers.arxiv_2602_18756.GammaExpansion
public import Papers.arxiv_2602_18756.Prophet
public import Papers.arxiv_2602_18756.ValueAsymptotics

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Asymptotic Competitive Ratios, Large-`k` Expansions, and Counterexamples

Instance-dependent asymptotic competitive ratios `dpACR` (`thm:acr-dp`, covering `γ < 1` and
`γ = 1` with finite mean) and `ceACR` (`thm:acr-ce`, on `γ < 1`), single-unit formulas, uniform
large-`k` expansions and worst-case bounds (`prop:dp-large-k`, `cor:dp-large-k`, `prop:ce-large-k`,
`cor:ce-large-k`), tightness at `γ = 1/2`, Pareto `γ ≥ 1` non-integrability counterexample, and
exact CE asymptotics for the finite-mean `γ = 1` counterexample `logSqParetoMeasure`
(`arXiv:2602.18756`).
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped BigOperators

/-! ### 1. DP Asymptotic Competitive Ratio (`thm:acr-dp`) and `γ ≥ 1` Counterexample -/

private lemma paretoMeasure_inv_properties {γ : ℝ} (hγ : 0 < γ) :
    let μ := paretoMeasure 1 (1 / γ)
    IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ) := by
  have hα : 0 < 1 / γ := one_div_pos.mpr hγ
  refine ⟨isProbabilityMeasure_paretoMeasure one_pos hα, ?_, ?_⟩
  · rw [show Set.Iio (0 : ℝ) = {x | ¬ (0 ≤ x)} by ext x; simp, ← ae_iff]
    filter_upwards [ae_paretoMeasure_mem_Ici (1 : ℝ) (1 / γ)] with x hx
    linarith [show (1 : ℝ) ≤ x from hx]
  · have hdoa := inMaxDomainOfAttraction_paretoMeasure (x₀ := 1) (α := 1 / γ) one_pos hα
    rwa [inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure _ hα
      one_pos 0, show (1 / γ)⁻¹ = γ by simp] at hdoa

private lemma ae_nonneg_pi {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ i : Fin n, 0 ≤ x i := by
  rw [ae_all_iff]; intro i; rw [ae_iff]
  rw [show {x : Fin n → ℝ | ¬ (0 ≤ x i)} = Function.eval i ⁻¹' Set.Iio 0 by ext x; simp,
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet, h0]

private lemma tendsto_div_prophetValue_of_cases (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) (V : Measure ℝ → ℕ → ℕ → ℝ) (seq formula : ℝ → ℕ → ℝ)
    (hweibull : ∀ xStar : ℝ, γ < 0 → rightEndpoint μ = (xStar : EReal) →
      Tendsto (fun n : ℕ ↦ V μ n k) atTop (𝓝 ((k : ℝ) * xStar)))
    (hgumbel : γ = 0 →
      Tendsto (fun n : ℕ ↦ V μ n k / ((k : ℝ) * evtQuantile μ n)) atTop (𝓝 1))
    (hfrechet : 0 < γ →
      Tendsto (fun n : ℕ ↦ V μ n k / evtQuantile μ n) atTop (𝓝 (seq γ k)))
    (hrel : 0 < γ →
      seq γ k / (Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k)) = formula γ k) :
    Tendsto (fun n : ℕ ↦ V μ n k / prophetValue μ n k) atTop
      (𝓝 (if 0 < γ ∧ γ < 1 then formula γ k else 1)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hneg.le)]
    obtain ⟨xStar, hx_pos, hxStar⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hneg hdoa
    have hlim_ne : (k : ℝ) * xStar ≠ 0 := (mul_pos hk_pos hx_pos).ne'
    have hdiv := (hweibull xStar hneg hxStar).div
      (tendsto_prophetValue_weibull μ h0 hneg hdoa hxStar hk) hlim_ne
    rwa [div_self hlim_ne] at hdiv
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl 0)]
    have hU_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
      tendsto_natCast_atTop_atTop.eventually
        (isSlowlyVarying_evtQuantile_gumbel μ h0 hdoa).eventually_pos
    have hdiv := (hgumbel rfl).div
      (tendsto_prophetValue_div_evtQuantile_gumbel μ h0 hdoa hk) one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr' (hU_pos.mono fun n hUn ↦
      div_div_div_cancel_right₀ (mul_ne_zero hk_pos.ne' hUn.ne') _ _)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos, hγ⟩ h, ← hrel hpos]
    have hden_pos : 0 < Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k) :=
      div_pos (Real.Gamma_pos_of_pos (by linarith))
        (mul_pos (sub_pos.mpr hγ) (Real.Gamma_pos_of_pos hk_pos))
    have hU_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
      ((tendsto_evtQuantile_atTop_of_frechet μ hpos hdoa).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (0 : ℝ))
    have hdiv := (hfrechet hpos).div
      (tendsto_prophetValue_div_evtQuantile_frechet μ h0 hpos hγ hdoa hk) hden_pos.ne'
    exact hdiv.congr' (hU_pos.mono fun n hUn ↦ div_div_div_cancel_right₀ hUn.ne' _ _)


theorem tendsto_dpValue_div_prophetValue (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : γ < 1 ∨ (γ = 1 ∧ Integrable id μ))
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ dpValue μ n k / prophetValue μ n k) atTop (𝓝 (dpACR γ k)) := by
  rcases hγ with hγ_lt | ⟨rfl, hint⟩
  · rw [dpACR_def]
    exact tendsto_div_prophetValue_of_cases μ h0 hγ_lt hdoa hk dpValue dpScaleSeq dpFormula
      (fun _ hneg hx ↦ tendsto_dpValue_weibull μ h0 hneg hdoa hx hk)
      (fun heq ↦ tendsto_dpValue_div_gumbel μ h0 (heq ▸ hdoa) hk)
      (fun hpos ↦ tendsto_dpValue_div_evtQuantile_frechet μ h0 hpos hγ_lt hdoa hk)
      (fun _ ↦ by rw [dpFormula_eq_mul_dpScaleSeq hγ_lt k, div_div_eq_mul_div]; ring)
  · rw [dpACR_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl 1)]
    exact tendsto_dpValue_div_prophetValue_gamma_one μ h0 hint hdoa hk

theorem dpACR_one (γ : ℝ) :
    dpACR γ 1 = if 0 < γ ∧ γ < 1 then (1 - γ) ^ (-γ) / Real.Gamma (1 - γ) else 1 := by
  rw [dpACR_def]; split_ifs with h
  · have h1γ : 0 < 1 - γ := sub_pos.mpr h.2
    rw [dpFormula_def, dpSeq_one, Nat.cast_one, Real.Gamma_one, mul_one, mul_one,
      show (1 : ℝ) + 1 - γ = (1 - γ) + 1 by ring, Real.Gamma_add_one h1γ.ne',
      Real.rpow_sub h1γ, Real.rpow_one, Real.rpow_neg h1γ.le]
    field_simp [h1γ.ne', (Real.Gamma_pos_of_pos h1γ).ne', (Real.rpow_pos_of_pos h1γ γ).ne']
  · rfl

theorem dpACR_le_one (γ : ℝ) (hγ : γ < 1) (k : ℕ) (hk : 1 ≤ k) : dpACR γ k ≤ 1 := by
  by_cases hγ0 : 0 < γ
  · obtain ⟨_, h0, hdoa⟩ := paretoMeasure_inv_properties hγ0
    let μ := paretoMeasure 1 (1 / γ)
    have hint : Integrable id μ :=
      (integrable_id_paretoMeasure_iff one_pos (one_div_pos.mpr hγ0)).mpr (one_lt_one_div hγ0 hγ)
    have hnn : ∀ n : ℕ, 0 ≤ prophetValue μ n k := fun n ↦ by
      rw [prophetValue_def]; refine integral_nonneg_of_ae ?_
      filter_upwards [ae_nonneg_pi h0] with x hx
      rw [prophetSampleSum_def]
      exact Finset.sum_nonneg fun j _ ↦ by rw [TauCeti.orderStatistic_def]; exact hx _
    exact le_of_tendsto (tendsto_dpValue_div_prophetValue μ h0 (Or.inl hγ) hdoa hk)
      (Eventually.of_forall fun n ↦ div_le_one_of_le₀ (dpValue_le_prophetValue μ h0 hint n k)
        (hnn n))
  · rw [dpACR_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hγ0]

private lemma gamma_le_rpow_sub_one {x : ℝ} (hx : 1 ≤ x) : Real.Gamma x ≤ x ^ (x - 1) := by
  have key : ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → y ≤ n + 2 → Real.Gamma y ≤ y ^ (y - 1) := fun n ↦ by
    induction n with
    | zero =>
        intro y hy1 hy2; simp only [Nat.cast_zero, zero_add] at hy2
        have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
          (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by linarith) (by linarith)
          (by ring : 2 - y + (y - 1) = 1)
        rw [show (2 - y) • (1 : ℝ) + (y - 1) • (2 : ℝ) = y by simp [smul_eq_mul]; ring] at hconv
        simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one] at hconv
        exact (by linarith : Real.Gamma y ≤ 1).trans (Real.one_le_rpow hy1 (by linarith))
    | succ n ih =>
        intro y hy1 hy2
        rcases le_or_gt y (n + 2) with hle | hgt
        · exact ih y hy1 hle
        · have hy1_pos : 0 < y - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have ih_y := ih (y - 1) (by linarith) (by push_cast at hy2; linarith)
          nth_rw 1 [show y = (y - 1) + 1 by ring]
          rw [Real.Gamma_add_one hy1_pos.ne']
          calc (y - 1) * Real.Gamma (y - 1)
              ≤ (y - 1) * (y - 1) ^ ((y - 1) - 1) := mul_le_mul_of_nonneg_left ih_y hy1_pos.le
            _ = (y - 1) ^ (y - 1) := by
                rw [mul_comm, ← Real.rpow_add_one hy1_pos.ne', sub_add_cancel]
            _ ≤ y ^ (y - 1) := Real.rpow_le_rpow hy1_pos.le (by linarith) hy1_pos.le
  exact key ⌊x⌋₊ x hx (by have := Nat.lt_floor_add_one x; linarith)

theorem dpACR_one_eq_min (γ : ℝ) (hγ : γ < 1) :
    dpACR γ 1 = min ((1 - γ) ^ (-γ) / Real.Gamma (1 - γ)) 1 := by
  rw [dpACR_one]; split_ifs with h
  · have hle := dpACR_le_one γ hγ 1 le_rfl
    rw [dpACR_one, ite_eq_left_iff.mpr fun hc ↦ absurd h hc] at hle
    exact (min_eq_left hle).symm
  · have hγ0 : γ ≤ 0 := not_lt.mp fun hp ↦ h ⟨hp, hγ⟩
    have hG := gamma_le_rpow_sub_one (by linarith : 1 ≤ 1 - γ)
    rw [show (1 - γ) - 1 = -γ by ring] at hG
    exact (min_eq_right ((one_le_div (Real.Gamma_pos_of_pos (by linarith))).mpr hG)).symm

theorem acr_dp_ge_one_counterexample {γ : ℝ} (hγ : 1 ≤ γ) :
    let μ := paretoMeasure 1 (1 / γ)
    IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ) ∧ ¬ Integrable id μ ∧
    ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ¬ Integrable (prophetSampleSum n k) (Measure.pi fun _ ↦ μ) ∧
      ∫⁻ x, ENNReal.ofReal (prophetSampleSum n k x) ∂(Measure.pi fun _ ↦ μ) = ⊤ := by
  obtain ⟨hprob, h0, hdoa, hnot_int⟩ := prophetValue_pareto_nonintegrable_of_one_le hγ
  dsimp only; let μ := paretoMeasure 1 (1 / γ)
  refine ⟨hprob, h0, hdoa, hnot_int, fun n k hn hk ↦ ?_⟩
  let π : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let i₀ : Fin n := ⟨0, hn⟩
  have hdom_ae : ∀ᵐ x ∂π, 0 ≤ x i₀ ∧ x i₀ ≤ prophetSampleSum n k x := by
    filter_upwards [ae_nonneg_pi h0] with x hx
    refine ⟨hx i₀, ?_⟩
    rw [prophetSampleSum_def]
    let j₀ : Fin (min k n) := ⟨0, lt_min hk hn⟩
    let f : Fin (min k n) → ℝ :=
      fun j ↦ TauCeti.orderStatistic ⟨n - 1 - j.1, by have := j.isLt; omega⟩ x
    have hterm : f j₀ ≤ ∑ j : Fin (min k n), f j := Finset.single_le_sum (f := f)
      (fun j _ ↦ by dsimp [f]; rw [TauCeti.orderStatistic_def]; exact hx _)
      (Finset.mem_univ j₀)
    have hmax : x i₀ ≤ f j₀ := by
      dsimp [f]; rw [TauCeti.orderStatistic_def]
      have hp : (Tuple.sort x).symm i₀ ≤ ⟨n - 1 - j₀.1, by omega⟩ := by
        change ((Tuple.sort x).symm i₀).1 ≤ n - 1 - j₀.1
        have := ((Tuple.sort x).symm i₀).isLt; dsimp [j₀]; omega
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using Tuple.monotone_sort x hp
    exact hmax.trans hterm
  have hnot_sum : ¬ Integrable (prophetSampleSum n k) π := by
    intro hint_sum
    have hdom : Integrable (fun x : Fin n → ℝ ↦ x i₀) π := by
      refine hint_sum.mono' (measurable_pi_apply i₀).aestronglyMeasurable ?_
      filter_upwards [hdom_ae] with x ⟨hx0, hx_le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hx0]
      exact hx_le
    have hint_id : Integrable id μ := by
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ μ) i₀).map_eq]
      exact (integrable_map_measure aestronglyMeasurable_id
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i₀).measurable.aemeasurable).mpr hdom
    exact hnot_int hint_id
  have hlin_top : ∫⁻ x, ENNReal.ofReal (prophetSampleSum n k x) ∂π = ⊤ := by
    have hμ_top : ∫⁻ y : ℝ, ENNReal.ofReal y ∂μ = ⊤ := by
      by_contra hne
      have hfin : ∫⁻ y : ℝ, ‖y‖ₑ ∂μ < ⊤ := by
        have hae : ∀ᵐ y ∂μ, ‖y‖ₑ = ENNReal.ofReal y := by
          have hy_nn : ∀ᵐ y ∂μ, 0 ≤ y := by
            rw [ae_iff]; convert h0 using 2; ext y; simp
          filter_upwards [hy_nn] with y hy
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
        rw [lintegral_congr_ae hae]
        exact lt_top_iff_ne_top.mpr hne
      exact hnot_int ⟨measurable_id.aestronglyMeasurable, hfin⟩
    have hmap_lin : ∫⁻ x, ENNReal.ofReal (x i₀) ∂π = ⊤ := by
      have hmeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal y) := ENNReal.measurable_ofReal
      rw [← hμ_top, ← (measurePreserving_eval (fun _ : Fin n ↦ μ) i₀).map_eq]
      exact (lintegral_map hmeas (measurable_pi_apply i₀)).symm
    have hle : ∫⁻ x, ENNReal.ofReal (x i₀) ∂π ≤
        ∫⁻ x, ENNReal.ofReal (prophetSampleSum n k x) ∂π :=
      lintegral_mono_ae (hdom_ae.mono fun x ⟨_, hx_le⟩ ↦ ENNReal.ofReal_le_ofReal hx_le)
    rw [hmap_lin] at hle
    exact top_unique hle
  exact ⟨hnot_sum, hlin_top⟩

/-! ### 2. Large-`k` Expansions, Uniform Bounds, and `γ = 1/2` Tightness -/

theorem ceACR_le_dpACR (γ : ℝ) {k : ℕ} (hk : 1 ≤ k) : ceACR γ k ≤ dpACR γ k := by
  rw [ceACR_def, dpACR_def]; split_ifs with h
  exacts [(ceFormula_lt_dpFormula h hk).le, le_rfl]

theorem dpACR_large_k :
    ∃ M : ℝ, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      |dpACR γ k - (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ M / k := by
  obtain ⟨M, hM⟩ := dpFormula_large_k
  exact ⟨M, fun γ hγ k hk ↦ by
    rw [dpACR_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hγ.1, hγ.2⟩ h]; exact hM γ hγ k hk⟩

theorem ceACR_large_k :
    ∃ M' : ℝ, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      |ceACR γ k - (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ M' / k := by
  obtain ⟨M', hM'⟩ := ceFormula_large_k
  exact ⟨M', fun γ hγ k hk ↦ by
    rw [ceACR_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hγ.1, hγ.2⟩ h]; exact hM' γ hγ k hk⟩

private lemma div_le_log_div_eight_mul_eps (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → M / k ≤ (Real.log k / (8 * k)) * ε := by
  let k₀ : ℕ := max 2 ⌈Real.exp (8 * max M 0 / ε)⌉₊
  refine ⟨k₀, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog_ge : 8 * max M 0 / ε ≤ Real.log k := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (2 : ℕ) _).trans hk))
  have h2 : 8 * max M 0 ≤ Real.log k * ε := (div_le_iff₀ hε).mp hlog_ge
  exact (div_le_div_of_nonneg_right (by linarith [le_max_left M 0]) hk_pos.le).trans_eq
    (by ring : ((ε / 8) * Real.log k) / k = (Real.log k / (8 * k)) * ε)

theorem ceACR_ge_worstCase_large_k {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ γ : ℝ, ∀ k : ℕ, k₀ ≤ k →
      1 - (Real.log k / (8 * k)) * (1 + ε) ≤ ceACR γ k := by
  obtain ⟨M', hM'⟩ := ceACR_large_k
  obtain ⟨k₀, hk₂, hkM⟩ := div_le_log_div_eight_mul_eps M' hε
  refine ⟨k₀, by omega, fun γ k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  by_cases hγ : γ ∈ Set.Ioo (0 : ℝ) 1
  · have hM_bd := (abs_le.mp (hM' γ hγ k (by omega))).1; have hM'_le := hkM k hk
    have hc_le : γ * (1 - γ) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (γ - 1 / 2)]
    have hlead : γ * (1 - γ) / 2 * (Real.log k / k) ≤ Real.log k / (8 * k) :=
      (mul_le_mul_of_nonneg_right hc_le (div_nonneg hlog_pos.le hk_pos.le)).trans_eq (by ring)
    linarith
  · rw [ceACR_def, ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hc.1, hc.2⟩ hγ]
    linarith [show 0 ≤ (Real.log k / (8 * k)) * (1 + ε) by positivity]

theorem dpACR_ge_worstCase_large_k {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ γ : ℝ, ∀ k : ℕ, k₀ ≤ k →
      1 - (Real.log k / (8 * k)) * (1 + ε) ≤ dpACR γ k := by
  obtain ⟨k₀, hk₀, hce⟩ := ceACR_ge_worstCase_large_k hε
  exact ⟨k₀, hk₀, fun γ k hk ↦ (hce γ k hk).trans (ceACR_le_dpACR γ (hk₀.trans hk))⟩

theorem dpACR_half_tight :
    let μ := paretoMeasure 1 2
    IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 (1 / 2)) ∧
    (∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ ↦ dpValue μ n k / prophetValue μ n k) atTop (𝓝 (dpACR (1 / 2) k))) ∧
    ∀ {ε : ℝ}, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      dpACR (1 / 2) k ≤ 1 - (Real.log k / (8 * k)) * (1 - ε) := by
  have hpareto := paretoMeasure_inv_properties (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at hpareto
  rcases hpareto with ⟨hprob, h0, hdoa⟩
  refine ⟨hprob, h0, hdoa,
    fun k hk ↦ tendsto_dpValue_div_prophetValue _ h0 (Or.inl (by norm_num)) hdoa hk,
    fun {ε} hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := dpACR_large_k
  obtain ⟨k₀, hk₂, hkM⟩ := div_le_log_div_eight_mul_eps M hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hM_le := hkM k hk; have hbd := (abs_le.mp (hM (1 / 2) (by norm_num) k (by omega))).2
  have hrew : (1 / 2 : ℝ) * (1 - 1 / 2) / 2 * (Real.log k / k) = Real.log k / (8 * k) := by ring
  linarith

/-! ### 3. CE Asymptotic Competitive Ratio (`thm:acr-ce`) and `γ = 1` Counterexample -/

theorem tendsto_ceValue_div_prophetValue (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ceValue μ n k / prophetValue μ n k) atTop (𝓝 (ceACR γ k)) := by
  rw [ceACR_def]
  exact tendsto_div_prophetValue_of_cases μ h0 hγ hdoa hk ceValue ceSeq ceFormula
    (fun _ hneg hx ↦ tendsto_ceValue_weibull μ h0 hneg hdoa hx hk)
    (fun heq ↦ tendsto_ceValue_div_gumbel μ h0 (heq ▸ hdoa) hk)
    (fun hpos ↦ tendsto_ceValue_div_evtQuantile_frechet μ h0 hpos hγ hdoa hk)
    (fun hpos ↦ by
      rw [ceFormula_eq_mul_ceSeq (by linarith) hγ hk, div_div_eq_mul_div]; ring)

theorem ceACR_one (γ : ℝ) :
    ceACR γ 1 = if 0 < γ ∧ γ < 1 then 1 / ((1 - γ ^ 2) * Real.Gamma (1 - γ)) else 1 := by
  rw [ceACR_def]; split_ifs with h
  · have h1γ : 0 < 1 - γ := sub_pos.mpr h.2
    have hden : 1 - γ ^ 2 ≠ 0 := by nlinarith [h.1, h.2]
    rw [ceFormula_eq_mul_ceSeq (by linarith [h.1]) h.2 le_rfl, ceSeq_one, Nat.cast_one,
      Real.Gamma_one, show (1 : ℝ) + 1 - γ = (1 - γ) + 1 by ring, Real.Gamma_add_one h1γ.ne']
    field_simp [h1γ.ne', (Real.Gamma_pos_of_pos h1γ).ne', hden]
  · rfl

private lemma logSqPareto_evtQuantile_probs {m : ℕ} (hm : 2 ≤ m) :
    let q := evtQuantile logSqParetoMeasure m
    survivalFun logSqParetoMeasure q = 1 / (m : ℝ) ∧
      logSqParetoMeasure.real (Set.Ici q) = 1 / (m : ℝ) := by
  dsimp only; let q := evtQuantile logSqParetoMeasure m
  have hm_pos : (0 : ℝ) < m := by positivity
  have hcdf : cdf logSqParetoMeasure q = 1 - 1 / (m : ℝ) := by
    dsimp [q]; rw [evtQuantile_def]
    exact Measure.cdf_quantile logSqParetoMeasure continuous_cdf_logSqParetoMeasure
      (sub_pos.mpr ((div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : 1 < m))))
      (sub_lt_self 1 (one_div_pos.mpr hm_pos))
  have hS : survivalFun logSqParetoMeasure q = 1 / (m : ℝ) := by rw [survivalFun_def, hcdf]; ring
  have hScont : Continuous (survivalFun logSqParetoMeasure) := by
    rw [funext (survivalFun_def logSqParetoMeasure)]
    exact continuous_const.sub continuous_cdf_logSqParetoMeasure
  have hnoatom : logSqParetoMeasure {q} = 0 :=
    (continuousAt_survivalFun_iff logSqParetoMeasure q).mp hScont.continuousAt
  refine ⟨hS, ?_⟩
  rw [show Set.Ici q = Set.Ioi q ∪ {q} by ext x; simp [le_iff_lt_or_eq, eq_comm],
    measureReal_union (Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦
      ne_of_gt hx1 (Set.mem_singleton_iff.mp hx2)) (measurableSet_singleton q),
    show logSqParetoMeasure.real {q} = 0 by simp [Measure.real, hnoatom], add_zero,
    ← survivalFun_eq_measureReal_Ioi, hS]

private lemma logSqPareto_evtQuantile_lt_nat {m : ℕ} (hm : 2 ≤ m)
    (hq_e2 : Real.exp 2 < evtQuantile logSqParetoMeasure m) :
    evtQuantile logSqParetoMeasure m < m ∧
      evtQuantile logSqParetoMeasure m * Real.log (evtQuantile logSqParetoMeasure m) ^ 2 =
        Real.exp 1 * m := by
  let q := evtQuantile logSqParetoMeasure m
  have hm_pos : (0 : ℝ) < m := by positivity
  have hq_e1 : Real.exp 1 < q := (Real.exp_lt_exp.mpr one_lt_two).trans hq_e2
  have hq_pos : 0 < q := (Real.exp_pos 1).trans hq_e1
  have hlogq_gt2 : 2 < Real.log q := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hq_e2
  have hS := (logSqPareto_evtQuantile_probs hm).1
  rw [survivalFun_logSqParetoMeasure, ite_eq_right_iff.mpr fun h ↦ absurd hq_e1 (not_lt.mpr h)]
    at hS
  have hprod : q * Real.log q ^ 2 = Real.exp 1 * m := by
    change Real.exp 1 / (q * Real.log q ^ 2) = 1 / (m : ℝ) at hS
    rw [div_eq_div_iff (by positivity) hm_pos.ne', one_mul] at hS; exact hS.symm
  have he4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h1 : Real.exp 1 * q < Real.exp 1 * m := by
    rw [mul_comm (Real.exp 1) q, ← hprod]
    exact mul_lt_mul_of_pos_left (he4.trans (by nlinarith : 4 < Real.log q ^ 2)) hq_pos
  exact ⟨lt_of_mul_lt_mul_left h1 (Real.exp_pos 1).le, hprod⟩

private lemma log_succ_le_add_inv {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hstep := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n)
  rw [Real.log_div (by positivity) hn_pos.ne'] at hstep
  have : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
  linarith

private lemma tendsto_log_nat_div_succ :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hhi : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_nat))
  have hbd : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ∧
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ 1 + 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact ⟨(one_le_div hlog_pos).mpr (Real.log_le_log (by positivity) (by push_cast; linarith)),
      (div_le_div_of_nonneg_right (log_succ_le_add_inv (by omega)) hlog_pos.le).trans_eq
        (by field_simp [hn_pos.ne', hlog_pos.ne'])⟩
  have hinv := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
  have h1 := hinv.inv₀ one_ne_zero; rw [inv_one] at h1
  exact h1.congr fun n ↦ inv_div _ _

private lemma tendsto_nat_succ_div_self :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  refine h1.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n hn0 ↦ ?_)
  dsimp only [Function.comp_apply]; push_cast; field_simp [(by positivity : (n : ℝ) ≠ 0)]

private lemma tendsto_log_div_log_evtQuantile_logSqPareto :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / Real.log (evtQuantile logSqParetoMeasure m))
      atTop (𝓝 1) := by
  have hq_top : Tendsto (fun m : ℕ ↦ evtQuantile logSqParetoMeasure m) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet logSqParetoMeasure one_pos
      inMaxDomainOfAttraction_logSqParetoMeasure).comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    exact (h1.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hlo_lim : Tendsto (fun m : ℕ ↦
      Real.log ((m : ℝ) / Real.log (m : ℝ) ^ 2) / Real.log (m : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hloglog.const_mul 2)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ((eventually_ge_atTop (3 : ℕ)).mono fun m hm3 ↦ ?_)
    have hL : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    dsimp only; rw [Real.log_div (by positivity) (sq_pos_of_pos hL).ne', Real.log_pow]
    push_cast; field_simp [hL.ne']
  have hbounds : ∀ᶠ m : ℕ in atTop,
      Real.log ((m : ℝ) / Real.log (m : ℝ) ^ 2) / Real.log (m : ℝ) ≤
        Real.log (evtQuantile logSqParetoMeasure m) / Real.log (m : ℝ) ∧
      Real.log (evtQuantile logSqParetoMeasure m) / Real.log (m : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (3 : ℕ),
      hq_top.eventually (eventually_gt_atTop (Real.exp 2))] with m hm3 hq_e2
    have hm_pos : (0 : ℝ) < m := by positivity
    have hL : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    obtain ⟨hqm, hprod⟩ := logSqPareto_evtQuantile_lt_nat (by omega) hq_e2
    have hq_pos : 0 < evtQuantile logSqParetoMeasure m := (Real.exp_pos 2).trans hq_e2
    have hlogq : 0 < Real.log (evtQuantile logSqParetoMeasure m) :=
      Real.log_pos ((Real.one_lt_exp_iff.mpr two_pos).trans hq_e2)
    have hq_ge : (m : ℝ) / Real.log (m : ℝ) ^ 2 < evtQuantile logSqParetoMeasure m := by
      have h1 : (m : ℝ) < Real.exp 1 * m :=
        lt_mul_of_one_lt_left hm_pos (Real.one_lt_exp_iff.mpr one_pos)
      have h2 : Real.exp 1 * m < evtQuantile logSqParetoMeasure m * Real.log m ^ 2 := by
        rw [← hprod]
        exact mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ (Real.log_lt_log hq_pos hqm) hlogq.le two_ne_zero) hq_pos
      exact (div_lt_iff₀ (sq_pos_of_pos hL)).mpr (h1.trans h2)
    exact ⟨div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos hm_pos (sq_pos_of_pos hL)) hq_ge.le) hL.le,
      (div_le_one hL).mpr (Real.log_le_log hq_pos hqm.le)⟩
  have hrat_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  have hinv := hrat_lim.inv₀ one_ne_zero; rw [inv_one] at hinv
  exact hinv.congr fun m ↦ inv_div _ _

private lemma tendsto_ceValue_diff_logSqPareto :
    Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * ceValue logSqParetoMeasure (n + 1) 1 -
        (n : ℝ) * ceValue logSqParetoMeasure n 1) / (Real.exp 1 * n / Real.log n))
      atTop (𝓝 1) := by
  have hq_top : Tendsto (fun m : ℕ ↦ evtQuantile logSqParetoMeasure m) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet logSqParetoMeasure one_pos
      inMaxDomainOfAttraction_logSqParetoMeasure).comp tendsto_natCast_atTop_atTop
  have hq_div_lim : Tendsto (fun n : ℕ ↦
      evtQuantile logSqParetoMeasure ((n + 1 : ℕ) : ℝ) /
        (Real.exp 1 * ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hhi : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (evtQuantile_nonneg
      logSqParetoMeasure logSqParetoMeasure_Iio_zero (by exact_mod_cast Nat.le_add_left 1 _))
      (by positivity)) ?_ hhi
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      (tendsto_add_atTop_nat 1).eventually evtQuantile_logSqParetoMeasure_le] with n hn2 hq_le
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    exact (div_le_div_of_nonneg_right hq_le (by positivity)).trans_eq
      (by field_simp [Real.exp_ne_zero 1, hn1_pos.ne', hlog_pos.ne'])
  have hsucc_main : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * ceValue logSqParetoMeasure (n + 1) 1 -
        (n : ℝ) * ceValue logSqParetoMeasure n 1) /
        (Real.exp 1 * ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have hlim := hq_div_lim.add
      (tendsto_log_div_log_evtQuantile_logSqPareto.comp (tendsto_add_atTop_nat 1))
    rw [zero_add] at hlim; refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      (hq_top.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop (Real.exp 2))]
      with n hn2 hq_e2
    dsimp only [Function.comp_apply] at hq_e2 ⊢
    let q := evtQuantile logSqParetoMeasure ((n + 1 : ℕ) : ℝ)
    have hq_e1 : Real.exp 1 < q := (Real.exp_lt_exp.mpr one_lt_two).trans hq_e2
    have hq_gt1 : 1 < q := (Real.one_lt_exp_iff.mpr one_pos).trans hq_e1
    have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hrec := ceValue_rec_exact logSqParetoMeasure integrable_id_logSqParetoMeasure n 0
    dsimp only at hrec; rw [Nat.zero_add, ceValue_zero_right, mul_zero, add_zero,
      ceThreshold_eq_evtQuantile_div, Nat.cast_one, div_one] at hrec
    have hIci := (logSqPareto_evtQuantile_probs (by omega : 2 ≤ n + 1)).2
    have htail :
        ∫ u in Set.Ioi q, survivalFun logSqParetoMeasure u = Real.exp 1 / Real.log q := by
      rw [show ∫ u in Set.Ioi q, survivalFun logSqParetoMeasure u =
          Real.exp 1 * ∫ u in Set.Ioi q, u⁻¹ / Real.log u ^ 2 from by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : q < u) ↦ ?_
        rw [survivalFun_logSqParetoMeasure,
          ite_eq_right_iff.mpr fun h ↦ absurd (hq_e1.trans hu) (not_lt.mpr h)]; ring,
        integral_inv_div_log_sq_Ioi hq_gt1, div_eq_mul_inv]
    rw [hrec, hIci, htail, show (n : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 by push_cast; ring]
    dsimp only [q] at hlogq_pos ⊢
    field_simp [Real.exp_ne_zero 1, hn1_pos.ne', hlogn1_pos.ne', hlogq_pos.ne']; ring
  have hprod := (hsucc_main.mul tendsto_nat_succ_div_self).mul tendsto_log_nat_div_succ
  rw [one_mul, mul_one] at hprod
  refine hprod.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn2 ↦ ?_)
  have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hlogn1 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
  field_simp [Real.exp_ne_zero 1, (by positivity : (n : ℝ) ≠ 0),
    (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), hlogn, hlogn1]

private lemma tendsto_sq_div_two_log_diff :
    let F : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * Real.log t)
    (∀ m : ℕ, 3 ≤ m → 0 < F ((m + 1 : ℕ) : ℝ) - F m) ∧
      Tendsto (fun m : ℕ ↦ (F ((m + 1 : ℕ) : ℝ) - F m) / ((m : ℝ) / Real.log m))
        atTop (𝓝 1) := by
  let F : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * Real.log t)
  have hlog1 : ∀ m : ℕ, 3 ≤ m →
      1 < Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := fun m hm3 ↦ by
    have hem : Real.exp 1 < (m : ℝ) :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
        (by exact_mod_cast hm3)
    exact ⟨by simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hem,
      Real.log_le_log (by positivity) (by push_cast; linarith)⟩
  have hlo : ∀ m : ℕ, 3 ≤ m →
      ((m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) * (1 - 1 / (2 * Real.log (m : ℝ))) ≤
        F ((m + 1 : ℕ) : ℝ) - F m := fun m hm3 ↦ by
    obtain ⟨hm_gt1, hlog_le⟩ := hlog1 m hm3
    have hm_pos : (0 : ℝ) < m := by positivity
    set L₁ := Real.log (m : ℝ); set L₂ := Real.log ((m + 1 : ℕ) : ℝ)
    have hL1 : 0 < L₁ := zero_lt_one.trans hm_gt1; have hL2 : 0 < L₂ := hL1.trans_le hlog_le
    have hsq_le : (m : ℝ) ^ 2 * L₂ ≤ (m : ℝ) ^ 2 * L₁ + m :=
      (mul_le_mul_of_nonneg_left (log_succ_le_add_inv (by omega)) (sq_nonneg _)).trans_eq
        (by dsimp [L₁]; field_simp [hm_pos.ne'])
    have hnum : 2 * (m : ℝ) * L₁ - m ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * L₁ - (m : ℝ) ^ 2 * L₂ := by
      have hexp : ((m + 1 : ℕ) : ℝ) ^ 2 * L₁ = (m : ℝ) ^ 2 * L₁ + 2 * m * L₁ + L₁ := by
        push_cast; ring
      linarith
    calc ((m : ℝ) / L₂) * (1 - 1 / (2 * L₁))
        = (2 * (m : ℝ) * L₁ - m) / (2 * L₁ * L₂) := by field_simp [hL1.ne', hL2.ne']
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * L₁ - (m : ℝ) ^ 2 * L₂) / (2 * L₁ * L₂) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * L₂) - (m : ℝ) ^ 2 / (2 * L₁) := by
          field_simp [hL1.ne', hL2.ne']
  refine ⟨fun m hm3 ↦ ?_, ?_⟩
  · obtain ⟨hm_gt1, hlog_le⟩ := hlog1 m hm3; have hm_pos : (0 : ℝ) < m := by positivity
    have hL2 : 0 < Real.log ((m + 1 : ℕ) : ℝ) := (zero_lt_one.trans hm_gt1).trans_le hlog_le
    exact lt_of_lt_of_le (mul_pos (div_pos hm_pos hL2)
      (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))) (hlo m hm3)
  · have hlo_lim : Tendsto (fun m : ℕ ↦
        (Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) * (1 - 1 / (2 * Real.log (m : ℝ))))
        atTop (𝓝 1) := by
      have h2 : Tendsto (fun m : ℕ ↦ 1 - 1 / (2 * Real.log (m : ℝ))) atTop (𝓝 1) := by
        simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos))
      simpa only [mul_one] using tendsto_log_nat_div_succ.mul h2
    have hhi_lim : Tendsto (fun m : ℕ ↦ 1 + 1 / (2 * (m : ℝ))) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
    have hbd : ∀ᶠ m : ℕ in atTop,
        (Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) * (1 - 1 / (2 * Real.log (m : ℝ))) ≤
          (F ((m + 1 : ℕ) : ℝ) - F m) / ((m : ℝ) / Real.log m) ∧
        (F ((m + 1 : ℕ) : ℝ) - F m) / ((m : ℝ) / Real.log m) ≤ 1 + 1 / (2 * (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm3
      obtain ⟨hm_gt1, hlog_le⟩ := hlog1 m hm3; have hm_pos : (0 : ℝ) < m := by positivity
      have hL1 : 0 < Real.log (m : ℝ) := zero_lt_one.trans hm_gt1
      have hL2 : 0 < Real.log ((m + 1 : ℕ) : ℝ) := hL1.trans_le hlog_le
      refine ⟨?_, (div_le_iff₀ (div_pos hm_pos hL1)).mpr ?_⟩
      · refine (div_le_div_of_nonneg_right (hlo m hm3)
          (div_nonneg hm_pos.le hL1.le)).trans_eq' ?_
        field_simp [hm_pos.ne', hL1.ne', hL2.ne']
      · have hF_hi : F ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * Real.log (m : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        calc F ((m + 1 : ℕ) : ℝ) - F m
            ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * Real.log (m : ℝ)) - F m := sub_le_sub_right hF_hi _
          _ = (1 + 1 / (2 * (m : ℝ))) * ((m : ℝ) / Real.log (m : ℝ)) := by
              dsimp [F]; push_cast; field_simp [hm_pos.ne', hL1.ne']; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {J n : ℕ} (hJn : J ≤ n) :
    ∑ m ∈ Finset.Ico J n, (f (m + 1) - f m) = f n - f J := by
  induction n, hJn using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

theorem tendsto_ceValue_logSqParetoMeasure_one :
    Tendsto
      (fun n : ℕ ↦ ceValue logSqParetoMeasure n 1 / (Real.exp 1 * n / Real.log n))
      atTop (𝓝 (1 / 2)) := by
  let S : ℕ → ℝ := fun n ↦ (n : ℝ) * ceValue logSqParetoMeasure n 1
  let F : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * Real.log t)
  let G : ℕ → ℝ := fun n ↦ Real.exp 1 * F n
  obtain ⟨hF_pos, hF_lim⟩ := tendsto_sq_div_two_log_diff
  have hrat : Tendsto (fun m : ℕ ↦ (S (m + 1) - S m) / (G (m + 1) - G m)) atTop (𝓝 1) := by
    have hdiv := tendsto_ceValue_diff_logSqPareto.div hF_lim one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ((eventually_ge_atTop (3 : ℕ)).mono fun m hm3 ↦ ?_)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hL : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    dsimp only [Pi.div_apply, S, G, F]; rw [← mul_sub]
    field_simp [Real.exp_ne_zero 1, hm_pos.ne', hL.ne', (hF_pos m hm3).ne']
  have hSG : Tendsto (fun n : ℕ ↦ S n / G n) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := min (ε / 3) 1; have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hrat.eventually (Metric.ball_mem_nhds 1 hδ_pos))
    let J : ℕ := max J₀ 3; let C : ℝ := |S J - (1 + δ) * G J| + |S J - (1 - δ) * G J|
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / (Real.exp 1 / 2 * δ))
    refine ⟨max J N₀, fun n hn ↦ ?_⟩
    have hJn : J ≤ n := (le_max_left _ _).trans hn
    have hNn : N₀ ≤ n := (le_max_right _ _).trans hn
    have hn3 : 3 ≤ n := (le_max_right J₀ 3).trans hJn; have hn_pos : (0 : ℝ) < n := by positivity
    have hstep_bd : ∀ m ∈ Finset.Ico J n,
        (1 - δ) * (G (m + 1) - G m) ≤ S (m + 1) - S m ∧
        S (m + 1) - S m ≤ (1 + δ) * (G (m + 1) - G m) := fun m hm ↦ by
      have hmJ := (Finset.mem_Ico.mp hm).1
      have hd := abs_lt.mp
        (by simpa only [Real.dist_eq] using hJ₀ m ((le_max_left _ _).trans hmJ))
      have hden_pos : 0 < G (m + 1) - G m := by
        dsimp [G]; rw [← mul_sub]
        exact mul_pos (Real.exp_pos 1) (hF_pos m ((le_max_right _ _).trans hmJ))
      exact ⟨(le_div_iff₀ hden_pos).mp (by linarith [hd.1]),
        (div_le_iff₀ hden_pos).mp (by linarith [hd.2])⟩
    have hsum_lo := (Finset.sum_le_sum fun m hm ↦ (hstep_bd m hm).1).trans_eq' (by
      rw [← Finset.mul_sum, sum_Ico_succ_sub G hJn])
    have hsum_hi := (Finset.sum_le_sum fun m hm ↦ (hstep_bd m hm).2).trans_eq (by
      rw [← Finset.mul_sum, sum_Ico_succ_sub G hJn])
    rw [sum_Ico_succ_sub S hJn] at hsum_lo hsum_hi
    have hGn_ge : Real.exp 1 / 2 * n ≤ G n := by
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog_le : Real.log (n : ℝ) ≤ n :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have hFn_ge : (n : ℝ) / 2 ≤ F n := by
        dsimp [F]; rw [show (n : ℝ) / 2 = (n : ℝ) ^ 2 / (2 * n) by field_simp [hn_pos.ne']]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      dsimp [G]; linarith [mul_le_mul_of_nonneg_left hFn_ge (Real.exp_pos 1).le]
    have hGn_pos : 0 < G n := lt_of_lt_of_le (by positivity) hGn_ge
    have hC_lt : C < δ * G n := calc
      C < (n : ℝ) * (Real.exp 1 / 2 * δ) := (div_lt_iff₀
        (by positivity : 0 < Real.exp 1 / 2 * δ)).mp (hN₀.trans_le (Nat.cast_le.mpr hNn))
      _ = δ * (Real.exp 1 / 2 * n) := by ring
      _ ≤ δ * G n := mul_le_mul_of_nonneg_left hGn_ge hδ_pos.le
    have hC1 : S J - (1 + δ) * G J ≤ C :=
      (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hC2 : -C ≤ S J - (1 - δ) * G J := by
      have := neg_abs_le (S J - (1 - δ) * G J)
      dsimp [C]; linarith [abs_nonneg (S J - (1 + δ) * G J)]
    have h2δ : 2 * δ * G n < ε * G n :=
      mul_lt_mul_of_pos_right (by dsimp [δ]; linarith [min_le_left (ε / 3) 1]) hGn_pos
    rw [Real.dist_eq, show S n / G n - 1 = (S n - G n) / G n by field_simp [hGn_pos.ne'],
      abs_div, abs_of_pos hGn_pos, div_lt_iff₀ hGn_pos, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine (hSG.div_const 2).congr' ((eventually_ge_atTop (3 : ℕ)).mono fun n hn3 ↦ ?_)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  dsimp [S, G, F]; field_simp [Real.exp_ne_zero 1, hn_pos.ne', hlogn_pos.ne']

theorem acr_ce_eq_one_finite_mean_counterexample :
    let μ := logSqParetoMeasure
    IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 1) ∧ Integrable id μ ∧
    Tendsto (fun n : ℕ ↦ ceValue μ n 1 / prophetValue μ n 1) atTop (𝓝 (1 / 2)) ∧
    ¬ Tendsto (fun n : ℕ ↦ ceValue μ n 1 / prophetValue μ n 1) atTop (𝓝 (ceACR 1 1)) := by
  have hdiv : Tendsto
      (fun n : ℕ ↦ ceValue logSqParetoMeasure n 1 / prophetValue logSqParetoMeasure n 1)
      atTop (𝓝 (1 / 2)) := by
    have h1 := tendsto_ceValue_logSqParetoMeasure_one.div
      tendsto_prophetValue_logSqParetoMeasure_one one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn2 ↦ ?_)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact div_div_div_cancel_right₀ (by positivity : (Real.exp 1 * n / Real.log n) ≠ 0) _ _
  refine ⟨isProbabilityMeasure_logSqParetoMeasure, logSqParetoMeasure_Iio_zero,
    inMaxDomainOfAttraction_logSqParetoMeasure, integrable_id_logSqParetoMeasure, hdiv,
    fun hlim ↦ ?_⟩
  have hce1 : ceACR 1 1 = 1 :=
    ceACR_def 1 1 ▸ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (lt_irrefl 1)
  have heq : (1 / 2 : ℝ) = 1 := (tendsto_nhds_unique hdiv hlim).trans hce1
  norm_num at heq

end Papers.arxiv_2602_18756
