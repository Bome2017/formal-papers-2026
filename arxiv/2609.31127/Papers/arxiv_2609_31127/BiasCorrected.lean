module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.BiasCorrectedBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2609_31127.MainHillBounds
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Moderate Deviations for the Bias-Corrected Hill Estimator

Formalizes the moderate-deviation results for the bias-corrected and unadjusted Hill estimators
under second-order regular variation with $\rho < 0$ from Sections 5.1 and 5.2 of Martijn Gösgens,
Bart P. G. van Parys, and Bert Zwart, *Large and Moderate Deviations for Conservative Tail-Index
Estimation* (`arXiv:2609.31127`), under standard Lean axioms.

## Main declarations

* `thm_hill_bias_corrected_upperTail`, `thm_hill_bias_corrected_lowerTail`
  (`\label{thm:hill-bias-corrected}`).
* `cor_hill_rho_neg_upperTail`, `cor_hill_rho_neg_lowerTail` (`\label{cor:hill-rho-neg}`).
* `cor_bias_corrected_conservative_part1`, `cor_bias_corrected_conservative_part2`,
  `cor_bias_corrected_conservative_part3` (`\label{cor:bias-corrected-conservative}`,
  `\label{eq:original-hill-decay}`).

## Source correspondence

Corresponds to `body.tex` lines 715–721 and 829–920 (relying on
the preparatory bounds and concentration lemmas in `BiasCorrectedBounds.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31127

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal Real Asymptotics

/-! ### 1. Auxiliary `EReal` and Second-Order Stability Lemmas -/

private lemma ereal_neg_div_coe {x : EReal} {b : ℝ} (hb : 0 < b) :
    (-x) / (b : EReal) = -(x / (b : EReal)) := by
  have hb0 : (0 : EReal) < (b : EReal) := EReal.coe_pos.mpr hb
  have hbt : (b : EReal) ≠ ⊤ := EReal.coe_ne_top b
  cases x with
  | bot => rw [EReal.neg_bot, EReal.top_div_of_pos_ne_top hb0 hbt,
      EReal.bot_div_of_pos_ne_top hb0 hbt, EReal.neg_bot]
  | top => rw [EReal.neg_top, EReal.bot_div_of_pos_ne_top hb0 hbt,
      EReal.top_div_of_pos_ne_top hb0 hbt, EReal.neg_top]
  | coe y => change (((-y) / b : ℝ) : EReal) = ((-(y / b) : ℝ) : EReal); rw [neg_div]

private lemma ereal_div_mul_div_coe {x : EReal} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (x / (a : EReal)) * ((a / b : ℝ) : EReal) = x / (b : EReal) := by
  have ha0 := EReal.coe_pos.mpr ha; have hb0 := EReal.coe_pos.mpr hb
  cases x with
  | bot => rw [EReal.bot_div_of_pos_ne_top ha0 (EReal.coe_ne_top _),
      EReal.bot_div_of_pos_ne_top hb0 (EReal.coe_ne_top _),
      EReal.bot_mul_of_pos (EReal.coe_pos.mpr (div_pos ha hb))]
  | top => rw [EReal.top_div_of_pos_ne_top ha0 (EReal.coe_ne_top _),
      EReal.top_div_of_pos_ne_top hb0 (EReal.coe_ne_top _),
      EReal.top_mul_of_pos (EReal.coe_pos.mpr (div_pos ha hb))]
  | coe y =>
    change (((y / a) * (a / b) : ℝ) : EReal) = ((y / b : ℝ) : EReal)
    rw [div_mul_div_cancel₀ ha.ne']

private lemma ereal_div_coe_le_coe_div {x : EReal} {a b : ℝ} (hb : 0 < b) (hx : x ≤ (a : EReal)) :
    x / (b : EReal) ≤ ((a / b : ℝ) : EReal) := by
  cases x with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; exact bot_le
  | top => exact absurd hx (by simp)
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp hx) hb.le)

private lemma ereal_coe_div_le_div_coe {x : EReal} {a b : ℝ} (hb : 0 < b) (hx : (a : EReal) ≤ x) :
    ((a / b : ℝ) : EReal) ≤ x / (b : EReal) := by
  cases x with
  | bot => exact absurd hx (by simp)
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; exact le_top
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp hx) hb.le)

private lemma tendsto_neg_log_div_of_limsup_le_and_le_liminf {P : ℕ → ℝ≥0∞} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop)
    (hup : Filter.limsup (fun n ↦ ENNReal.log (P n) / ((lam n : ℝ) : EReal)) atTop ≤ -1)
    (hlo : (-1 : EReal) ≤
      Filter.liminf (fun n ↦ ENNReal.log (P n) / ((lam n : ℝ) : EReal)) atTop) :
    Tendsto (fun n ↦ (-ENNReal.log (P n)) / ((lam n : ℝ) : EReal))
      atTop (𝓝 (1 : EReal)) := by
  have hneg : Tendsto (fun n ↦ -(ENNReal.log (P n) / ((lam n : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
    simpa only [neg_neg] using (tendsto_of_le_liminf_of_limsup_le hlo hup).neg
  exact hneg.congr' ((hlam.eventually_gt_atTop 0).mono fun _ h ↦ (ereal_neg_div_coe h).symm)

private lemma local_stability_secondOrderAux {A₀ A : ℝ → ℝ} {ρ : ℝ} {t r : ℕ → ℝ}
    (hA₀_meas : Measurable A₀) (hA₀_eq : A₀ ~[atTop] A)
    (hA₀_sign : (∀ᶠ u in atTop, 0 < A₀ u) ∨ (∀ᶠ u in atTop, A₀ u < 0))
    (hA₀_rv : Asymptotics.IsRegularlyVarying (fun u ↦ |A₀ u|) ρ)
    (ht : Tendsto t atTop atTop) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (-r n) (r n),
      |A₀ (t n * Real.exp s) - A (t n)| ≤ ε * |A (t n)| := by
  intro ε hε
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hA₀_rv.tendstoUniformlyOn_div
    (continuous_abs.measurable.comp hA₀_meas) (a := Real.exp (-1)) (b := Real.exp 1)
    (Real.exp_pos (-1))) (ε / 8) (by positivity)
  have hsign_div : ∃ T : ℝ, ∀ u₁ ≥ T, ∀ u₂ ≥ T, A₀ u₂ / A₀ u₁ = |A₀ u₂| / |A₀ u₁| := by
    rcases hA₀_sign with hp | hn
    · obtain ⟨T, hT⟩ := eventually_atTop.mp hp
      exact ⟨T, fun u₁ h₁ u₂ h₂ ↦ by rw [abs_of_pos (hT u₁ h₁), abs_of_pos (hT u₂ h₂)]⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.mp hn
      exact ⟨T, fun u₁ h₁ u₂ h₂ ↦ by
        rw [abs_of_neg (hT u₁ h₁), abs_of_neg (hT u₂ h₂), neg_div_neg_eq]⟩
  obtain ⟨T_s, hTs⟩ := hsign_div
  have hcont_exp : ContinuousAt (fun s : ℝ ↦ Real.exp (ρ * s)) 0 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont_exp (ε / 8) (by positivity)
  have hA₀_ne : ∀ᶠ u in atTop, A₀ u ≠ 0 := by
    rcases hA₀_sign with hp | hn
    · exact hp.mono fun _ h ↦ h.ne'
    · exact hn.mono fun _ h ↦ h.ne
  have hA₀_lo := Asymptotics.isLittleO_iff.mp hA₀_eq (lt_min (half_pos hε) one_pos)
  filter_upwards [ht.eventually hunif, ht.eventually (eventually_ge_atTop (max T_s 1 * Real.exp 1)),
    ht.eventually hA₀_ne, ht.eventually hA₀_lo,
    hr.eventually (Metric.ball_mem_nhds 0 (lt_min one_pos hδ_pos))] with
    n hu hts hne hlo hr_sm
  intro s hs
  rw [Real.dist_eq, sub_zero] at hr_sm
  have hs_abs : |s| < min 1 δ := (abs_le.mpr hs).trans_lt ((le_abs_self _).trans_lt hr_sm)
  have hs_le1 : |s| ≤ 1 := (hs_abs.trans_le (min_le_left _ _)).le
  have hs_ltδ : |s| < δ := hs_abs.trans_le (min_le_right _ _)
  have hts_ge : T_s ≤ t n := (le_max_left T_s 1).trans
    ((le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one)).trans hts)
  have hts_exp : T_s ≤ t n * Real.exp s := by
    have h1 : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.mpr (abs_le.mp hs_le1).1
    have h2 : max T_s 1 ≤ t n * Real.exp (-1) := by
      have := mul_le_mul_of_nonneg_right hts (Real.exp_pos (-1)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    have htn_nn : 0 ≤ t n := le_trans (by positivity) hts
    exact (le_max_left T_s 1).trans (h2.trans (mul_le_mul_of_nonneg_left h1 htn_nn))
  have hdu := hu (Real.exp s) ⟨Real.exp_le_exp.mpr (abs_le.mp hs_le1).1,
    Real.exp_le_exp.mpr (abs_le.mp hs_le1).2⟩
  rw [Real.dist_eq, abs_sub_comm, mul_comm (Real.exp s) (t n), ← hTs _ hts_ge _ hts_exp,
    show (Real.exp s) ^ ρ = Real.exp (ρ * s) by rw [← Real.exp_mul, mul_comm s ρ]] at hdu
  have hexp_d : |Real.exp (ρ * s) - 1| < ε / 8 := by
    simpa [Real.dist_eq] using hδ_ball (by simpa [Real.dist_eq] using hs_ltδ)
  have hrat_d : |A₀ (t n * Real.exp s) / A₀ (t n) - 1| ≤ ε / 4 := by
    have hid : A₀ (t n * Real.exp s) / A₀ (t n) - 1 =
        (A₀ (t n * Real.exp s) / A₀ (t n) - Real.exp (ρ * s)) + (Real.exp (ρ * s) - 1) := by ring
    rw [hid]; exact (abs_add_le _ _).trans (by linarith)
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hlo
  have hA₀_sub : |A₀ (t n) - A (t n)| ≤ (ε / 2) * |A (t n)| :=
    hlo.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  have hA₀_le : |A₀ (t n)| ≤ 2 * |A (t n)| := by
    have h1 : |A₀ (t n) - A (t n)| ≤ 1 * |A (t n)| :=
      hlo.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
    linarith [abs_sub_abs_le_abs_sub (A₀ (t n)) (A (t n))]
  have hid2 : A₀ (t n * Real.exp s) - A (t n) =
      (A₀ (t n * Real.exp s) / A₀ (t n) - 1) * A₀ (t n) + (A₀ (t n) - A (t n)) := by
    field_simp [hne]; ring
  rw [hid2]
  calc |(A₀ (t n * Real.exp s) / A₀ (t n) - 1) * A₀ (t n) + (A₀ (t n) - A (t n))|
      ≤ |(A₀ (t n * Real.exp s) / A₀ (t n) - 1) * A₀ (t n)| + |A₀ (t n) - A (t n)| :=
        abs_add_le _ _
    _ = |A₀ (t n * Real.exp s) / A₀ (t n) - 1| * |A₀ (t n)| + |A₀ (t n) - A (t n)| := by
        rw [abs_mul]
    _ ≤ (ε / 4) * (2 * |A (t n)|) + (ε / 2) * |A (t n)| :=
        add_le_add (mul_le_mul hrat_d hA₀_le (abs_nonneg _) (by positivity)) hA₀_sub
    _ = ε * |A (t n)| := by ring

/-! ### 2. Good-Event Expansion and Moderate Deviations (`\label{thm:hill-bias-corrected}`) -/

private lemma biasCorrected_good_event_and_expansion {U : ℝ → ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    {k : ℕ → ℕ} {θ : ℕ → ℝ} (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0)
    (hk : IsIntermediateSeq k) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hA_bigO : (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))|) =O[atTop] θ) :
    let r : ℕ → ℝ := fun n ↦ Real.sqrt (θ n)
    let B : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
      {δ | |renyiOrderDec n δ (k n) - Real.log ((n : ℝ) / (k n : ℝ))| ≤ r n} ∩
        {δ | |correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹| ≤ r n} ∩
        {δ | ∀ j : Fin n, 0 ≤ δ j}
    (∃ c₀ > (0 : ℝ), ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real (B n)ᶜ ≤
        4 * Real.exp (-c₀ * (k n : ℝ) * θ n)) ∧
    (∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ δ ∈ B n,
      |α * (renyiHillStat (tailRestrict U) n (k n) δ - A ((n : ℝ) / (k n : ℝ)) / (1 - ρ)) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j) / (k n : ℝ)| ≤
        η * θ n) := by
  intro r B
  have hα : 0 < α := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).1
  have hU_pos : ∀ t > (1 : ℝ), 0 < U t := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).2.2.1
  obtain ⟨A₀, hA₀_meas, hA₀_eq, hA₀_srv, hA₀_zero, hA₀_sign, hA₀_rv, h_signed⟩ :=
    lem_signed_soc_exists hsoc hρ
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    simpa [r, Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hθ_zero
  have hr_pos : ∀ᶠ n in atTop, 0 < r n := hθ_pos.mono fun _ h ↦ Real.sqrt_pos.mpr h
  have hkr_sq : Tendsto (fun n ↦ (k n : ℝ) * θ n) atTop atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ hθ_sqrt
    filter_upwards [hθ_pos, hθ_zero.eventually (Iio_mem_nhds one_pos)] with n hθ0 hθ1
    have hsq : (θ n) ^ 2 ≤ θ n := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have hkr : Tendsto (fun n ↦ (k n : ℝ) * r n) atTop atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ hkr_sq
    filter_upwards [hθ_pos, hθ_zero.eventually (Iio_mem_nhds one_pos)] with n hθ0 hθ1
    have hle : θ n ≤ r n := by
      have hsq_eq : θ n = Real.sqrt ((θ n) ^ 2) := (Real.sqrt_sq hθ0.le).symm
      rw [hsq_eq]; exact Real.sqrt_le_sqrt (by nlinarith)
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  constructor
  · obtain ⟨K₀, hK₀⟩ := lem_ekn_concentration
    let c₀ : ℝ := min (1 / 32 : ℝ) (ρ ^ 2 / 4)
    have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (div_pos (sq_pos_of_neg hρ) (by norm_num))
    refine ⟨c₀, hc₀_pos, ?_⟩
    filter_upwards [hk.eventually_le (max K₀ 2), hk.eventually_lt, hθ_pos, hr_pos,
      hr_zero.eventually (Iio_mem_nhds one_pos),
      hkr.eventually_ge_atTop (max 4 (2 * (1 - ρ)⁻¹))] with
      n hk_ge hkn hθn hrn hr1 hkr_ge
    let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    have hr_lo : 4 / (k n : ℝ) ≤ r n := (div_le_iff₀ hk_pos).mpr
      ((le_max_left _ _).trans (by rw [mul_comm]; exact hkr_ge))
    have hkτ : 2 * (1 - ρ)⁻¹ / r n ≤ (k n : ℝ) := (div_le_iff₀ hrn).mpr
      ((le_max_right _ _).trans hkr_ge)
    have h1 := hK₀ (k n) ((le_max_left _ _).trans hk_ge) n hkn.le (r n) ⟨hr_lo, hr1⟩
    have h2 := lem_correction_concentration hρ ⟨hrn, hr1⟩
      ((le_max_right _ _).trans hk_ge) hkn.le hkτ
    rw [Real.sq_sqrt hθn.le] at h1 h2
    have hnull : μE.real {δ : Fin n → ℝ | ∀ j : Fin n, 0 ≤ δ j}ᶜ = 0 := by
      have hae : ∀ᵐ δ ∂μE, ∀ j : Fin n, 0 ≤ δ j := ae_all_iff.mpr fun j ↦
        ((Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)).mono
          fun _ h ↦ h.le
      rw [measureReal_def, Set.compl_ofPred, ae_iff.mp hae, ENNReal.toReal_zero]
    have hcompl_sub : (B n)ᶜ ⊆
        ({δ | r n < |renyiOrderDec n δ (k n) - Real.log ((n : ℝ) / (k n : ℝ))|} ∪
          {δ | r n < |correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹|}) ∪
        {δ | ∀ j : Fin n, 0 ≤ δ j}ᶜ := fun δ hδ ↦ by
      simp only [B, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union,
        not_and] at hδ ⊢
      by_cases h1' : |renyiOrderDec n δ (k n) - Real.log ((n : ℝ) / (k n : ℝ))| ≤ r n
      · by_cases h2' : |correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹| ≤ r n
        · exact Or.inr (hδ ⟨h1', h2'⟩)
        · exact Or.inl (Or.inr (lt_of_not_ge h2'))
      · exact Or.inl (Or.inl (lt_of_not_ge h1'))
    have h_e1 : Real.exp (-(k n : ℝ) * θ n / 32) ≤ Real.exp (-c₀ * (k n : ℝ) * θ n) :=
      Real.exp_le_exp.mpr (by
        have hle : c₀ ≤ 1 / 32 := min_le_left _ _
        have hkn_nn : 0 ≤ (k n : ℝ) * θ n := by positivity
        nlinarith)
    have h_e2 : Real.exp (-ρ ^ 2 * θ n * (k n : ℝ) / 4) ≤ Real.exp (-c₀ * (k n : ℝ) * θ n) :=
      Real.exp_le_exp.mpr (by
        have hle : c₀ ≤ ρ ^ 2 / 4 := min_le_right _ _
        have hkn_nn : 0 ≤ (k n : ℝ) * θ n := by positivity
        nlinarith)
    calc μE.real (B n)ᶜ
        ≤ μE.real (({δ | r n < |renyiOrderDec n δ (k n) - Real.log ((n : ℝ) / (k n : ℝ))|} ∪
            {δ | r n < |correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹|}) ∪
            {δ | ∀ j : Fin n, 0 ≤ δ j}ᶜ) := measureReal_mono hcompl_sub
      _ ≤ μE.real ({δ | r n < |renyiOrderDec n δ (k n) - Real.log ((n : ℝ) / (k n : ℝ))|} ∪
            {δ | r n < |correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹|}) +
            μE.real {δ | ∀ j : Fin n, 0 ≤ δ j}ᶜ := measureReal_union_le _ _
      _ ≤ (μE.real {δ | r n < |renyiOrderDec n δ (k n) - Real.log ((n : ℝ) / (k n : ℝ))|} +
            μE.real {δ | r n < |correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹|}) + 0 := by
          rw [hnull]; exact add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ 2 * Real.exp (-c₀ * (k n : ℝ) * θ n) + 2 * Real.exp (-c₀ * (k n : ℝ) * θ n) := by
          rw [add_zero]; exact add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
      _ = 4 * Real.exp (-c₀ * (k n : ℝ) * θ n) := by ring
  · intro η hη
    obtain ⟨M₀, hM₀⟩ := hA_bigO.bound
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
    let ε_s : ℝ := min 1 (η / (8 * α * M))
    have hε_s : ε_s ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
    obtain ⟨t₀, ht₀, hsoc_bd⟩ := h_signed ε_s hε_s
    have h1ρ_pos : 0 < 1 - ρ := by linarith
    let ε₂ : ℝ := min 1 (η / (4 * α * (1 - ρ)⁻¹ * M))
    have hε₂_pos : 0 < ε₂ := lt_min one_pos (by positivity)
    have hstab := local_stability_secondOrderAux hA₀_meas hA₀_eq hA₀_sign hA₀_rv
      hk.tendsto_div_atTop hr_zero ε₂ hε₂_pos
    have hℓ_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (k n : ℝ)) * Real.exp (-r n)) atTop atTop := by
      have hexp_lim : Tendsto (fun n ↦ Real.exp (-r n)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hr_zero.neg
      exact hk.tendsto_div_atTop.atTop_mul_pos zero_lt_one hexp_lim
    have hθ_quad : ∀ᶠ n in atTop,
        4 * α * (1 + |ρ|⁻¹) ^ 2 * M ^ 2 * θ n ≤ η / 4 := by
      have hlim : Tendsto (fun n ↦ 4 * α * (1 + |ρ|⁻¹) ^ 2 * M ^ 2 * θ n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 4 * α * (1 + |ρ|⁻¹) ^ 2 * M ^ 2)).mul hθ_zero
      exact (hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 4))).mono fun _ h ↦ h.le
    have hr_small : ∀ᶠ n in atTop, 2 * α * M * r n ≤ η / 4 := by
      have hlim : Tendsto (fun n ↦ 2 * α * M * r n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * α * M)).mul hr_zero
      exact (hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 4))).mono fun _ h ↦ h.le
    filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos, hM₀, hstab,
      hℓ_top.eventually_ge_atTop t₀, hθ_quad, hr_small] with
      n hk2 hkn hθn hAM hst hℓ_ge hquad hrsm
    intro δ ⟨⟨hC, hD⟩, hnn⟩
    let tn : ℝ := (n : ℝ) / (k n : ℝ)
    have htn_pos : 0 < tn := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hA_le : |A tn| ≤ M * θ n := by
      simp only [Real.norm_eq_abs, abs_abs] at hAM
      rw [abs_of_pos hθn] at hAM
      exact hAM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hθn.le)
    let ek : ℝ := renyiOrderDec n δ (k n)
    let s : ℝ := ek - Real.log tn
    let t : ℝ := Real.exp ek
    have ht_eq : t = tn * Real.exp s := by
      dsimp only [t, s]; rw [Real.exp_sub, Real.exp_log htn_pos, mul_div_cancel₀ _ htn_pos.ne']
    have hs_mem : s ∈ Set.Icc (-r n) (r n) := abs_le.mp hC
    have ht_ge_t₀ : t₀ ≤ t := hℓ_ge.trans (by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs_mem.1) htn_pos.le)
    have ht_gt1 : 1 < t := ht₀.trans_le ht_ge_t₀
    have hA₀_diff : |A₀ t - A tn| ≤ ε₂ * |A tn| := by rw [ht_eq]; exact hst s hs_mem
    have hA₀_abs : |A₀ t| ≤ 2 * M * θ n := by
      have h1 : |A₀ t - A tn| ≤ |A tn| :=
        hA₀_diff.trans (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _))
      have h2 : |A₀ t| ≤ 2 * |A tn| := by linarith [abs_sub_abs_le_abs_sub (A₀ t) (A tn)]
      linarith
    have h_hill_sum : α * renyiHillStat (tailRestrict U) n (k n) δ =
        (k n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (k n - 1),
          α * Real.log (U (t * Real.exp (renyiOrderDec n δ i - ek)) / U t) := by
      rw [renyiHillStat_apply, show Finset.Icc 1 (k n) = insert (k n) (Finset.Icc 1 (k n - 1)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hUt_pos : 0 < tailRestrict U t := by
        rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h ht_gt1).elim]; exact hU_pos t ht_gt1
      rw [show Real.exp (renyiOrderDec n δ (k n)) = t from rfl, div_self hUt_pos.ne', Real.log_one,
        zero_add, ← mul_assoc, mul_comm α, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k n := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
      have hy_nn : 0 ≤ renyiOrderDec n δ i - ek :=
        sub_nonneg.mpr (renyiOrderDec_antitone hnn hi_le)
      have hexp_i : Real.exp (renyiOrderDec n δ i) = t * Real.exp (renyiOrderDec n δ i - ek) := by
        dsimp only [t]; rw [← Real.exp_add, add_sub_cancel]
      have hti_gt1 : 1 < Real.exp (renyiOrderDec n δ i) :=
        ht_gt1.trans_le (hexp_i ▸ le_mul_of_one_le_right (zero_lt_one.trans ht_gt1).le
          (Real.one_le_exp hy_nn))
      rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hti_gt1).elim,
        tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h ht_gt1).elim, hexp_i]
    let Sval : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j
    have h_soc_avg : |α * renyiHillStat (tailRestrict U) n (k n) δ -
          Sval / (k n : ℝ) - α * A₀ t * correctionTerm ρ n (k n) δ| ≤
        α * ε_s * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 := by
      have hS_eq : Sval / (k n : ℝ) =
          (k n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (k n - 1), (renyiOrderDec n δ i - ek) := by
        rw [div_eq_inv_mul, sum_renyiOrderDec_sub_eq]
      have hQ_eq : α * A₀ t * correctionTerm ρ n (k n) δ =
          (k n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (k n - 1),
            α * A₀ t * qRho ρ (renyiOrderDec n δ i - ek) := by
        rw [correctionTerm_apply, ← Finset.mul_sum]; ring
      rw [h_hill_sum, hS_eq, hQ_eq, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))]
      have hsum_le : |∑ i ∈ Finset.Icc 1 (k n - 1),
            (α * Real.log (U (t * Real.exp (renyiOrderDec n δ i - ek)) / U t) -
              (renyiOrderDec n δ i - ek) - α * A₀ t * qRho ρ (renyiOrderDec n δ i - ek))| ≤
          ((k n - 1 : ℕ) : ℝ) * (α * ε_s * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm := Finset.sum_le_sum (s := Finset.Icc 1 (k n - 1)) fun i hi ↦
          hsoc_bd t ht_ge_t₀ (renyiOrderDec n δ i - ek)
            (sub_nonneg.mpr (renyiOrderDec_antitone hnn ((Finset.mem_Icc.mp hi).2.trans
              (Nat.sub_le _ _))))
        refine hterm.trans_eq ?_
        rw [Finset.sum_const, Nat.card_Icc, show k n - 1 + 1 - 1 = k n - 1 by omega, nsmul_eq_mul]
      have hkm1_le : (k n : ℝ)⁻¹ * ((k n - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast Nat.sub_le (k n) 1
      calc (k n : ℝ)⁻¹ * |∑ i ∈ Finset.Icc 1 (k n - 1), _|
          ≤ (k n : ℝ)⁻¹ * (((k n - 1 : ℕ) : ℝ) *
              (α * ε_s * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2)) := by gcongr
        _ = ((k n : ℝ)⁻¹ * ((k n - 1 : ℕ) : ℝ)) *
              (α * ε_s * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2) := by ring
        _ ≤ 1 * (α * ε_s * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2) :=
            mul_le_mul_of_nonneg_right hkm1_le (by positivity)
        _ = α * ε_s * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 := one_mul _
    have ht1 : α * ε_s * |A₀ t| ≤ (η / 4) * θ n := by
      have h1 : ε_s ≤ η / (8 * α * M) := min_le_right _ _
      calc α * ε_s * |A₀ t| ≤ α * (η / (8 * α * M)) * (2 * M * θ n) := by
            have : 0 ≤ α * ε_s := mul_nonneg hα.le hε_s.1.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hα.le) hA₀_abs (abs_nonneg _)
              (by positivity)
        _ = (η / 4) * θ n := by field_simp [hα.ne', hM_pos.ne']; ring
    have ht2 : α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 ≤ (η / 4) * θ n := by
      calc α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2
          = α * (1 + |ρ|⁻¹) ^ 2 * |A₀ t| ^ 2 := by rw [sq_abs]
        _ ≤ α * (1 + |ρ|⁻¹) ^ 2 * (2 * M * θ n) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hA₀_abs 2) (by positivity)
        _ = (4 * α * (1 + |ρ|⁻¹) ^ 2 * M ^ 2 * θ n) * θ n := by ring
        _ ≤ (η / 4) * θ n := mul_le_mul_of_nonneg_right hquad hθn.le
    have ht3 : |α * A₀ t * (correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹)| ≤ (η / 4) * θ n := by
      rw [abs_mul, abs_mul, abs_of_pos hα]
      calc α * |A₀ t| * |correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹|
          ≤ α * (2 * M * θ n) * r n :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA₀_abs hα.le) hD (abs_nonneg _) (by positivity)
        _ = (2 * α * M * r n) * θ n := by ring
        _ ≤ (η / 4) * θ n := mul_le_mul_of_nonneg_right hrsm hθn.le
    have ht4 : |α * (1 - ρ)⁻¹ * (A₀ t - A tn)| ≤ (η / 4) * θ n := by
      have h1ρ : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (by linarith)
      rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos h1ρ]
      calc α * (1 - ρ)⁻¹ * |A₀ t - A tn|
          ≤ α * (1 - ρ)⁻¹ * (ε₂ * (M * θ n)) :=
            mul_le_mul_of_nonneg_left (hA₀_diff.trans (mul_le_mul_of_nonneg_left hA_le hε₂_pos.le))
              (by positivity)
        _ ≤ α * (1 - ρ)⁻¹ * ((η / (4 * α * (1 - ρ)⁻¹ * M)) * (M * θ n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)
        _ = (η / 4) * θ n := by field_simp [hα.ne', h1ρ.ne', hM_pos.ne']
    have hsplit : α * (renyiHillStat (tailRestrict U) n (k n) δ - A tn / (1 - ρ)) -
          Sval / (k n : ℝ) =
        (α * renyiHillStat (tailRestrict U) n (k n) δ - Sval / (k n : ℝ) -
            α * A₀ t * correctionTerm ρ n (k n) δ) +
          α * A₀ t * (correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹) +
          α * (1 - ρ)⁻¹ * (A₀ t - A tn) := by ring
    rw [hsplit]
    calc |_ + _ + _|
        ≤ |α * renyiHillStat (tailRestrict U) n (k n) δ - Sval / (k n : ℝ) -
            α * A₀ t * correctionTerm ρ n (k n) δ| +
          |α * A₀ t * (correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹)| +
          |α * (1 - ρ)⁻¹ * (A₀ t - A tn)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (α * ε_s * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2) +
            (η / 4) * θ n + (η / 4) * θ n :=
          add_le_add (add_le_add h_soc_avg ht3) ht4
      _ ≤ η * θ n := by linarith

private lemma biasCorrected_gamma_tail_bounds {k : ℕ → ℕ} {θ : ℕ → ℝ} {c : ℝ}
    (hk : IsIntermediateSeq k) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop) (hc : 0 < c) :
    let m : ℕ → ℕ := fun n ↦ k n - 1
    let g_up : ℕ → ℝ := fun n ↦
      (gammaMeasure (m n : ℝ) 1).real {y | (m n : ℝ) * (1 + c * θ n) < y}
    let g_lo : ℕ → ℝ := fun n ↦
      (gammaMeasure (m n : ℝ) 1).real {y | y < (m n : ℝ) * (1 - c * θ n)}
    Tendsto (fun n ↦ (((k n : ℝ) * (θ n) ^ 2 / 2)⁻¹ * Real.log (g_up n))) atTop (𝓝 (-(c ^ 2))) ∧
    Tendsto (fun n ↦ (((k n : ℝ) * (θ n) ^ 2 / 2)⁻¹ * Real.log (g_lo n))) atTop (𝓝 (-(c ^ 2))) := by
  intro m g_up g_lo
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop.mpr fun N ↦ (hk.eventually_le (N + 1)).mono fun _ hn ↦ by dsimp only [m]; omega
  have hkm_rat : Tendsto (fun n ↦ ((m n : ℕ) : ℝ) / (k n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1))
    rw [sub_zero] at h1
    refine h1.congr' ((hk.eventually_le 1).mono fun n hk1 ↦ ?_)
    dsimp only [m]; rw [Nat.cast_sub hk1, Nat.cast_one]
    field_simp [(Nat.cast_pos.mpr hk1).ne']
  have hcθ_pos : ∀ᶠ n in atTop, 0 < c * θ n := hθ_pos.mono fun _ h ↦ mul_pos hc h
  have hcθ_zero : Tendsto (fun n ↦ c * θ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul hθ_zero
  have hm_sq : Tendsto (fun n ↦ (m n : ℝ) * (c * θ n) ^ 2) atTop atTop := by
    have hpre : Tendsto (fun n ↦ ((m n : ℕ) : ℝ) / (k n : ℝ) * c ^ 2) atTop (𝓝 (c ^ 2)) := by
      simpa using hkm_rat.mul (tendsto_const_nhds (x := c ^ 2))
    refine (hpre.pos_mul_atTop (sq_pos_of_pos hc) hθ_sqrt).congr' ?_
    filter_upwards [hk.eventually_le 1] with n hk1
    field_simp [(Nat.cast_pos.mpr hk1).ne']
  have hconv : ∀ {p : ℕ → ℝ},
      Tendsto (fun n ↦ ((m n : ℝ) * (c * θ n) ^ 2)⁻¹ * Real.log (p n)) atTop (𝓝 (-(1 / 2 : ℝ))) →
      Tendsto (fun n ↦ (((k n : ℝ) * (θ n) ^ 2 / 2)⁻¹ * Real.log (p n))) atTop (𝓝 (-(c ^ 2))) :=
    fun {p} hp ↦ by
      have hmul := (hkm_rat.mul (tendsto_const_nhds (x := 2 * c ^ 2))).mul hp
      rw [show (1 : ℝ) * (2 * c ^ 2) * -(1 / 2 : ℝ) = -(c ^ 2) by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [hk.eventually_le 2, hθ_pos] with n hk2 hθn
      have hm_ne : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [m]; omega)
      have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne, hk_ne, hθn.ne', hc.ne']
  exact ⟨hconv (tendsto_inv_mul_sq_log_gammaMeasure_along_gt hm hcθ_pos hcθ_zero hm_sq),
    hconv (tendsto_inv_mul_sq_log_gammaMeasure_along_lt hm hcθ_pos hcθ_zero hm_sq)⟩

private lemma thm_hill_bias_corrected_signed {U : ℝ → ℝ} {α ρ s : ℝ} {A : ℝ → ℝ}
    {k : ℕ → ℕ} {θ : ℕ → ℝ} (hs : s = 1 ∨ s = -1)
    (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hA_bigO : (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))|) =O[atTop] θ) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | θ n < s * (α * biasCorrectedHillStat (k n) A ρ x - 1)})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have hα : 0 < α := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).1
  have hU_mono : MonotoneOn U (Set.Ioi 1) :=
    (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).2.2.2.1
  let r : ℕ → ℝ := fun n ↦ Real.sqrt (θ n)
  let B : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {δ | |renyiOrderDec n δ (k n) - Real.log ((n : ℝ) / (k n : ℝ))| ≤ r n} ∩
      {δ | |correctionTerm ρ n (k n) δ - (1 - ρ)⁻¹| ≤ r n} ∩
      {δ | ∀ j : Fin n, 0 ≤ δ j}
  obtain ⟨⟨c₀, hc₀_pos, hBc⟩, hexp⟩ :=
    biasCorrected_good_event_and_expansion hsoc hρ hk hθ_pos hθ_zero hθ_sqrt hA_bigO
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * (θ n) ^ 2 / 2
  have hlam : Tendsto lam atTop atTop := hθ_sqrt.atTop_div_const two_pos
  let μE : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let E_n : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {δ | θ n < s * (α * (renyiHillStat (tailRestrict U) n (k n) δ -
      A ((n : ℝ) / (k n : ℝ)) / (1 - ρ)) - 1)}
  let Sfn : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n δ ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k n - 1), δ j
  have hprob_eq : ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n ↦ rvLaw U)
          {x : Fin n → ℝ | θ n < s * (α * biasCorrectedHillStat (k n) A ρ x - 1)} =
        μE n (E_n n) := by
    filter_upwards [hk.eventually_le 1, hk.eventually_lt] with n hk1 hkn
    let T : Set ℝ := {t : ℝ | θ n < s * (α * (t - A ((n : ℝ) / (k n : ℝ)) / (1 - ρ)) - 1)}
    have hT : MeasurableSet T := measurableSet_lt measurable_const (measurable_const.mul
      ((measurable_const.mul (measurable_id.sub measurable_const)).sub measurable_const))
    have hset1 : {x : Fin n → ℝ | θ n < s * (α * biasCorrectedHillStat (k n) A ρ x - 1)} =
        {x : Fin n → ℝ | hillStatFin (k n) x ∈ T} := by
      ext x; simp only [Set.mem_ofPred_eq, biasCorrectedHillStat_def, T]
    rw [hset1]
    exact prob_rvLaw_hillStatFin_eq_renyi hU_mono hk1 hkn.le hT
  have hgamma_law : ∀ (n : ℕ) (hk2 : 2 ≤ k n) (hkn : k n ≤ n) (T : Set ℝ) (hT : MeasurableSet T),
      (μE n).real {δ | Sfn n δ ∈ T} = (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real T :=
    fun n hk2 hkn T hT ↦ by
      have hSmeas : Measurable (Sfn n) :=
        Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      rw [← (hasLaw_sum_renyiPrefix_gammaMeasure n (k n) (by omega) hkn).map_eq,
        map_measureReal_apply hSmeas hT]; rfl
  have hkθ_top : Tendsto (fun n ↦ (k n : ℝ) * θ n) atTop atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ hθ_sqrt
    filter_upwards [hθ_pos, hθ_zero.eventually (Iio_mem_nhds one_pos)] with n h0 h1
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  have hBc_neg : ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
      (μE n).real (B n)ᶜ ≤ (1 / 4) * Real.exp (-C * lam n) := fun C hC ↦ by
    have hdiv : Tendsto (fun n ↦ (c₀ * (k n : ℝ) * θ n - C * lam n)) atTop atTop := by
      have hfac : Tendsto (fun n ↦ 2 * c₀ / θ n - C) atTop atTop :=
        ((Tendsto.const_mul_atTop (mul_pos two_pos hc₀_pos) (tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_zero hθ_pos))).atTop_add
          (tendsto_const_nhds (x := -C))).congr fun n ↦ by
            simp only [Function.comp_apply]; ring
      refine (hfac.atTop_mul_atTop₀ hlam).congr' ?_
      filter_upwards [hθ_pos] with n hθn
      dsimp only [lam]; field_simp [hθn.ne']
    filter_upwards [hBc, hdiv.eventually_ge_atTop (Real.log 16)] with n hbn hdiff
    have hexp : 16 * Real.exp (-c₀ * (k n : ℝ) * θ n) ≤ Real.exp (-C * lam n) := by
      have h1 : Real.log 16 + (-c₀ * (k n : ℝ) * θ n) ≤ -C * lam n := by linarith
      calc 16 * Real.exp (-c₀ * (k n : ℝ) * θ n)
          = Real.exp (Real.log 16 + (-c₀ * (k n : ℝ) * θ n)) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (-C * lam n) := Real.exp_le_exp.mpr h1
    linarith
  have hup : Filter.limsup (fun n ↦ ENNReal.log (μE n (E_n n)) / ((lam n : ℝ) : EReal))
      atTop ≤ -1 := by
    rw [Filter.limsup_le_iff]
    intro b hb
    cases b with
    | bot => exact absurd hb (by simp)
    | top =>
      filter_upwards [hlam.eventually_gt_atTop 0] with n hlam_n
      have hle : ENNReal.log (μE n (E_n n)) ≤ (0 : EReal) := by
        simpa using ENNReal.log_monotone (prob_le_one (μ := μE n) (s := E_n n))
      exact (ereal_div_coe_le_coe_div hlam_n hle).trans_lt (EReal.coe_lt_top _)
    | coe x =>
      have hx : -1 < x := EReal.coe_lt_coe_iff.mp hb
      obtain ⟨η, hη0, hη_lt, hx_gap⟩ :
          ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ -(1 - 3 * η) ^ 2 < x := by
        have hcont : ContinuousAt (fun t : ℝ ↦ -((1 - 3 * t) ^ 2)) 0 := by fun_prop
        obtain ⟨d, hd0, hd⟩ := Metric.continuousAt_iff.mp hcont ((x + 1) / 2) (by linarith)
        let η : ℝ := min (d / 2) (1 / 8)
        have hη_pos : 0 < η := lt_min (half_pos hd0) (by norm_num)
        refine ⟨η, hη_pos, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
        have hdist := @hd η (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hd0))
        rw [show -(1 - 3 * (0 : ℝ)) ^ 2 = -1 by norm_num, Real.dist_eq, abs_lt] at hdist
        linarith [hdist.2]
      let c : ℝ := 1 - 2 * η
      have hc_pos : 0 < c := by dsimp only [c]; linarith
      have hc' : (1 - 3 * η) ^ 2 < c ^ 2 := by dsimp only [c]; nlinarith
      have hgam := biasCorrected_gamma_tail_bounds hk hθ_pos hθ_zero hθ_sqrt hc_pos
      have hgam_ev : ∀ᶠ n in atTop,
          (μE n).real {δ | s * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) >
              ((k n - 1 : ℕ) : ℝ) * (c * θ n)} ≤
            Real.exp (-(1 - 3 * η) ^ 2 * lam n) := by
        rcases hs with rfl | rfl
        · filter_upwards [hk.eventually_le 2, hk.eventually_lt, hlam.eventually_gt_atTop 0,
            hgam.1.eventually (Iio_mem_nhds (show -(c ^ 2) < -(1 - 3 * η) ^ 2 by linarith))] with
            n hk2 hkn hlam_n hg
          have heq : {δ : Fin n → ℝ |
              1 * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) > ((k n - 1 : ℕ) : ℝ) * (c * θ n)} =
              {δ | Sfn n δ ∈ Set.Ioi (((k n - 1 : ℕ) : ℝ) * (1 + c * θ n))} := by
            ext δ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, one_mul]; constructor <;> intro h <;>
              linarith
          rw [heq, hgamma_law n hk2 hkn.le _ measurableSet_Ioi]
          by_cases hp : 0 < (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
              {y | ((k n - 1 : ℕ) : ℝ) * (1 + c * θ n) < y}
          · have hlog : Real.log ((gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
                {y | ((k n - 1 : ℕ) : ℝ) * (1 + c * θ n) < y}) ≤ -(1 - 3 * η) ^ 2 * lam n := by
              have h1 := mul_le_mul_of_nonneg_left hg.le hlam_n.le
              rwa [← mul_assoc, mul_inv_cancel₀ hlam_n.ne', one_mul, mul_comm (lam n)] at h1
            exact (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.mpr hlog)
          · push Not at hp
            exact hp.trans (Real.exp_pos _).le
        · filter_upwards [hk.eventually_le 2, hk.eventually_lt, hlam.eventually_gt_atTop 0,
            hgam.2.eventually (Iio_mem_nhds (show -(c ^ 2) < -(1 - 3 * η) ^ 2 by linarith))] with
            n hk2 hkn hlam_n hg
          have heq : {δ : Fin n → ℝ |
              (-1) * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) > ((k n - 1 : ℕ) : ℝ) * (c * θ n)} =
              {δ | Sfn n δ ∈ Set.Iio (((k n - 1 : ℕ) : ℝ) * (1 - c * θ n))} := by
            ext δ; simp only [Set.mem_ofPred_eq, Set.mem_Iio]; constructor <;> intro h <;> linarith
          rw [heq, hgamma_law n hk2 hkn.le _ measurableSet_Iio]
          by_cases hp : 0 < (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
              {y | y < ((k n - 1 : ℕ) : ℝ) * (1 - c * θ n)}
          · have hlog : Real.log ((gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
                {y | y < ((k n - 1 : ℕ) : ℝ) * (1 - c * θ n)}) ≤ -(1 - 3 * η) ^ 2 * lam n := by
              have h1 := mul_le_mul_of_nonneg_left hg.le hlam_n.le
              rwa [← mul_assoc, mul_inv_cancel₀ hlam_n.ne', one_mul, mul_comm (lam n)] at h1
            exact (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.mpr hlog)
          · push Not at hp
            exact hp.trans (Real.exp_pos _).le
      have hlog2_lim : Tendsto (fun n ↦ Real.log 2 / lam n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlam
      filter_upwards [hk.eventually_le 2, hθ_pos, hθ_zero.eventually (Iio_mem_nhds (by norm_num :
          (0 : ℝ) < 1 / 2)), hlam.eventually_gt_atTop 0,
        hkθ_top.eventually_ge_atTop (2 / η), hexp η hη0, hgam_ev,
        hBc_neg ((1 - 3 * η) ^ 2) (by nlinarith),
        hlog2_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < x - -(1 - 3 * η) ^ 2 by linarith))] with
        n hk2 hθn hθ_half hlam_n hkθ_ge hexp_n hgam_n hBc_n hlog2
      have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
      have hkm1_cast : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hsub : E_n n ⊆
          {δ | s * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) > ((k n - 1 : ℕ) : ℝ) * (c * θ n)} ∪
            (B n)ᶜ := fun δ hδ ↦ by
        by_cases hB : δ ∈ B n
        · left
          have hbd := abs_le.mp (hexp_n δ hB)
          have h1k : 2 ≤ η * ((k n : ℝ) * θ n) := (div_le_iff₀ hη0).mp hkθ_ge |>.trans_eq (by ring)
          rcases hs with rfl | rfl
          · have hS_gt : 1 + (1 - η) * θ n < Sfn n δ / (k n : ℝ) := by
              simp only [E_n, Set.mem_ofPred_eq, one_mul] at hδ; linarith [hbd.2]
            have hS_mul : (1 + (1 - η) * θ n) * (k n : ℝ) < Sfn n δ := (lt_div_iff₀ hk_pos).mp hS_gt
            simp only [Set.mem_ofPred_eq, gt_iff_lt, one_mul, hkm1_cast, c]
            nlinarith
          · have hS_lt : Sfn n δ / (k n : ℝ) < 1 - (1 - η) * θ n := by
              simp only [E_n, Set.mem_ofPred_eq] at hδ; linarith [hbd.1]
            have hS_mul : Sfn n δ < (1 - (1 - η) * θ n) * (k n : ℝ) := (div_lt_iff₀ hk_pos).mp hS_lt
            simp only [Set.mem_ofPred_eq, gt_iff_lt, hkm1_cast, c]
            nlinarith
        · exact Or.inr hB
      have hreal_le : (μE n).real (E_n n) ≤ 2 * Real.exp (-(1 - 3 * η) ^ 2 * lam n) := by
        calc (μE n).real (E_n n)
            ≤ (μE n).real ({δ | s * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) >
                ((k n - 1 : ℕ) : ℝ) * (c * θ n)} ∪ (B n)ᶜ) := measureReal_mono hsub
          _ ≤ (μE n).real {δ | s * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) >
                ((k n - 1 : ℕ) : ℝ) * (c * θ n)} + (μE n).real (B n)ᶜ := measureReal_union_le _ _
          _ ≤ Real.exp (-(1 - 3 * η) ^ 2 * lam n) +
                (1 / 4) * Real.exp (-(1 - 3 * η) ^ 2 * lam n) := add_le_add hgam_n hBc_n
          _ ≤ 2 * Real.exp (-(1 - 3 * η) ^ 2 * lam n) := by
                linarith [Real.exp_pos (-(1 - 3 * η) ^ 2 * lam n)]
      have henn_le : μE n (E_n n) ≤ ENNReal.ofReal (2 * Real.exp (-(1 - 3 * η) ^ 2 * lam n)) := by
        rw [← ofReal_measureReal (measure_ne_top (μE n) _)]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have hlog_le : ENNReal.log (μE n (E_n n)) ≤
          ((Real.log 2 - (1 - 3 * η) ^ 2 * lam n : ℝ) : EReal) := by
        refine (ENNReal.log_monotone henn_le).trans_eq ?_
        rw [ENNReal.log_ofReal_of_pos (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        ring_nf
      exact (ereal_div_coe_le_coe_div hlam_n hlog_le).trans_lt
        (EReal.coe_lt_coe_iff.mpr (by
          rw [sub_div, mul_div_cancel_right₀ _ hlam_n.ne']; linarith))
  have hlo_real : ∀ x : ℝ, x < -1 → ∀ᶠ n in atTop,
      (x : EReal) < ENNReal.log (μE n (E_n n)) / ((lam n : ℝ) : EReal) := fun x hx ↦ by
    obtain ⟨η, hη0, hη_lt, hx_gap⟩ :
        ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ x < -(1 + 3 * η) ^ 2 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ -((1 + 3 * t) ^ 2)) 0 := by fun_prop
      obtain ⟨d, hd0, hd⟩ := Metric.continuousAt_iff.mp hcont ((-1 - x) / 2) (by linarith)
      let η : ℝ := min (d / 2) (1 / 8)
      have hη_pos : 0 < η := lt_min (half_pos hd0) (by norm_num)
      refine ⟨η, hη_pos, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
      have hdist := @hd η (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hd0))
      rw [show -(1 + 3 * (0 : ℝ)) ^ 2 = -1 by norm_num, Real.dist_eq, abs_lt] at hdist
      linarith [hdist.1]
    let c : ℝ := 1 + 2 * η
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hc' : c ^ 2 < (1 + 3 * η) ^ 2 := by dsimp only [c]; nlinarith
    have hgam := biasCorrected_gamma_tail_bounds hk hθ_pos hθ_zero hθ_sqrt hc_pos
    have hgam_ev : ∀ᶠ n in atTop,
        Real.exp (-(1 + 3 * η) ^ 2 * lam n) ≤
          (μE n).real {δ | s * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) >
            ((k n - 1 : ℕ) : ℝ) * (c * θ n)} := by
      rcases hs with rfl | rfl
      · filter_upwards [hk.eventually_le 2, hk.eventually_lt, hlam.eventually_gt_atTop 0,
          hgam.1.eventually (Ioi_mem_nhds (show -(1 + 3 * η) ^ 2 < -(c ^ 2) by linarith)),
          hgam.1.eventually (Iio_mem_nhds (show -(c ^ 2) < 0 by nlinarith))] with
          n hk2 hkn hlam_n hg hg_neg
        have heq : {δ : Fin n → ℝ |
            1 * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) > ((k n - 1 : ℕ) : ℝ) * (c * θ n)} =
            {δ | Sfn n δ ∈ Set.Ioi (((k n - 1 : ℕ) : ℝ) * (1 + c * θ n))} := by
          ext δ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, one_mul]; constructor <;> intro h <;>
            linarith
        rw [heq, hgamma_law n hk2 hkn.le _ measurableSet_Ioi]
        have hp_pos : 0 < (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
            {y | ((k n - 1 : ℕ) : ℝ) * (1 + c * θ n) < y} := by
          by_contra hp; push Not at hp
          have h0 : (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
              {y | ((k n - 1 : ℕ) : ℝ) * (1 + c * θ n) < y} = 0 :=
            le_antisymm hp measureReal_nonneg
          rw [h0, Real.log_zero, mul_zero] at hg_neg; exact lt_irrefl 0 hg_neg
        have hlog : -(1 + 3 * η) ^ 2 * lam n ≤
            Real.log ((gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
              {y | ((k n - 1 : ℕ) : ℝ) * (1 + c * θ n) < y}) := by
          have h1 := mul_le_mul_of_nonneg_left hg.le hlam_n.le
          rwa [← mul_assoc, mul_inv_cancel₀ hlam_n.ne', one_mul, mul_comm (lam n)] at h1
        exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hp_pos)
      · filter_upwards [hk.eventually_le 2, hk.eventually_lt, hlam.eventually_gt_atTop 0,
          hgam.2.eventually (Ioi_mem_nhds (show -(1 + 3 * η) ^ 2 < -(c ^ 2) by linarith)),
          hgam.2.eventually (Iio_mem_nhds (show -(c ^ 2) < 0 by nlinarith))] with
          n hk2 hkn hlam_n hg hg_neg
        have heq : {δ : Fin n → ℝ |
            (-1) * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) > ((k n - 1 : ℕ) : ℝ) * (c * θ n)} =
            {δ | Sfn n δ ∈ Set.Iio (((k n - 1 : ℕ) : ℝ) * (1 - c * θ n))} := by
          ext δ; simp only [Set.mem_ofPred_eq, Set.mem_Iio]; constructor <;> intro h <;> linarith
        rw [heq, hgamma_law n hk2 hkn.le _ measurableSet_Iio]
        have hp_pos : 0 < (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
            {y | y < ((k n - 1 : ℕ) : ℝ) * (1 - c * θ n)} := by
          by_contra hp; push Not at hp
          have h0 : (gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
              {y | y < ((k n - 1 : ℕ) : ℝ) * (1 - c * θ n)} = 0 :=
            le_antisymm hp measureReal_nonneg
          rw [h0, Real.log_zero, mul_zero] at hg_neg; exact lt_irrefl 0 hg_neg
        have hlog : -(1 + 3 * η) ^ 2 * lam n ≤
            Real.log ((gammaMeasure ((k n - 1 : ℕ) : ℝ) 1).real
              {y | y < ((k n - 1 : ℕ) : ℝ) * (1 - c * θ n)}) := by
          have h1 := mul_le_mul_of_nonneg_left hg.le hlam_n.le
          rwa [← mul_assoc, mul_inv_cancel₀ hlam_n.ne', one_mul, mul_comm (lam n)] at h1
        exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hp_pos)
    have hlog2_lim : Tendsto (fun n ↦ Real.log (1 / 2) / lam n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlam
    filter_upwards [hk.eventually_le 2, hθ_pos, hθ_zero.eventually (Iio_mem_nhds (by norm_num :
        (0 : ℝ) < 1 / 4)), hlam.eventually_gt_atTop 0,
      hkθ_top.eventually_ge_atTop (4 / η), hexp η hη0, hgam_ev,
      hBc_neg ((1 + 3 * η) ^ 2) (by positivity),
      hlog2_lim.eventually (Ioi_mem_nhds (show x - -(1 + 3 * η) ^ 2 < 0 by linarith))] with
      n hk2 hθn hθ_q hlam_n hkθ_ge hexp_n hgam_n hBc_n hlog2
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    have hkm1_cast : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    let G : Set (Fin n → ℝ) :=
      {δ | s * (Sfn n δ - ((k n - 1 : ℕ) : ℝ)) > ((k n - 1 : ℕ) : ℝ) * (c * θ n)}
    have hsub : G ⊆ E_n n ∪ (B n)ᶜ := fun δ hδ ↦ by
      by_cases hB : δ ∈ B n
      · left
        have hbd := abs_le.mp (hexp_n δ hB)
        have h4k : 4 ≤ η * ((k n : ℝ) * θ n) := (div_le_iff₀ hη0).mp hkθ_ge |>.trans_eq (by ring)
        rcases hs with rfl | rfl
        · have hS_gt : ((k n - 1 : ℕ) : ℝ) * (1 + c * θ n) < Sfn n δ := by
            simp only [G, Set.mem_ofPred_eq, gt_iff_lt, one_mul] at hδ; linarith
          have hS_div : 1 + (1 + η) * θ n < Sfn n δ / (k n : ℝ) := by
            rw [lt_div_iff₀ hk_pos]
            rw [hkm1_cast] at hS_gt; dsimp only [c] at hS_gt; nlinarith
          simp only [E_n, Set.mem_ofPred_eq, one_mul]; linarith [hbd.1]
        · have hS_lt : Sfn n δ < ((k n - 1 : ℕ) : ℝ) * (1 - c * θ n) := by
            simp only [G, Set.mem_ofPred_eq, gt_iff_lt] at hδ; linarith
          have hS_div : Sfn n δ / (k n : ℝ) < 1 - (1 + η) * θ n := by
            rw [div_lt_iff₀ hk_pos]
            rw [hkm1_cast] at hS_lt; dsimp only [c] at hS_lt; nlinarith
          simp only [E_n, Set.mem_ofPred_eq]; linarith [hbd.2]
      · exact Or.inr hB
    have hreal_ge : (1 / 2) * Real.exp (-(1 + 3 * η) ^ 2 * lam n) ≤ (μE n).real (E_n n) := by
      have hu : (μE n).real G ≤ (μE n).real (E_n n) + (μE n).real (B n)ᶜ :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      linarith [Real.exp_pos (-(1 + 3 * η) ^ 2 * lam n)]
    have henn_ge : ENNReal.ofReal ((1 / 2) * Real.exp (-(1 + 3 * η) ^ 2 * lam n)) ≤
        μE n (E_n n) := by
      rw [← ofReal_measureReal (measure_ne_top (μE n) _)]
      exact ENNReal.ofReal_le_ofReal hreal_ge
    have hlog_ge : ((Real.log (1 / 2) - (1 + 3 * η) ^ 2 * lam n : ℝ) : EReal) ≤
        ENNReal.log (μE n (E_n n)) := by
      refine (Eq.trans ?_ (ENNReal.log_ofReal_of_pos (by positivity)).symm).trans_le
        (ENNReal.log_monotone henn_ge)
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring_nf
    exact (EReal.coe_lt_coe_iff.mpr (by
      rw [sub_div, mul_div_cancel_right₀ _ hlam_n.ne']; linarith)).trans_le
      (ereal_coe_div_le_div_coe hlam_n hlog_ge)
  have hlo : (-1 : EReal) ≤
      Filter.liminf (fun n ↦ ENNReal.log (μE n (E_n n)) / ((lam n : ℝ) : EReal)) atTop := by
    rw [Filter.le_liminf_iff]
    intro b hb
    cases b with
    | top => exact absurd hb (by simp)
    | bot => exact (hlo_real (-2) (by norm_num)).mono fun _ h ↦ (EReal.bot_lt_coe _).trans h
    | coe x => exact hlo_real x (EReal.coe_lt_coe_iff.mp hb)
  have hmain := tendsto_neg_log_div_of_limsup_le_and_le_liminf hlam hup hlo
  exact hmain.congr' (hprob_eq.mono fun _ h ↦ by simp only [h, lam])

/-- Upper tail of `\label{thm:hill-bias-corrected}`: moderate deviations for the bias-corrected
Hill estimator when $\rho < 0$ and $|A(n/k)| = \mathcal{O}(\theta_k)$. -/
theorem thm_hill_bias_corrected_upperTail {U : ℝ → ℝ} {α ρ : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ}
    {θ : ℕ → ℝ} (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0)
    (hk : IsIntermediateSeq k) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hA_bigO : (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))|) =O[atTop] θ) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * biasCorrectedHillStat (k n) A ρ x})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have h := thm_hill_bias_corrected_signed (s := 1) (Or.inl rfl) hsoc hρ hk hθ_pos hθ_zero
    hθ_sqrt hA_bigO
  refine h.congr fun n ↦ ?_
  have hset : {x : Fin n → ℝ | θ n < 1 * (α * biasCorrectedHillStat (k n) A ρ x - 1)} =
      {x : Fin n → ℝ | 1 + θ n < α * biasCorrectedHillStat (k n) A ρ x} := by
    ext x; simp only [Set.mem_ofPred_eq, one_mul]; constructor <;> intro hx <;> linarith
  rw [hset]

/-- Lower tail of `\label{thm:hill-bias-corrected}`: moderate deviations for the bias-corrected
Hill estimator when $\rho < 0$ and $|A(n/k)| = \mathcal{O}(\theta_k)$. -/
theorem thm_hill_bias_corrected_lowerTail {U : ℝ → ℝ} {α ρ : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ}
    {θ : ℕ → ℝ} (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0)
    (hk : IsIntermediateSeq k) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hA_bigO : (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))|) =O[atTop] θ) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * biasCorrectedHillStat (k n) A ρ x < 1 - θ n})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have h := thm_hill_bias_corrected_signed (s := -1) (Or.inr rfl) hsoc hρ hk hθ_pos hθ_zero
    hθ_sqrt hA_bigO
  refine h.congr fun n ↦ ?_
  have hset : {x : Fin n → ℝ | θ n < (-1) * (α * biasCorrectedHillStat (k n) A ρ x - 1)} =
      {x : Fin n → ℝ | α * biasCorrectedHillStat (k n) A ρ x < 1 - θ n} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro hx <;> linarith
  rw [hset]

/-! ### 3. Hill Moderate Deviations for $\rho < 0$ (`\label{cor:hill-rho-neg}`) -/

private lemma cor_hill_rho_neg_signed {U : ℝ → ℝ} {α ρ s : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ}
    {θ : ℕ → ℝ} (hs : s = 1 ∨ s = -1) (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0)
    (hk : IsIntermediateSeq k) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))| / θ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | θ n < s * (α * hillStatFin (k n) x - 1)})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have hα : 0 < α := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).1
  have hA_zero : Tendsto A atTop (𝓝 0) :=
    (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).2.2.2.2.2.1
  let θ' : ℕ → ℝ := fun n ↦ θ n - s * (α / (1 - ρ)) * A ((n : ℝ) / (k n : ℝ))
  have hratio : Tendsto (fun n ↦ θ' n / θ n) atTop (𝓝 1) := by
    have hrem : Tendsto (fun n : ℕ ↦ s * (α / (1 - ρ)) * (A ((n : ℝ) / (k n : ℝ)) / θ n))
        atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ A ((n : ℝ) / (k n : ℝ)) / θ n) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (hθ_A.congr' ?_)
        filter_upwards [hθ_pos] with n hθn
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hθn]
      simpa using (tendsto_const_nhds (x := s * (α / (1 - ρ)))).mul hdiv0
    have hsub : Tendsto (fun n : ℕ ↦ 1 - s * (α / (1 - ρ)) * (A ((n : ℝ) / (k n : ℝ)) / θ n))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hrem
    refine hsub.congr' (hθ_pos.mono fun n hθn ↦ ?_)
    dsimp only [θ']; field_simp [hθn.ne']
  have hθ'_pos : ∀ᶠ n in atTop, 0 < θ' n := by
    filter_upwards [hθ_pos, hratio.eventually (Ioi_mem_nhds zero_lt_one)] with n hθn hr
    have := mul_pos hr hθn; rwa [div_mul_cancel₀ _ hθn.ne'] at this
  have hθ'_zero : Tendsto θ' atTop (𝓝 0) := by
    simpa [θ'] using hθ_zero.sub ((tendsto_const_nhds (x := s * (α / (1 - ρ)))).mul
      (hA_zero.comp hk.tendsto_div_atTop))
  have hθ'_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ' n) ^ 2) atTop atTop := by
    refine ((hratio.pow 2).pos_mul_atTop (by norm_num : (0 : ℝ) < 1 ^ 2) hθ_sqrt).congr' ?_
    filter_upwards [hθ_pos] with n hθn
    field_simp [hθn.ne']
  have hA_bigO' : (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))|) =O[atTop] θ' := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hθ_pos, hθ'_pos, hθ_A.eventually (Iio_mem_nhds one_pos),
      hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
      n hθn hθ'n hA1 hr2
    simp only [Real.norm_eq_abs, abs_abs, abs_of_pos hθ'n]
    have h1 : |A ((n : ℝ) / (k n : ℝ))| ≤ θ n := ((div_lt_one hθn).mp hA1).le
    have h2 : θ n / 2 ≤ θ' n := by
      have := (lt_div_iff₀ hθn).mp hr2; linarith
    linarith
  have hbc := thm_hill_bias_corrected_signed hs hsoc hρ hk hθ'_pos hθ'_zero hθ'_sqrt hA_bigO'
  have hset : ∀ n : ℕ,
      {x : Fin n → ℝ | θ' n < s * (α * biasCorrectedHillStat (k n) A ρ x - 1)} =
        {x : Fin n → ℝ | θ n < s * (α * hillStatFin (k n) x - 1)} := fun n ↦ by
    ext x; simp only [Set.mem_ofPred_eq, biasCorrectedHillStat_def, θ']
    have h1 : s * (α * (hillStatFin (k n) x - A ((n : ℝ) / (k n : ℝ)) / (1 - ρ)) - 1) =
        s * (α * hillStatFin (k n) x - 1) - s * (α / (1 - ρ)) * A ((n : ℝ) / (k n : ℝ)) := by
      ring
    rw [h1]; constructor <;> intro hx <;> linarith
  have hbc' : Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
      {x : Fin n → ℝ | θ n < s * (α * hillStatFin (k n) x - 1)})) /
      ((((k n : ℝ) * (θ' n) ^ 2 / 2 : ℝ) : EReal))) atTop (𝓝 (1 : EReal)) := by
    simpa only [hset] using hbc
  have hsq_rat : Tendsto (fun n ↦ (((θ' n / θ n) ^ 2 : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) := by
    simpa using EReal.tendsto_coe.mpr (hratio.pow 2)
  have hprod := (EReal.tendsto_mul (Or.inl one_ne_zero) (Or.inl one_ne_zero)
    (Or.inr one_ne_zero) (Or.inr one_ne_zero)).comp (hbc'.prodMk_nhds hsq_rat)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hk.eventually_le 1, hθ_pos, hθ'_pos] with n hk1 hθn hθ'n
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hrat_eq : ((k n : ℝ) * (θ' n) ^ 2 / 2) / ((k n : ℝ) * (θ n) ^ 2 / 2) =
      (θ' n / θ n) ^ 2 := by field_simp [hk_pos.ne', hθn.ne']
  dsimp only [Function.comp_apply]
  rw [← hrat_eq]
  exact ereal_div_mul_div_coe (by positivity) (by positivity)

/-- Upper tail of `\label{cor:hill-rho-neg}`: moderate deviations for the Hill estimator under
second-order regular variation with $\rho < 0$ and $\theta_k \gg |A(n/k)| + k^{-1/2}$. -/
theorem cor_hill_rho_neg_upperTail {U : ℝ → ℝ} {α ρ : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))| / θ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have h := cor_hill_rho_neg_signed (s := 1) (Or.inl rfl) hsoc hρ hk hθ_pos hθ_zero hθ_sqrt hθ_A
  refine h.congr fun n ↦ ?_
  have hset : {x : Fin n → ℝ | θ n < 1 * (α * hillStatFin (k n) x - 1)} =
      {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x} := by
    ext x; simp only [Set.mem_ofPred_eq, one_mul]; constructor <;> intro hx <;> linarith
  rw [hset]

/-- Lower tail of `\label{cor:hill-rho-neg}`: moderate deviations for the Hill estimator under
second-order regular variation with $\rho < 0$ and $\theta_k \gg |A(n/k)| + k^{-1/2}$. -/
theorem cor_hill_rho_neg_lowerTail {U : ℝ → ℝ} {α ρ : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))| / θ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have h := cor_hill_rho_neg_signed (s := -1) (Or.inr rfl) hsoc hρ hk hθ_pos hθ_zero hθ_sqrt hθ_A
  refine h.congr fun n ↦ ?_
  have hset : {x : Fin n → ℝ | θ n < (-1) * (α * hillStatFin (k n) x - 1)} =
      {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro hx <;> linarith
  rw [hset]

/-! ### 4. Conservativeness Corollaries (`\label{cor:bias-corrected-conservative}`,
`\label{eq:original-hill-decay}`) -/

/-- Part 1 of `\label{cor:bias-corrected-conservative}`: the rescaled bias-corrected Hill
estimator achieves decay rate $(k / 2)\theta_k^2$ whenever $k^{-1/2} \ll \theta_k \ll 1$ and
$|A(n/k)| = \mathcal{O}(\theta_k)$. -/
theorem cor_bias_corrected_conservative_part1 {U : ℝ → ℝ} {α ρ : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ}
    {θ : ℕ → ℝ} (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0)
    (hk : IsIntermediateSeq k) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hA_bigO : (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))|) =O[atTop] θ) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ |
          ENNReal.ofReal α < rescaledBiasCorrectedHillEstimator (θ n) (k n) n A ρ x})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have hα : 0 < α := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).1
  refine (thm_hill_bias_corrected_lowerTail hsoc hρ hk hθ_pos hθ_zero hθ_sqrt hA_bigO).congr' ?_
  filter_upwards [hθ_zero.eventually (Iio_mem_nhds one_pos)] with n hθ1
  have hset : {x : Fin n → ℝ | α * biasCorrectedHillStat (k n) A ρ x < 1 - θ n} =
      {x : Fin n → ℝ |
        ENNReal.ofReal α < rescaledBiasCorrectedHillEstimator (θ n) (k n) n A ρ x} := by
    ext x; simp only [Set.mem_ofPred_eq, rescaledBiasCorrectedHillEstimator_def]
    exact (ofReal_lt_recipEstimator_iff (sub_pos.mpr hθ1) hα).symm
  rw [hset]

/-- Part 2 of `\label{cor:bias-corrected-conservative}`: decay rate of the unadjusted rescaled
Hill estimator $\hat\alpha^{(\theta_k)}_{k,n}$ for any $\theta_k \to 0$ (in particular
$\theta_k \ge 0$) when $\sqrt{k}|A(n/k)| \to \infty$ and
$\liminf \theta_k / |A(n/k)| > -\frac{\alpha}{1-\rho}\mathrm{sgn}(A(\infty))$. -/
theorem cor_bias_corrected_conservative_part2 {U : ℝ → ℝ} {α ρ sgn : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ}
    {θ : ℕ → ℝ} (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0)
    (hk : IsIntermediateSeq k) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hA_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|) atTop atTop)
    (hsgn_mem : sgn = 1 ∨ sgn = -1) (hsgn : ∀ᶠ t in atTop, 0 < sgn * A t)
    (hliminf : ((-(α / (1 - ρ)) * sgn : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ ↦ ((θ n / |A ((n : ℝ) / (k n : ℝ))| : ℝ) : EReal)) atTop) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal α < rescaledHillEstimator (θ n) (k n) n x})) /
        ((((k n : ℝ) * (θ n + α / (1 - ρ) * A ((n : ℝ) / (k n : ℝ))) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have hα : 0 < α := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).1
  have hA_zero : Tendsto A atTop (𝓝 0) :=
    (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).2.2.2.2.2.1
  set L : EReal :=
    Filter.liminf (fun n : ℕ ↦ ((θ n / |A ((n : ℝ) / (k n : ℝ))| : ℝ) : EReal)) atTop with hL_def
  obtain ⟨c, hc_gt, hc_lt⟩ : ∃ c : ℝ, -(α / (1 - ρ)) * sgn < c ∧ (c : EReal) < L := by
    cases hL : L with
    | bot => rw [hL] at hliminf; exact absurd hliminf (not_lt_of_ge bot_le)
    | top => exact ⟨-(α / (1 - ρ)) * sgn + 1, by linarith, EReal.coe_lt_top _⟩
    | coe l =>
      have hl : -(α / (1 - ρ)) * sgn < l := by
        rw [hL] at hliminf; exact EReal.coe_lt_coe_iff.mp hliminf
      exact ⟨(-(α / (1 - ρ)) * sgn + l) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  let δ : ℝ := c + (α / (1 - ρ)) * sgn
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let θ' : ℕ → ℝ := fun n ↦ θ n + α / (1 - ρ) * A ((n : ℝ) / (k n : ℝ))
  have hA_sgn : ∀ᶠ n : ℕ in atTop, 0 < |A ((n : ℝ) / (k n : ℝ))| ∧
      A ((n : ℝ) / (k n : ℝ)) = sgn * |A ((n : ℝ) / (k n : ℝ))| := by
    filter_upwards [hk.tendsto_div_atTop.eventually hsgn] with n hn
    rcases hsgn_mem with rfl | rfl
    · rw [one_mul] at hn
      exact ⟨abs_pos.mpr hn.ne', by rw [one_mul, abs_of_pos hn]⟩
    · have hneg : A ((n : ℝ) / (k n : ℝ)) < 0 := by linarith
      exact ⟨abs_pos.mpr hneg.ne, by rw [abs_of_neg hneg]; ring⟩
  have hc_lt' : (c : EReal) <
      Filter.liminf (fun n : ℕ ↦ ((θ n / |A ((n : ℝ) / (k n : ℝ))| : ℝ) : EReal)) atTop :=
    hL_def ▸ hc_lt
  have hθ'_ge : ∀ᶠ n : ℕ in atTop, δ * |A ((n : ℝ) / (k n : ℝ))| < θ' n := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hc_lt', hA_sgn] with n hc_n ⟨hApos, hAsgn⟩
    have hc_r : c < θ n / |A ((n : ℝ) / (k n : ℝ))| := EReal.coe_lt_coe_iff.mp hc_n
    have hmul : c * |A ((n : ℝ) / (k n : ℝ))| < θ n := (lt_div_iff₀ hApos).mp hc_r
    have hθ'eq : θ' n = θ n + α / (1 - ρ) * (sgn * |A ((n : ℝ) / (k n : ℝ))|) := by
      dsimp only [θ']; congr 2
    rw [hθ'eq]; dsimp only [δ]; nlinarith
  have hθ'_pos : ∀ᶠ n in atTop, 0 < θ' n := by
    filter_upwards [hθ'_ge, hA_sgn] with n hge ⟨hApos, _⟩
    exact (mul_pos hδ_pos hApos).trans hge
  have hθ'_zero : Tendsto θ' atTop (𝓝 0) := by
    simpa [θ'] using hθ_zero.add ((tendsto_const_nhds (x := α / (1 - ρ))).mul
      (hA_zero.comp hk.tendsto_div_atTop))
  have hθ'_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ' n) ^ 2) atTop atTop := by
    have hsq_top : Tendsto (fun n ↦ (δ * (Real.sqrt (k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|)) ^ 2)
        atTop atTop := by
      have h1 : Tendsto (fun n ↦ δ * (Real.sqrt (k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|))
          atTop atTop := hA_sqrt.const_mul_atTop hδ_pos
      exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
    refine Filter.tendsto_atTop_mono' _ ?_ hsq_top
    filter_upwards [hθ'_ge, hA_sgn] with n hge ⟨hApos, _⟩
    have hsq : (δ * |A ((n : ℝ) / (k n : ℝ))|) ^ 2 ≤ (θ' n) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hδ_pos hApos).le hge.le 2
    calc (δ * (Real.sqrt (k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|)) ^ 2
        = (Real.sqrt (k n : ℝ)) ^ 2 * (δ * |A ((n : ℝ) / (k n : ℝ))|) ^ 2 := by ring
      _ = (k n : ℝ) * (δ * |A ((n : ℝ) / (k n : ℝ))|) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ (k n : ℝ) * (θ' n) ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have hA_bigO : (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))|) =O[atTop] θ' := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨δ⁻¹, ?_⟩
    filter_upwards [hθ'_ge, hθ'_pos] with n hge hθ'n
    simp only [Real.norm_eq_abs, abs_abs, abs_of_pos hθ'n]
    have h1 := mul_le_mul_of_nonneg_left hge.le (inv_nonneg.mpr hδ_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul] at h1
  refine (thm_hill_bias_corrected_lowerTail hsoc hρ hk hθ'_pos hθ'_zero hθ'_sqrt hA_bigO).congr' ?_
  filter_upwards [hθ_zero.eventually (Iio_mem_nhds one_pos)] with n hθ1
  have hset : {x : Fin n → ℝ | α * biasCorrectedHillStat (k n) A ρ x < 1 - θ' n} =
      {x : Fin n → ℝ | ENNReal.ofReal α < rescaledHillEstimator (θ n) (k n) n x} := by
    ext x
    simp only [Set.mem_ofPred_eq, biasCorrectedHillStat_def, rescaledHillEstimator_def, θ',
      ofReal_lt_recipEstimator_iff (sub_pos.mpr hθ1) hα]
    have hid : α * (hillStatFin (k n) x - A ((n : ℝ) / (k n : ℝ)) / (1 - ρ)) =
        α * hillStatFin (k n) x - α / (1 - ρ) * A ((n : ℝ) / (k n : ℝ)) := by ring
    rw [hid]; constructor <;> intro hx <;> linarith
  rw [hset]

/-- Part 3 of `\label{cor:bias-corrected-conservative}` (`\label{eq:original-hill-decay}`):
if $\sqrt{k}\,A(n/k) \to +\infty$, then the unmodified Hill estimator $\hat\alpha_{k,n} = 1/H_{k,n}$
has exceedance decay rate $\frac{k\alpha^2}{2(1-\rho)^2}A(n/k)^2$. -/
theorem cor_bias_corrected_conservative_part3 {U : ℝ → ℝ} {α ρ : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0) (hk : IsIntermediateSeq k)
    (hA_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop atTop) :
    Tendsto (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal α < rescaledHillEstimator 0 (k n) n x})) /
        ((((k n : ℝ) * α ^ 2 / (2 * (1 - ρ) ^ 2) * (A ((n : ℝ) / (k n : ℝ))) ^ 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) := by
  have hα : 0 < α := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).1
  have hA_ev_pos : ∀ᶠ n : ℕ in atTop, 0 < A ((n : ℝ) / (k n : ℝ)) := by
    filter_upwards [hA_sqrt.eventually_gt_atTop 0] with n hn
    by_contra hle; push Not at hle
    exact not_le.mpr hn (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hle)
  have hA_pos : ∀ᶠ t in atTop, 0 < A t := by
    rcases eventually_pos_or_neg_of_satisfiesSecondOrderCond hsoc with hp | hn
    · exact hp
    · exfalso
      obtain ⟨n, h1, h2⟩ := (hA_ev_pos.and (hk.tendsto_div_atTop.eventually hn)).exists
      exact lt_asymm h1 h2
  have hA_sqrt_abs :
      Tendsto (fun n : ℕ ↦ Real.sqrt (k n : ℝ) * |A ((n : ℝ) / (k n : ℝ))|) atTop atTop :=
    hA_sqrt.congr' (hA_ev_pos.mono fun _ h ↦ by dsimp only; rw [abs_of_pos h])
  have hliminf : ((-(α / (1 - ρ)) * (1 : ℝ) : ℝ) : EReal) <
      Filter.liminf (fun n : ℕ ↦ (((0 : ℝ) / |A ((n : ℝ) / (k n : ℝ))| : ℝ) : EReal)) atTop := by
    have hzero : (fun n : ℕ ↦ (((0 : ℝ) / |A ((n : ℝ) / (k n : ℝ))| : ℝ) : EReal)) =
        fun _ ↦ (0 : EReal) := by funext n; simp
    rw [hzero, liminf_const]
    exact EReal.coe_lt_coe_iff.mpr (by
      have h1ρ : 0 < 1 - ρ := by linarith
      have : 0 < α / (1 - ρ) := div_pos hα h1ρ
      linarith)
  have h2 := cor_bias_corrected_conservative_part2 (sgn := 1) (θ := fun _ ↦ 0) hsoc hρ hk
    tendsto_const_nhds hA_sqrt_abs (Or.inl rfl)
    (hA_pos.mono fun _ h ↦ by simpa using h) hliminf
  refine h2.congr fun n ↦ ?_
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have hden : (k n : ℝ) * (0 + α / (1 - ρ) * A ((n : ℝ) / (k n : ℝ))) ^ 2 / 2 =
      (k n : ℝ) * α ^ 2 / (2 * (1 - ρ) ^ 2) * (A ((n : ℝ) / (k n : ℝ))) ^ 2 := by
    field_simp [h1ρ]; ring
  rw [hden]

/-- `IsConservativeAtRateOnSOC` form of Part 1 of `\label{cor:bias-corrected-conservative}`. -/
theorem cor_bias_corrected_isConservativeAtRateOnSOC {ρ : ℝ} {A : ℝ → ℝ} {k : ℕ → ℕ}
    {θ : ℕ → ℝ} (hρ : ρ < 0) (hk : IsIntermediateSeq k)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hA_bigO : (fun n : ℕ ↦ |A ((n : ℝ) / (k n : ℝ))|) =O[atTop] θ) :
    IsConservativeAtRateOnSOC
      (fun n ↦ rescaledBiasCorrectedHillEstimator (θ n) (k n) n A ρ)
      (fun n ↦ (k n : ℝ) * (θ n) ^ 2 / 2) A ρ := by
  rw [isConservativeAtRateOnSOC_def]
  exact ⟨fun n ↦ measurable_rescaledBiasCorrectedHillEstimator (θ n) (k n) n A ρ,
    hθ_sqrt.atTop_div_const two_pos,
    fun _ _ _ _ hsoc ↦
      (cor_bias_corrected_conservative_part1 hsoc hρ hk hθ_pos hθ_zero hθ_sqrt
        hA_bigO).liminf_eq.ge⟩

end Papers.arxiv_2609_31127
