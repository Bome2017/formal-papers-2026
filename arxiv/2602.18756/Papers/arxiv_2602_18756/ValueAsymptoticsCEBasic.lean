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

public import Papers.arxiv_2602_18756.Recursions
public import Papers.arxiv_2602_18756.ValueAsymptoticsGumbel

/-!
# Certainty-Equivalent Layer-Cake Recursion, Hit Probabilities, and Tail-Integral Limits

General layer-cake identity and certainty-equivalent (CE) recursion without assuming CDF
continuity, together with universal CE hit/survival probability limits `n * P(X ≥ q_{n,k}) → k`
and `n * S(q_{n,k}) → k` and tail-integral asymptotics across the Fréchet (`γ > 0`), reversed
Weibull (`γ < 0`), and Gumbel (`γ = 0`) extreme-value domains of attraction for
`arXiv:2602.18756`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

/-! ### 1. General Layer-Cake Identity and Exact CE Recursion -/

theorem ceThreshold_eq_evtQuantile_div (μ : Measure ℝ) {k : ℕ} (n : ℕ) :
    ceThreshold μ n k = evtQuantile μ ((n : ℝ) / (k : ℝ)) := by
  rw [ceThreshold_def, evtQuantile_def, one_div_div]

theorem setIntegral_Ici_eq_mul_add_integral_survivalFun (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (q : ℝ) :
    ∫ x in Set.Ici q, x ∂μ = q * μ.real (Set.Ici q) + ∫ u in Set.Ioi q, survivalFun μ u := by
  rw [integral_survivalFun_Ioi_eq_setIntegral_sub hint q]
  have hsub_eq : ∫ x in Set.Ici q, (x - q) ∂μ = ∫ x in Set.Ioi q, (x - q) ∂μ := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
    congr 1; ext x
    rcases lt_trichotomy x q with hlt | rfl | hgt
    · rw [Set.indicator_of_notMem (not_le.mpr hlt), Set.indicator_of_notMem (not_lt.mpr hlt.le)]
    · rw [Set.indicator_of_mem le_rfl, sub_self, Set.indicator_of_notMem (lt_irrefl _)]
    · rw [Set.indicator_of_mem hgt.le, Set.indicator_of_mem hgt]
  have hadd : ∫ x in Set.Ici q, x ∂μ =
      (∫ _ in Set.Ici q, q ∂μ) + ∫ x in Set.Ici q, (x - q) ∂μ := by
    have hint_c : IntegrableOn (fun _ : ℝ ↦ q) (Set.Ici q) μ :=
      integrableOn_const (hs := measure_ne_top μ _)
    have hint_sub : IntegrableOn (fun x : ℝ ↦ x - q) (Set.Ici q) μ :=
      (hint.sub (integrable_const q)).integrableOn
    rw [← integral_add hint_c hint_sub]
    refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
    ring
  rw [hadd, setIntegral_const, smul_eq_mul, mul_comm _ q, hsub_eq]

theorem ceValue_rec_exact (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (n k : ℕ) :
    let q := ceThreshold μ (n + 1) (k + 1)
    let p := μ.real (Set.Ici q)
    ceValue μ (n + 1) (k + 1) =
      (1 - p) * ceValue μ n (k + 1) + p * ceValue μ n k +
        q * p + ∫ u in Set.Ioi q, survivalFun μ u := by
  dsimp only
  let q := ceThreshold μ (n + 1) (k + 1)
  have hdisj : Disjoint (Set.Ici q) (Set.Iio q) :=
    Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
  have hunion : Set.Ici q ∪ Set.Iio q = Set.univ := by ext x; simp
  have hpart : μ.real (Set.Ici q) + μ.real (Set.Iio q) = 1 := by
    rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
  have hIio : μ.real (Set.Iio q) = 1 - μ.real (Set.Ici q) := by linarith
  rw [ceValue_succ_succ]
  dsimp only
  rw [hIio, setIntegral_Ici_eq_mul_add_integral_survivalFun μ hint q]
  ring

theorem ceValue_deficiency_rec_exact (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (xStar : ℝ) (n k : ℕ) :
    let q := ceThreshold μ (n + 1) (k + 1)
    let p := μ.real (Set.Ici q)
    ((k + 1 : ℕ) : ℝ) * xStar - ceValue μ (n + 1) (k + 1) =
      (1 - p) * (((k + 1 : ℕ) : ℝ) * xStar - ceValue μ n (k + 1)) +
        p * ((k : ℝ) * xStar - ceValue μ n k) +
        p * (xStar - q) - ∫ u in Set.Ioi q, survivalFun μ u := by
  have hrec := ceValue_rec_exact μ hint n k
  dsimp only at hrec ⊢
  rw [hrec]
  push_cast
  ring

/-! ### 2. Smooth Sequence Ratios and General CE Probability Sandwich -/

theorem tendsto_smooth_div_succ_and_diff {v : ℕ → ℝ} {γ : ℝ}
    (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ v n / v (n + 1)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (v n / v (n + 1) - 1)) atTop (𝓝 (-γ)) := by
  have hv_succ : Tendsto (fun n : ℕ ↦ (n : ℝ) * (v (n + 1) / v n - 1)) atTop (𝓝 γ) :=
    Asymptotics.tendsto_mul_div_succ_sub_one_of_tendsto_mul_one_sub_div hv_pos hv_diff
  have hv_rat : Tendsto (fun n : ℕ ↦ v n / v (n + 1)) atTop (𝓝 1) := by
    have h1 := (hv_succ.div_atTop tendsto_natCast_atTop_atTop).add_const 1
    rw [zero_add] at h1
    have hrat_succ : Tendsto (fun n : ℕ ↦ v (n + 1) / v n) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [hv_pos, eventually_gt_atTop 0] with n _ hn0
      have hnR : (n : ℝ) ≠ 0 := by positivity
      field_simp [hnR]; ring
    have hinv := hrat_succ.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun n ↦ by rw [inv_div]
  have hv_lin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (v n / v (n + 1) - 1)) atTop (𝓝 (-γ)) := by
    have h1 := (hv_succ.neg).mul hv_rat
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
    field_simp [hvn.ne', hvn1.ne']
    ring
  exact ⟨hv_rat, hv_lin⟩

theorem mul_survivalFun_ceThreshold_le (μ : Measure ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * survivalFun μ (ceThreshold μ n k) ≤ (k : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp1 : 1 - (k : ℝ) / n < 1 := sub_lt_self 1 (div_pos hk_pos hn_pos)
  have hcdf := Measure.le_cdf_quantile μ hp1
  rw [← ceThreshold_def] at hcdf
  have hS : survivalFun μ (ceThreshold μ n k) ≤ (k : ℝ) / n := by
    rw [survivalFun_def]
    linarith
  exact (mul_le_mul_of_nonneg_left hS hn_pos.le).trans_eq (mul_div_cancel₀ _ hn_pos.ne')

theorem le_mul_measureReal_Ici_ceThreshold (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ) ≤ (n : ℝ) * μ.real (Set.Ici (ceThreshold μ n k)) := by
  filter_upwards [eventually_gt_atTop k] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le (hk.trans hn.le))
  have hp0 : 0 < 1 - (k : ℝ) / n := by
    rw [sub_pos, div_lt_one hn_pos]
    exact_mod_cast hn
  have hIio := Measure.measureReal_Iio_quantile_le μ hp0
  rw [← ceThreshold_def] at hIio
  have hdisj : Disjoint (Set.Ici (ceThreshold μ n k)) (Set.Iio (ceThreshold μ n k)) :=
    Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
  have hunion : Set.Ici (ceThreshold μ n k) ∪ Set.Iio (ceThreshold μ n k) = Set.univ := by
    ext x; simp
  have hpart : μ.real (Set.Ici (ceThreshold μ n k)) +
      μ.real (Set.Iio (ceThreshold μ n k)) = 1 := by
    rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
  have hIci : (k : ℝ) / n ≤ μ.real (Set.Ici (ceThreshold μ n k)) := by linarith
  exact (mul_div_cancel₀ (k : ℝ) hn_pos.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hIci hn_pos.le)

private theorem tendsto_ceThreshold_probs_of_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k)
    (hbd : ∀ ε > 0, ∃ l u : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, l n < ceThreshold μ n k ∧ ceThreshold μ n k ≤ u n) ∧
      (∀ᶠ n : ℕ in atTop, (n : ℝ) * survivalFun μ (l n) < (k : ℝ) + ε) ∧
      (∀ᶠ n : ℕ in atTop, (k : ℝ) - ε < (n : ℝ) * survivalFun μ (u n))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (ceThreshold μ n k)) atTop (𝓝 (k : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (Set.Ici (ceThreshold μ n k)))
        atTop (𝓝 (k : ℝ)) := by
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨l, u, hlu, _, hu_lim⟩ := hbd ε hε
    rw [← eventually_atTop]
    filter_upwards [mul_survivalFun_ceThreshold_le μ hk, hlu, hu_lim]
      with n hS_hi ⟨_, hqu⟩ hS_lo
    have hmono := mul_le_mul_of_nonneg_left (antitone_survivalFun μ hqu) (Nat.cast_nonneg n)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨l, u, hlu, hl_lim, _⟩ := hbd ε hε
    rw [← eventually_atTop]
    filter_upwards [le_mul_measureReal_Ici_ceThreshold μ hk, hlu, hl_lim]
      with n hIci_lo ⟨hlq, _⟩ hS_hi
    have hsub : Set.Ici (ceThreshold μ n k) ⊆ Set.Ioi (l n) := fun _ hx ↦ hlq.trans_le hx
    have hmeas : μ.real (Set.Ici (ceThreshold μ n k)) ≤ survivalFun μ (l n) := by
      rw [survivalFun_eq_measureReal_Ioi]
      exact measureReal_mono hsub
    have hmono := mul_le_mul_of_nonneg_left hmeas (Nat.cast_nonneg n)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ### 3. Fréchet Regime (`0 < γ`) -/

theorem tendsto_ceThreshold_div_evtQuantile_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ceThreshold μ n k / evtQuantile μ n) atTop (𝓝 ((k : ℝ) ^ (-γ))) := by
  have hrv := isRegularlyVarying_evtQuantile_frechet μ hγ hdoa
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlim := (hrv.tendsto_div (inv_pos.mpr hk_pos)).comp tendsto_natCast_atTop_atTop
  have heq : ((k : ℝ)⁻¹) ^ γ = (k : ℝ) ^ (-γ) := by
    rw [Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le]
  rw [heq] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ceThreshold_eq_evtQuantile_div, show (n : ℝ) / (k : ℝ) = (k : ℝ)⁻¹ * n by ring]

theorem tendsto_mul_probs_ceThreshold_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (ceThreshold μ n k)) atTop (𝓝 (k : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (Set.Ici (ceThreshold μ n k)))
        atTop (𝓝 (k : ℝ)) := by
  refine tendsto_ceThreshold_probs_of_bounds μ hk fun ε hε ↦ ?_
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let y₀ : ℝ := (k : ℝ) ^ (-γ)
  have hy₀_pos : 0 < y₀ := Real.rpow_pos_of_pos hk_pos _
  have hy₀_pow : y₀ ^ (-1 / γ) = (k : ℝ) := by
    dsimp [y₀]
    rw [← Real.rpow_mul hk_pos.le,
      show (-γ) * (-1 / γ) = (1 : ℝ) by field_simp [hγ.ne'], Real.rpow_one]
  have hcont : ContinuousAt (fun z : ℝ ↦ (z * y₀) ^ (-1 / γ)) 1 := by
    refine (continuousAt_id.mul continuousAt_const).rpow_const (Or.inl ?_)
    dsimp; linarith
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds _ hε))
  let δ : ℝ := min (η / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h1m_pos : 0 < (1 - δ) * y₀ := mul_pos (sub_pos.mpr hδ_lt1) hy₀_pos
  have h1p_pos : 0 < (1 + δ) * y₀ := mul_pos (by linarith) hy₀_pos
  have hlo_lt : (k : ℝ) - ε < ((1 + δ) * y₀) ^ (-1 / γ) := by
    have h1 := hball (Metric.mem_ball.mpr (show dist (1 + δ) 1 < η by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, one_mul, hy₀_pow, abs_lt] at h1
    linarith
  have hhi_lt : ((1 - δ) * y₀) ^ (-1 / γ) < (k : ℝ) + ε := by
    have h1 := hball (Metric.mem_ball.mpr (show dist (1 - δ) 1 < η by
      rw [Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, one_mul, hy₀_pow, abs_lt] at h1
    linarith
  have hq_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
    ((tendsto_evtQuantile_atTop_of_frechet μ hγ hdoa).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (0 : ℝ))
  have hrat := tendsto_ceThreshold_div_evtQuantile_frechet μ hγ hdoa hk
  refine ⟨fun n ↦ evtQuantile μ n * ((1 - δ) * y₀), fun n ↦ evtQuantile μ n * ((1 + δ) * y₀),
    ?_, ?_, ?_⟩
  · filter_upwards [hq_pos,
      hrat.eventually (Ioo_mem_nhds (by nlinarith : (1 - δ) * y₀ < y₀)
        (by nlinarith : y₀ < (1 + δ) * y₀))] with n hUn ⟨hr_lo, hr_hi⟩
    have h1 := (lt_div_iff₀ hUn).mp hr_lo
    have h2 := (div_lt_iff₀ hUn).mp hr_hi
    exact ⟨by nlinarith, by nlinarith⟩
  · exact (tendsto_mul_survivalFun_evtQuantile_frechet μ hγ hdoa h1m_pos).eventually
      (Iio_mem_nhds hhi_lt)
  · exact (tendsto_mul_survivalFun_evtQuantile_frechet μ hγ hdoa h1p_pos).eventually
      (Ioi_mem_nhds hlo_lt)

theorem tendsto_ceThreshold_tailIntegral_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ evtQuantile μ n) ~[atTop] v) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / v n) * ∫ u in Set.Ioi (ceThreshold μ n k), survivalFun μ u)
      atTop (𝓝 ((γ / (1 - γ)) * (k : ℝ) ^ (1 - γ))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hq_top : Tendsto (fun n : ℕ ↦ ceThreshold μ n k) atTop atTop := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const hk_pos
    exact ((tendsto_evtQuantile_atTop_of_frechet μ hγ0 hdoa).comp hdiv).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      exact (ceThreshold_eq_evtQuantile_div μ n).symm
  have hS_surv := (tendsto_mul_probs_ceThreshold_frechet μ hγ0 hdoa hk).1
  have hq_pos : ∀ᶠ n : ℕ in atTop, 0 < ceThreshold μ n k :=
    hq_top.eventually (eventually_gt_atTop (0 : ℝ))
  have hS_pos : ∀ᶠ n : ℕ in atTop, 0 < survivalFun μ (ceThreshold μ n k) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hS_surv.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < k))] with n hn hSn
    exact pos_of_mul_pos_right hSn (Nat.cast_nonneg n)
  have hg_pos : ∀ᶠ n : ℕ in atTop,
      0 < (γ / (1 - γ)) * ceThreshold μ n k * survivalFun μ (ceThreshold μ n k) := by
    filter_upwards [hq_pos, hS_pos] with n hqn hSn
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  have h_eq := (tailIntegral_equiv_frechet μ hγ0 hγ1 hdoa).comp_tendsto hq_top
  have h_lim := (Asymptotics.isEquivalent_iff_tendsto_one (hg_pos.mono fun _ h ↦ h.ne')).mp h_eq
  have hq_rat_v : Tendsto (fun n : ℕ ↦ ceThreshold μ n k / v n) atTop (𝓝 ((k : ℝ) ^ (-γ))) := by
    have hq_ne : ∀ᶠ n : ℕ in atTop, evtQuantile μ n ≠ 0 :=
      ((tendsto_evtQuantile_atTop_of_frechet μ hγ0 hdoa).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (0 : ℝ)) |>.mono
        fun _ h ↦ h.ne'
    have hUv : Tendsto (fun n : ℕ ↦ evtQuantile μ n / v n) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one (hv_pos.mono fun _ h ↦ h.ne')).mp hv_eq
    have hmul := (tendsto_ceThreshold_div_evtQuantile_frechet μ hγ0 hdoa hk).mul hUv
    rw [mul_one] at hmul
    exact hmul.congr' ((hq_ne.and hv_pos).mono fun n ⟨hUn, _⟩ ↦ by
      field_simp [hUn])
  have hprod := (h_lim.mul (hq_rat_v.const_mul (γ / (1 - γ)))).mul hS_surv
  rw [one_mul] at hprod
  have hlim_eq :
      (γ / (1 - γ)) * (k : ℝ) ^ (-γ) * (k : ℝ) = (γ / (1 - γ)) * (k : ℝ) ^ (1 - γ) := by
    have hexp : (k : ℝ) ^ (-γ) * (k : ℝ) = (k : ℝ) ^ (1 - γ) := by
      rw [mul_comm, ← Real.rpow_one_add' hk_pos.le (by linarith : 1 + -γ ≠ 0), sub_eq_add_neg]
    rw [mul_assoc, hexp]
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hv_pos, hg_pos] with n hvn hgn
  simp only [Pi.div_apply, Function.comp_apply]
  have hqn0 : ceThreshold μ n k ≠ 0 := by
    intro h0; simp [h0] at hgn
  have hSn0 : survivalFun μ (ceThreshold μ n k) ≠ 0 := by
    intro h0; simp [h0] at hgn
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  field_simp [hvn.ne', hqn0, hSn0, hγ0.ne', h1γ]

/-! ### 4. Reversed Weibull Regime (`γ < 0`) -/

theorem tendsto_gap_ceThreshold_div_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (xStar - ceThreshold μ n k) / (xStar - evtQuantile μ n))
      atTop (𝓝 ((k : ℝ) ^ (-γ))) := by
  have hrv := isRegularlyVarying_gap_weibull μ hγ hdoa hxStar
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlim := (hrv.tendsto_div (inv_pos.mpr hk_pos)).comp tendsto_natCast_atTop_atTop
  have heq : ((k : ℝ)⁻¹) ^ γ = (k : ℝ) ^ (-γ) := by
    rw [Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le]
  rw [heq] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ceThreshold_eq_evtQuantile_div, show (n : ℝ) / (k : ℝ) = (k : ℝ)⁻¹ * n by ring]

theorem tendsto_mul_probs_ceThreshold_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (ceThreshold μ n k)) atTop (𝓝 (k : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (Set.Ici (ceThreshold μ n k)))
        atTop (𝓝 (k : ℝ)) := by
  refine tendsto_ceThreshold_probs_of_bounds μ hk fun ε hε ↦ ?_
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let y₀ : ℝ := (k : ℝ) ^ (-γ)
  have hy₀_pos : 0 < y₀ := Real.rpow_pos_of_pos hk_pos _
  have hy₀_pow : y₀ ^ (-1 / γ) = (k : ℝ) := by
    dsimp [y₀]
    rw [← Real.rpow_mul hk_pos.le,
      show (-γ) * (-1 / γ) = (1 : ℝ) by calc (-γ) * (-1 / γ) = γ / γ := by ring
        _ = 1 := div_self hγ.ne,
      Real.rpow_one]
  have hcont : ContinuousAt (fun z : ℝ ↦ (z * y₀) ^ (-1 / γ)) 1 := by
    refine (continuousAt_id.mul continuousAt_const).rpow_const (Or.inl ?_)
    dsimp; linarith
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds _ hε))
  let δ : ℝ := min (η / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h1m_pos : 0 < (1 - δ) * y₀ := mul_pos (sub_pos.mpr hδ_lt1) hy₀_pos
  have h1p_pos : 0 < (1 + δ) * y₀ := mul_pos (by linarith) hy₀_pos
  have hlo_lt : (k : ℝ) - ε < ((1 - δ) * y₀) ^ (-1 / γ) := by
    have h1 := hball (Metric.mem_ball.mpr (show dist (1 - δ) 1 < η by
      rw [Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, one_mul, hy₀_pow, abs_lt] at h1
    linarith
  have hhi_lt : ((1 + δ) * y₀) ^ (-1 / γ) < (k : ℝ) + ε := by
    have h1 := hball (Metric.mem_ball.mpr (show dist (1 + δ) 1 < η by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, one_mul, hy₀_pow, abs_lt] at h1
    linarith
  have hgap_pos : ∀ᶠ n : ℕ in atTop, 0 < xStar - evtQuantile μ n :=
    (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦
      sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
        (one_lt_two.trans_le (Nat.cast_le.mpr hn)))
  have hrat := tendsto_gap_ceThreshold_div_weibull μ hγ hdoa hxStar hk
  refine ⟨fun n ↦ xStar - (xStar - evtQuantile μ n) * ((1 + δ) * y₀),
    fun n ↦ xStar - (xStar - evtQuantile μ n) * ((1 - δ) * y₀), ?_, ?_, ?_⟩
  · filter_upwards [hgap_pos,
      hrat.eventually (Ioo_mem_nhds (by nlinarith : (1 - δ) * y₀ < y₀)
        (by nlinarith : y₀ < (1 + δ) * y₀))] with n hgn ⟨hr_lo, hr_hi⟩
    have h1 := (lt_div_iff₀ hgn).mp hr_lo
    have h2 := (div_lt_iff₀ hgn).mp hr_hi
    exact ⟨by nlinarith, by nlinarith⟩
  · exact (tendsto_mul_survivalFun_weibull μ hγ hdoa hxStar h1p_pos).eventually
      (Iio_mem_nhds hhi_lt)
  · exact (tendsto_mul_survivalFun_weibull μ hγ hdoa hxStar h1m_pos).eventually
      (Ioi_mem_nhds hlo_lt)

theorem tendsto_ceThreshold_tailIntegral_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ xStar - evtQuantile μ n) ~[atTop] v) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / v n) * ∫ u in Set.Ioi (ceThreshold μ n k), survivalFun μ u)
      atTop (𝓝 ((-γ / (1 - γ)) * (k : ℝ) ^ (1 - γ))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hgap_U : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 (xStar - xStar)) :=
      (tendsto_const_nhds (x := xStar)).sub
        (EReal.tendsto_coe.mp (hxStar ▸ (tendsto_quantile_one_sub_inv_rightEndpoint μ).congr
          fun n ↦ by rw [evtQuantile_eq_quantile_one_sub_inv]))
    rwa [sub_self] at hlim
  have hgap_rat := tendsto_gap_ceThreshold_div_weibull μ hγ hdoa hxStar hk
  have hgap_q_pos : ∀ᶠ n : ℕ in atTop, 0 < xStar - ceThreshold μ n k := by
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [ceThreshold_eq_evtQuantile_div]
    refine sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar ?_)
    rw [one_lt_div hk_pos]
    exact_mod_cast hn
  have hgap_q_nhds : Tendsto (fun n : ℕ ↦ xStar - ceThreshold μ n k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hgap_q_pos⟩
    have hmul := hgap_rat.mul hgap_U
    rw [mul_zero] at hmul
    refine hmul.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_)
    have hgn : xStar - evtQuantile μ n ≠ 0 := (sub_pos.mpr
      (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
        (one_lt_two.trans_le (Nat.cast_le.mpr hn)))).ne'
    exact div_mul_cancel₀ _ hgn
  have hS_surv := (tendsto_mul_probs_ceThreshold_weibull μ hγ hdoa hxStar hk).1
  have hS_pos : ∀ᶠ n : ℕ in atTop, 0 < survivalFun μ (ceThreshold μ n k) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hS_surv.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < k))] with n _ hSn
    exact pos_of_mul_pos_right hSn (Nat.cast_nonneg n)
  have hg_pos : ∀ᶠ n : ℕ in atTop,
      0 < (-γ / (1 - γ)) * (xStar - ceThreshold μ n k) *
        survivalFun μ (xStar - (xStar - ceThreshold μ n k)) := by
    filter_upwards [hgap_q_pos, hS_pos] with n hqn hSn
    rw [sub_sub_cancel]
    have h1γ : 0 < 1 - γ := by linarith
    have hng : 0 < -γ := neg_pos.mpr hγ
    positivity
  have h_eq := (tailIntegral_equiv_weibull μ hγ hdoa hxStar).comp_tendsto hgap_q_nhds
  have h_lim := (Asymptotics.isEquivalent_iff_tendsto_one (hg_pos.mono fun _ h ↦ h.ne')).mp h_eq
  have hgap_q_v :
      Tendsto (fun n : ℕ ↦ (xStar - ceThreshold μ n k) / v n) atTop (𝓝 ((k : ℝ) ^ (-γ))) := by
    have hgn_ne : ∀ᶠ n : ℕ in atTop, xStar - evtQuantile μ n ≠ 0 :=
      (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ (sub_pos.mpr
        (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
          (one_lt_two.trans_le (Nat.cast_le.mpr hn)))).ne'
    have hUv : Tendsto (fun n : ℕ ↦ (xStar - evtQuantile μ n) / v n) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one (hv_pos.mono fun _ h ↦ h.ne')).mp hv_eq
    have hmul := hgap_rat.mul hUv
    rw [mul_one] at hmul
    exact hmul.congr' (hgn_ne.mono fun n hgn ↦ by field_simp [hgn])
  have hprod := (h_lim.mul (hgap_q_v.const_mul (-γ / (1 - γ)))).mul hS_surv
  rw [one_mul] at hprod
  have hlim_eq : (-γ / (1 - γ)) * (k : ℝ) ^ (-γ) * (k : ℝ) =
      (-γ / (1 - γ)) * (k : ℝ) ^ (1 - γ) := by
    have hexp : (k : ℝ) ^ (-γ) * (k : ℝ) = (k : ℝ) ^ (1 - γ) := by
      rw [mul_comm, ← Real.rpow_one_add' hk_pos.le (by linarith : 1 + -γ ≠ 0), sub_eq_add_neg]
    rw [mul_assoc, hexp]
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hv_pos, hgap_q_pos, hS_pos] with n hvn hqn hSn
  rw [setIntegral_Ioi_eq_Ioo_of_rightEndpoint_coe μ hxStar]
  simp only [Pi.div_apply, Function.comp_apply, sub_sub_cancel]
  have h1γ : 1 - γ ≠ 0 := by linarith
  field_simp [hvn.ne', hqn.ne', hSn.ne', hγ.ne, h1γ]

/-! ### 5. Gumbel Regime (`γ = 0`) -/

theorem tendsto_ceThreshold_sub_div_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (ceThreshold μ n k - evtQuantile μ n) / gumbelScale μ n)
      atTop (𝓝 (-Real.log k)) := by
  have hDH := isDeHaan_evtQuantile_gumbel μ hdoa
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlim := (hDH.tendsto_sub_div (inv_pos.mpr hk_pos)).comp tendsto_natCast_atTop_atTop
  rw [one_mul, Real.log_inv] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ceThreshold_eq_evtQuantile_div, show (n : ℝ) / (k : ℝ) = (k : ℝ)⁻¹ * n by ring]

theorem tendsto_mul_probs_ceThreshold_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (ceThreshold μ n k)) atTop (𝓝 (k : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (Set.Ici (ceThreshold μ n k)))
        atTop (𝓝 (k : ℝ)) := by
  refine tendsto_ceThreshold_probs_of_bounds μ hk fun ε hε ↦ ?_
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcont : ContinuousAt (fun z : ℝ ↦ Real.exp (-(-Real.log k + z))) 0 := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds _ hε))
  have hexp0 : Real.exp (-(-Real.log k + 0)) = (k : ℝ) := by
    rw [add_zero, neg_neg, Real.exp_log hk_pos]
  have hlo_lt : (k : ℝ) - ε < Real.exp (-(-Real.log k + δ / 2)) := by
    have h1 := hball (Metric.mem_ball.mpr (show dist (δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, hexp0, abs_lt] at h1
    linarith
  have hhi_lt : Real.exp (-(-Real.log k - δ / 2)) < (k : ℝ) + ε := by
    have h1 := hball (Metric.mem_ball.mpr (show dist (-(δ / 2)) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, hexp0, abs_lt] at h1
    rw [← sub_eq_add_neg] at h1
    linarith
  have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
  have hrat := tendsto_ceThreshold_sub_div_gumbel μ hdoa hk
  refine ⟨fun n ↦ evtQuantile μ n + gumbelScale μ n * (-Real.log k - δ / 2),
    fun n ↦ evtQuantile μ n + gumbelScale μ n * (-Real.log k + δ / 2), ?_, ?_, ?_⟩
  · filter_upwards [ha_pos,
      hrat.eventually (Ioo_mem_nhds (by linarith : -Real.log k - δ / 2 < -Real.log k)
        (by linarith : -Real.log k < -Real.log k + δ / 2))] with n han ⟨hr_lo, hr_hi⟩
    have h1 := (lt_div_iff₀ han).mp hr_lo
    have h2 := (div_lt_iff₀ han).mp hr_hi
    exact ⟨by linarith, by linarith⟩
  · exact (tendsto_gumbel_survival μ hdoa (-Real.log k - δ / 2)).eventually (Iio_mem_nhds hhi_lt)
  · exact (tendsto_gumbel_survival μ hdoa (-Real.log k + δ / 2)).eventually (Ioi_mem_nhds hlo_lt)

theorem tendsto_ceThreshold_tailIntegral_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {V aHat : ℕ → ℝ} (haHat_pos : ∀ᶠ n in atTop, 0 < aHat n)
    (ha_eq : (fun n : ℕ ↦ gumbelScale μ n) ~[atTop] aHat)
    (hV_sub : Tendsto (fun n : ℕ ↦ (V n - evtQuantile μ n) / aHat n) atTop (𝓝 0))
    (htail : ∀ B : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (y : ℝ) ↦
        ((n : ℝ) / aHat n) * ∫ u in Set.Ioi (V n + aHat n * y), survivalFun μ u)
      (fun y ↦ Real.exp (-y)) atTop (Set.Icc (-B) B))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / aHat n) * ∫ u in Set.Ioi (ceThreshold μ n k), survivalFun μ u)
      atTop (𝓝 (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
  have hrat_a : Tendsto (fun n : ℕ ↦ gumbelScale μ n / aHat n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (haHat_pos.mono fun _ h ↦ h.ne')).mp ha_eq
  let y : ℕ → ℝ := fun n ↦ (ceThreshold μ n k - V n) / aHat n
  have hy_lim : Tendsto y atTop (𝓝 (-Real.log k)) := by
    have h1 := ((tendsto_ceThreshold_sub_div_gumbel μ hdoa hk).mul hrat_a).sub hV_sub
    rw [mul_one, sub_zero] at h1
    refine h1.congr' ((ha_pos.and haHat_pos).mono fun n ⟨han, haHn⟩ ↦ ?_)
    dsimp [y]
    field_simp [han.ne', haHn.ne']
    ring
  let B : ℝ := |Real.log k| + 1
  have hy_mem : ∀ᶠ n : ℕ in atTop, y n ∈ Set.Icc (-B) B := by
    filter_upwards [hy_lim.eventually (Metric.ball_mem_nhds (-Real.log k) one_pos)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    have h1 := neg_abs_le (Real.log k)
    have h2 := le_abs_self (Real.log k)
    dsimp [B]
    constructor <;> linarith
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-y n)) atTop (𝓝 (k : ℝ)) := by
    have h1 := (Real.continuous_exp.tendsto (-(-Real.log k))).comp hy_lim.neg
    rw [neg_neg, Real.exp_log hk_pos] at h1
    exact h1.congr fun _ ↦ rfl
  have hunif := Metric.tendstoUniformlyOn_iff.mp (htail B)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (haHat_pos.and (hy_mem.and
    ((hunif (ε / 2) (half_pos hε)).and
      (hexp_lim.eventually (Metric.ball_mem_nhds (k : ℝ) (half_pos hε))))))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨haHn, hyn_mem, hunif_n, hexp_n⟩
  have harg : V n + aHat n * y n = ceThreshold μ n k := by
    dsimp [y]
    field_simp [haHn.ne']
    ring
  have h1 := hunif_n (y n) hyn_mem
  rw [harg, Real.dist_eq, abs_sub_comm] at h1
  rw [Real.dist_eq] at hexp_n ⊢
  rw [show (((n : ℝ) / aHat n) * ∫ u in Set.Ioi (ceThreshold μ n k), survivalFun μ u) - (k : ℝ) =
      ((((n : ℝ) / aHat n) * ∫ u in Set.Ioi (ceThreshold μ n k), survivalFun μ u) -
        Real.exp (-y n)) + (Real.exp (-y n) - (k : ℝ)) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add h1 hexp_n).trans_eq (add_halves ε))

end Papers.arxiv_2602_18756
