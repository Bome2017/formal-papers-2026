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

public import Papers.arxiv_2602_18756.ValueAsymptoticsBasic

/-!
# Dynamic-Programming Value Asymptotics in the Fréchet Domain

General upper and threshold bounds for `dpValue` and `dpThreshold`, together with the DP value
asymptotics in the Fréchet (`γ ∈ (0, 1)`) extreme-value domain of attraction for `arXiv:2602.18756`.

## Main declarations

- `Papers.arxiv_2602_18756.dpValue_le_add_mul_integral_pos_sub`,
  `Papers.arxiv_2602_18756.dpValue_le_mul_rightEndpoint`,
  `Papers.arxiv_2602_18756.dpThreshold_le_rightEndpoint`: static-threshold and right-endpoint
  bounds for `dpValue` and `dpThreshold`.
- `Papers.arxiv_2602_18756.tendsto_dpValue_div_evtQuantile_frechet`: Fréchet DP value
  asymptotics (`prop:dp-value-gamma-ge-0`).
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

/-! ### 1. General Threshold and Endpoint Bounds for `dpValue` and `dpThreshold` -/

theorem dpValue_le_add_mul_integral_pos_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {q : ℝ} (hq : 0 ≤ q) (t j : ℕ) :
    dpValue μ t j ≤ (j : ℝ) * q + (t : ℝ) * ∫ x, max (x - q) 0 ∂μ := by
  have hint_pos : Integrable (fun x : ℝ ↦ max (x - q) 0) μ :=
    (hint.sub (integrable_const q)).sup (integrable_const 0)
  have hI_nn : 0 ≤ ∫ x, max (x - q) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
  induction t generalizing j with
  | zero =>
      simp only [dpValue_zero_left, CharP.cast_eq_zero, zero_mul, add_zero]
      exact mul_nonneg (Nat.cast_nonneg j) hq
  | succ t ih =>
      cases j with
      | zero =>
          simp only [dpValue_zero_right, CharP.cast_eq_zero, zero_mul, zero_add]
          positivity
      | succ j =>
          rw [dpValue_eq_integral_max μ hint t j]
          have hi1 : Integrable (fun x ↦ max (dpValue μ t (j + 1)) (x + dpValue μ t j)) μ :=
            (integrable_const _).sup (hint.add (integrable_const _))
          let C : ℝ := ((j + 1 : ℕ) : ℝ) * q + (t : ℝ) * ∫ y, max (y - q) 0 ∂μ
          have hi2 : Integrable (fun x : ℝ ↦ C + max (x - q) 0) μ :=
            (integrable_const C).add hint_pos
          have hpt : ∀ x : ℝ,
              max (dpValue μ t (j + 1)) (x + dpValue μ t j) ≤ C + max (x - q) 0 := fun x ↦ by
            refine max_le ?_ ?_
            · exact (ih (j + 1)).trans (le_add_of_nonneg_right (le_max_right _ _))
            · have h1 := add_le_add_right (ih j) x
              have h2 : x + ((j : ℝ) * q + (t : ℝ) * ∫ y, max (y - q) 0 ∂μ) ≤
                  C + (x - q) := by
                dsimp [C]; push_cast; linarith
              exact h1.trans (h2.trans (add_le_add_right (le_max_left _ _) C))
          calc
            ∫ x, max (dpValue μ t (j + 1)) (x + dpValue μ t j) ∂μ
              ≤ ∫ x, (C + max (x - q) 0) ∂μ := integral_mono hi1 hi2 hpt
            _ = C + ∫ x, max (x - q) 0 ∂μ := by
                rw [integral_add (integrable_const C) hint_pos, integral_const, smul_eq_mul,
                  probReal_univ, one_mul]
            _ = ((j + 1 : ℕ) : ℝ) * q + ((t + 1 : ℕ) : ℝ) * ∫ x, max (x - q) 0 ∂μ := by
                dsimp [C]; push_cast; ring

theorem dpValue_le_mul_rightEndpoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {xStar : ℝ} (hxStar : rightEndpoint μ = (xStar : EReal))
    (hx_nn : 0 ≤ xStar) (t j : ℕ) :
    dpValue μ t j ≤ (j : ℝ) * xStar := by
  have h1 := dpValue_le_add_mul_integral_pos_sub μ hint hx_nn t j
  have h0 : ∫ x, max (x - xStar) 0 ∂μ = 0 := by
    rw [expectation_pos_sub_eq_integral_survivalFun_Ioo μ hint hxStar xStar, Set.Ioo_self,
      Measure.restrict_empty, integral_zero_measure]
  rwa [h0, mul_zero, add_zero] at h1

theorem dpValue_succ_le_add_rightEndpoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {xStar : ℝ} (hxStar : rightEndpoint μ = (xStar : EReal))
    (hx_nn : 0 ≤ xStar) (t j : ℕ) :
    dpValue μ t (j + 1) ≤ dpValue μ t j + xStar := by
  have hae : ∀ᵐ x ∂μ, x ≤ xStar := by
    have hcdf1 : cdf μ xStar = 1 := (rightEndpoint_le_coe_iff μ).mp hxStar.le
    rw [ae_iff]
    have hIic : μ (Set.Iic xStar) = 1 := by
      have hreal : μ.real (Set.Iic xStar) = 1 := by rwa [← cdf_eq_real]
      rw [measureReal_def] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hreal, ENNReal.ofReal_one]
    have hc := measure_compl (measurableSet_Iic (a := xStar)) (measure_ne_top μ _)
    rw [hIic, measure_univ, tsub_self] at hc
    convert hc using 2; ext x; simp
  induction t generalizing j with
  | zero => simpa using hx_nn
  | succ t ih =>
      rw [dpValue_eq_integral_max μ hint t j]
      have hi : Integrable (fun x ↦ max (dpValue μ t (j + 1)) (x + dpValue μ t j)) μ :=
        (integrable_const _).sup (hint.add (integrable_const _))
      have hbd : (fun x : ℝ ↦ max (dpValue μ t (j + 1)) (x + dpValue μ t j)) ≤ᵐ[μ]
          fun _ ↦ dpValue μ t j + xStar := by
        filter_upwards [hae] with x hx
        exact max_le (ih j) (by linarith)
      calc
        ∫ x, max (dpValue μ t (j + 1)) (x + dpValue μ t j) ∂μ
          ≤ ∫ _ : ℝ, (dpValue μ t j + xStar) ∂μ :=
            integral_mono_ae hi (integrable_const _) hbd
        _ = dpValue μ t j + xStar := by
            rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
        _ ≤ dpValue μ (t + 1) j + xStar :=
            add_le_add_left (dpValue_mono_left μ t j) xStar

theorem dpThreshold_le_rightEndpoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {xStar : ℝ} (hxStar : rightEndpoint μ = (xStar : EReal))
    (hx_nn : 0 ≤ xStar) (t j : ℕ) :
    dpThreshold μ t j ≤ xStar := by
  cases j with
  | zero => simpa using hx_nn
  | succ j =>
      rw [dpThreshold_def, Nat.add_sub_cancel]
      linarith [dpValue_succ_le_add_rightEndpoint μ hint hxStar hx_nn (t - 1) j]

/-! ### 2. Fréchet Regime (`γ ∈ (0, 1)`) -/

private theorem tendsto_mul_survivalFun_smooth_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ evtQuantile μ n) ~[atTop] v) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (v n * y)) atTop (𝓝 (y ^ (-1 / γ))) := by
  have hq_top : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet μ hγ0 hdoa).comp tendsto_natCast_atTop_atTop
  have hq_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
    hq_top.eventually (eventually_gt_atTop (0 : ℝ))
  have hq_ne : ∀ᶠ n : ℕ in atTop, evtQuantile μ n ≠ 0 := hq_pos.mono fun _ h ↦ h.ne'
  have hrat : Tendsto (fun n : ℕ ↦ v n / evtQuantile μ n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hq_ne).mp hv_eq.symm
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcont : ContinuousAt (fun z : ℝ ↦ z ^ (-1 / γ)) y :=
    continuousAt_id.rpow_const (Or.inl hy.ne')
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds (y ^ (-1 / γ)) (half_pos hε)))
  let δ : ℝ := min (η / (2 * y)) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hy_lo_pos : 0 < (1 - δ) * y := by
    have : δ ≤ 1 / 2 := min_le_right _ _
    nlinarith
  have hy_hi_pos : 0 < (1 + δ) * y := by positivity
  have hlo_lt : y ^ (-1 / γ) - ε / 2 < ((1 + δ) * y) ^ (-1 / γ) := by
    have h1 := hball (Metric.mem_ball.mpr (show dist ((1 + δ) * y) y < η by
      rw [Real.dist_eq, show (1 + δ) * y - y = δ * y by ring,
        abs_of_pos (mul_pos hδ hy)]
      have : δ ≤ η / (2 * y) := min_le_left _ _
      calc δ * y ≤ (η / (2 * y)) * y := mul_le_mul_of_nonneg_right this hy.le
        _ = η / 2 := by field_simp [hy.ne']
        _ < η := half_lt_self hη))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at h1; linarith
  have hhi_lt : ((1 - δ) * y) ^ (-1 / γ) < y ^ (-1 / γ) + ε / 2 := by
    have h1 := hball (Metric.mem_ball.mpr (show dist ((1 - δ) * y) y < η by
      rw [Real.dist_eq, show (1 - δ) * y - y = -(δ * y) by ring, abs_neg,
        abs_of_pos (mul_pos hδ hy)]
      have : δ ≤ η / (2 * y) := min_le_left _ _
      calc δ * y ≤ (η / (2 * y)) * y := mul_le_mul_of_nonneg_right this hy.le
        _ = η / 2 := by field_simp [hy.ne']
        _ < η := half_lt_self hη))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at h1; linarith
  have hlim_lo := (tendsto_mul_survivalFun_evtQuantile_frechet μ hγ0 hdoa hy_hi_pos).eventually
    (Ioi_mem_nhds hlo_lt)
  have hlim_hi := (tendsto_mul_survivalFun_evtQuantile_frechet μ hγ0 hdoa hy_lo_pos).eventually
    (Iio_mem_nhds hhi_lt)
  rw [← eventually_atTop]
  filter_upwards [hv_pos, hq_pos,
    hrat.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)),
    hlim_lo, hlim_hi] with n _ hqn ⟨hr_lo, hr_hi⟩ hS_lo hS_hi
  have harg1 : v n * y ≤ evtQuantile μ n * ((1 + δ) * y) := by
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hqn).mp hr_hi.le) hy.le
    linarith
  have harg2 : evtQuantile μ n * ((1 - δ) * y) ≤ v n * y := by
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ hqn).mp hr_lo.le) hy.le
    linarith
  have h1 := mul_le_mul_of_nonneg_left (antitone_survivalFun μ harg1) (Nat.cast_nonneg n)
  have h2 := mul_le_mul_of_nonneg_left (antitone_survivalFun μ harg2) (Nat.cast_nonneg n)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private theorem tendsto_smooth_frechet_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {v : ℕ → ℝ} (hv_eq : (fun n : ℕ ↦ evtQuantile μ n) ~[atTop] v) :
    Tendsto v atTop atTop := by
  have hq_top : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet μ hγ0 hdoa).comp tendsto_natCast_atTop_atTop
  have hq_ne : ∀ᶠ n : ℕ in atTop, evtQuantile μ n ≠ 0 :=
    (hq_top.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ h ↦ h.ne'
  have hrat : Tendsto (fun n : ℕ ↦ v n / evtQuantile μ n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hq_ne).mp hv_eq.symm
  rw [tendsto_atTop]
  intro B
  filter_upwards [hrat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hq_top.eventually (eventually_ge_atTop (2 * max B 1))] with n hr hq
  have hq0 : 0 < evtQuantile μ n := lt_of_lt_of_le (by positivity) hq
  have := mul_le_mul_of_nonneg_right hr.le hq0.le
  rw [div_mul_cancel₀ _ hq0.ne'] at this
  linarith [le_max_left B 1]

private theorem tendsto_tailIntegral_smooth_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ evtQuantile μ n) ~[atTop] v) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / v n) * ∫ u in Set.Ioi (v n * y), survivalFun μ u)
      atTop (𝓝 ((γ / (1 - γ)) * y ^ (1 - 1 / γ))) := by
  have hv_top := tendsto_smooth_frechet_atTop μ hγ0 hdoa hv_eq
  have hvy_top : Tendsto (fun n : ℕ ↦ v n * y) atTop atTop := hv_top.atTop_mul_const hy
  have htop := rightEndpoint_eq_top_of_frechet μ hγ0 hdoa
  have hS_pos : ∀ᶠ n in atTop, 0 < (γ / (1 - γ)) * (v n * y) * survivalFun μ (v n * y) := by
    filter_upwards [hv_pos] with n hvn
    have hS : 0 < survivalFun μ (v n * y) :=
      survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop _)
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  have h_eq := (tailIntegral_equiv_frechet μ hγ0 hγ1 hdoa).comp_tendsto hvy_top
  have h_lim := (Asymptotics.isEquivalent_iff_tendsto_one (hS_pos.mono fun _ h ↦ h.ne')).mp h_eq
  have hsurv := tendsto_mul_survivalFun_smooth_frechet μ hγ0 hdoa hv_pos hv_eq hy
  have hprod := h_lim.mul (hsurv.const_mul ((γ / (1 - γ)) * y))
  rw [one_mul] at hprod
  have hexp_ne : 1 + -1 / γ ≠ 0 := by
    have := one_lt_one_div hγ0 hγ1
    rw [neg_div]
    linarith
  have hlim_eq : (γ / (1 - γ)) * y * y ^ (-1 / γ) = (γ / (1 - γ)) * y ^ (1 - 1 / γ) := by
    rw [mul_assoc, ← Real.rpow_one_add' hy.le hexp_ne]
    congr 2; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hv_pos, hS_pos] with n hvn _
  simp only [Pi.div_apply, Function.comp_apply]
  have hS0 : survivalFun μ (v n * y) ≠ 0 :=
    (survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop _)).ne'
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  field_simp [hvn.ne', hy.ne', hS0, hγ0.ne', h1γ]

private theorem frechet_dpValue_div_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ evtQuantile μ n) ~[atTop] v) (k : ℕ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |dpValue μ n k / v n| ≤ M := by
  have hint := integrable_id_of_frechet_lt_one μ h0 hγ0 hγ1 hdoa
  have hI_lim := tendsto_tailIntegral_smooth_frechet μ hγ0 hγ1 hdoa hv_pos hv_eq one_pos
  rw [Real.one_rpow, mul_one] at hI_lim
  refine ⟨(k : ℝ) + γ / (1 - γ) + 1, ?_⟩
  filter_upwards [hv_pos, hI_lim.eventually (Iio_mem_nhds (lt_add_one (γ / (1 - γ))))]
    with n hvn hIn
  rw [mul_one] at hIn
  have hnn : 0 ≤ dpValue μ n k / v n := div_nonneg (dpValue_nonneg μ n k) hvn.le
  rw [abs_of_nonneg hnn]
  have hbd := dpValue_le_add_mul_integral_pos_sub μ hint hvn.le n k
  rw [expectation_pos_sub_eq_integral_survivalFun μ hint (v n)] at hbd
  have hdiv := div_le_div_of_nonneg_right hbd hvn.le
  rw [add_div, mul_div_cancel_right₀ _ hvn.ne'] at hdiv
  calc
    dpValue μ n k / v n ≤ (k : ℝ) + ((n : ℝ) / v n) * ∫ u in Set.Ioi (v n), survivalFun μ u := by
      have : ((n : ℝ) * ∫ u in Set.Ioi (v n), survivalFun μ u) / v n =
          ((n : ℝ) / v n) * ∫ u in Set.Ioi (v n), survivalFun μ u := by ring
      linarith
    _ ≤ (k : ℝ) + γ / (1 - γ) + 1 := by linarith

private theorem tendsto_dpValue_div_smooth_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ evtQuantile μ n) ~[atTop] v)
    (hv_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 γ)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ dpValue μ n k / v n) atTop (𝓝 (dpScaleSeq γ k))
  | 0 => by simp
  | k + 1 => by
      have hint := integrable_id_of_frechet_lt_one μ h0 hγ0 hγ1 hdoa
      have ih := tendsto_dpValue_div_smooth_frechet μ h0 hγ0 hγ1 hdoa hv_pos hv_eq hv_diff k
      let gk : ℕ → ℝ := fun n ↦ dpValue μ n k / v n
      let g : ℕ → ℝ := fun n ↦ dpValue μ n (k + 1) / v n
      let gStar_prev : ℝ := dpScaleSeq γ k
      let gStar : ℝ := dpScaleSeq γ (k + 1)
      have hgStar_eq : (1 - γ)⁻¹ * (gStar - gStar_prev) ^ (1 - 1 / γ) = gStar := by
        cases k with
        | zero =>
            dsimp [gStar, gStar_prev]
            rw [dpScaleSeq_def, dpScaleSeq_def, dpSeq_one, dpSeq_zero, zero_div, sub_zero]
            have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
            rw [one_div, ← Real.rpow_neg h1γ.le, ← Real.rpow_mul h1γ.le,
              show (-γ) * (1 - 1 / γ) = 1 - γ by field_simp [hγ0.ne']; ring,
              ← Real.rpow_neg_one, ← Real.rpow_add h1γ]
            congr 1; ring
        | succ k' =>
            have h1 := dpScaleSeq_succ_eq hγ1 hγ0.ne' (by omega : 1 ≤ k' + 1)
            rw [show -(1 - γ) / γ = 1 - 1 / γ by field_simp [hγ0.ne']; ring] at h1
            exact h1.symm
      have hΔ_pos : 0 < gStar - gStar_prev := by
        dsimp [gStar, gStar_prev]
        rw [dpScaleSeq_def, dpScaleSeq_def, ← sub_div]
        exact div_pos (sub_pos.mpr (dpSeq_strictMono hγ1 hγ0.ne' (Nat.lt_succ_self k)))
          (Real.rpow_pos_of_pos (sub_pos.mpr hγ1) γ)
      have hgStar_pos : 0 < gStar := by
        dsimp [gStar]
        rw [dpScaleSeq_def]
        exact div_pos (dpSeq_pos hγ1 hγ0.ne' (Nat.succ_pos k))
          (Real.rpow_pos_of_pos (sub_pos.mpr hγ1) γ)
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
      have hα_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v n / v (n + 1))) atTop (𝓝 γ) := by
        have h1 := hv_succ.mul hv_rat
        rw [mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
        field_simp [hvn.ne', hvn1.ne']
      have hv_top := tendsto_smooth_frechet_atTop μ hγ0 hdoa hv_eq
      have hbdd := frechet_dpValue_div_bdd μ h0 hγ0 hγ1 hdoa hv_pos hv_eq (k + 1)
      let drift : ℕ → ℝ := fun n ↦ (n : ℝ) * (g (n + 1) - g n)
      have hrec : ∀ᶠ n in atTop, g (n + 1) - g n = (1 / (n : ℝ)) * drift n :=
        (eventually_gt_atTop 0).mono fun n hn ↦ by
          have hnR : (n : ℝ) ≠ 0 := by positivity
          dsimp [drift]; field_simp [hnR]
      have hstep : Tendsto (fun n : ℕ ↦ g (n + 1) - g n) atTop (𝓝 0) := by
        obtain ⟨M, hM⟩ := hbdd
        have h_eq : (fun n : ℕ ↦ g (n + 1) - g n) =ᶠ[atTop]
            fun n ↦ (v n / v (n + 1) - 1) * g n +
              (1 / v (n + 1)) *
                ∫ u in Set.Ioi (dpThreshold μ (n + 1) (k + 1)), survivalFun μ u := by
          filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
          dsimp [g]
          rw [dpValue_rec_tailIntegral μ hint n k]
          field_simp [hvn.ne', hvn1.ne']; ring
        have h1 : Tendsto (fun n : ℕ ↦ (v n / v (n + 1) - 1) * g n) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (g := fun n : ℕ ↦ |v n / v (n + 1) - 1| * M)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hM.mono fun n hn ↦ ?_) ?_)
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
          · simpa using ((hv_rat.sub_const 1).abs.mul_const M)
        have h2 : Tendsto (fun n : ℕ ↦
            (1 / v (n + 1)) * ∫ u in Set.Ioi (dpThreshold μ (n + 1) (k + 1)), survivalFun μ u)
            atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (g := fun n : ℕ ↦ (v (n + 1))⁻¹ * ∫ x, x ∂μ)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((tendsto_add_atTop_nat 1).eventually hv_pos).mono fun n hvn1 ↦ ?_)
            (by simpa only [Function.comp_apply, zero_mul] using
              ((tendsto_inv_atTop_zero.comp (hv_top.comp (tendsto_add_atTop_nat 1))).mul_const
                (∫ x, x ∂μ))))
          · have hI_nn : 0 ≤ ∫ u in Set.Ioi (dpThreshold μ (n + 1) (k + 1)), survivalFun μ u :=
              setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ survivalFun_nonneg μ _
            have hI_le : ∫ u in Set.Ioi (dpThreshold μ (n + 1) (k + 1)), survivalFun μ u ≤
                ∫ x, x ∂μ := by
              rw [← integral_survivalFun_Ioi_zero_eq_integral h0 hint]
              exact setIntegral_mono_set (integrableOn_survivalFun_Ioi_zero hint)
                (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
                (Eventually.of_forall
                  (Set.Ioi_subset_Ioi (dpThreshold_nonneg μ hint (n + 1) (k + 1))))
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hvn1.le) hI_nn),
              one_div]
            exact mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr hvn1.le)
        have hsum := h1.add h2
        rw [add_zero] at hsum
        exact hsum.congr' (h_eq.mono fun _ h ↦ h.symm)
      have hdrift_eq : ∀ᶠ n in atTop,
          drift n = -((n : ℝ) * (1 - v n / v (n + 1))) * g n +
            (v n / v (n + 1)) *
              (((n : ℝ) / v n) * ∫ u in Set.Ioi (v n * (g n - gk n)), survivalFun μ u) := by
        filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
        dsimp [drift, g, gk]
        rw [dpValue_rec_tailIntegral μ hint n k, dpThreshold_succ_succ]
        have harg : dpValue μ n (k + 1) - dpValue μ n k =
            v n * (dpValue μ n (k + 1) / v n - dpValue μ n k / v n) := by
          field_simp [hvn.ne']
        rw [harg]
        field_simp [hvn.ne', hvn1.ne']
        ring
      have hexp_neg : 1 - 1 / γ < 0 := by
        have := one_lt_one_div hγ0 hγ1
        linarith
      have hpos : ∀ a < gStar, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, g n ≤ a → δ ≤ drift n := by
        intro a ha
        let y₀ : ℝ := max ((a + gStar) / 2 - gStar_prev) ((gStar - gStar_prev) / 2)
        have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (half_pos hΔ_pos) (le_max_right _ _)
        have hy₀_lt : y₀ < gStar - gStar_prev := max_lt (by linarith) (half_lt_self hΔ_pos)
        have hy₀_gt_a : a - gStar_prev < y₀ :=
          (by linarith : a - gStar_prev < (a + gStar) / 2 - gStar_prev).trans_le (le_max_left _ _)
        let I₀ : ℝ := (γ / (1 - γ)) * y₀ ^ (1 - 1 / γ)
        have hI_y₀ : γ * gStar < I₀ := by
          have hrp : (gStar - gStar_prev) ^ (1 - 1 / γ) < y₀ ^ (1 - 1 / γ) :=
            Real.rpow_lt_rpow_of_neg hy₀_pos hy₀_lt hexp_neg
          have h1γ : 0 < (1 - γ)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ1)
          have h2 : gStar < (1 - γ)⁻¹ * y₀ ^ (1 - 1 / γ) := by
            rw [← hgStar_eq]
            exact mul_lt_mul_of_pos_left hrp h1γ
          have := mul_lt_mul_of_pos_left h2 hγ0
          linarith [show γ * ((1 - γ)⁻¹ * y₀ ^ (1 - 1 / γ)) = I₀ by dsimp [I₀]; ring]
        let δ : ℝ := I₀ - γ * gStar
        have hδ_pos : 0 < δ := sub_pos.mpr hI_y₀
        let B_a : ℝ := max a 1
        have hBa_pos : 0 < B_a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        let ε_a : ℝ := (y₀ - (a - gStar_prev)) / 2
        have hε_a : 0 < ε_a := half_pos (sub_pos.mpr hy₀_gt_a)
        have hI_lim := tendsto_tailIntegral_smooth_frechet μ hγ0 hγ1 hdoa hv_pos hv_eq hy₀_pos
        have hprod_lim : Tendsto (fun n : ℕ ↦
            (v n / v (n + 1)) * (((n : ℝ) / v n) * ∫ u in Set.Ioi (v n * y₀), survivalFun μ u))
            atTop (𝓝 I₀) := by
          simpa only [one_mul] using hv_rat.mul hI_lim
        have hδα : 0 < δ / (4 * B_a) := by positivity
        have h_ev : ∀ᶠ n : ℕ in atTop, g n ≤ a → δ / 2 ≤ drift n := by
          filter_upwards [hdrift_eq, hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos,
            ih.eventually (Ioi_mem_nhds (by linarith : gStar_prev - ε_a < gStar_prev)),
            hα_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right γ hδα)),
            hprod_lim.eventually (Ioi_mem_nhds (by linarith : I₀ - δ / 4 < I₀))]
            with n hdr_n hvn hvn1 hgk_lo hα_hi hprod_lo hga
          have harg_le : v n * (g n - gk n) ≤ v n * y₀ := by
            have : g n - gk n ≤ y₀ := by dsimp [ε_a] at hgk_lo; linarith
            exact mul_le_mul_of_nonneg_left this hvn.le
          have hI_mono : ∫ u in Set.Ioi (v n * y₀), survivalFun μ u ≤
              ∫ u in Set.Ioi (v n * (g n - gk n)), survivalFun μ u :=
            setIntegral_mono_set (integrableOn_survivalFun_Ioi hint _)
              (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
              (Eventually.of_forall (Set.Ioi_subset_Ioi harg_le))
          have hterm1 : -γ * gStar - δ / 4 ≤ -((n : ℝ) * (1 - v n / v (n + 1))) * g n := by
            have hg_nn : 0 ≤ g n := div_nonneg (dpValue_nonneg μ n (k + 1)) hvn.le
            have hg_le_Ba : g n ≤ B_a := hga.trans (le_max_left a 1)
            have hmul1 : (n : ℝ) * (1 - v n / v (n + 1)) * g n ≤
                (γ + δ / (4 * B_a)) * g n :=
              mul_le_mul_of_nonneg_right hα_hi.le hg_nn
            have hmul2 : (δ / (4 * B_a)) * g n ≤ δ / 4 := by
              calc (δ / (4 * B_a)) * g n
                  ≤ (δ / (4 * B_a)) * B_a := mul_le_mul_of_nonneg_left hg_le_Ba (by positivity)
                _ = δ / 4 := by field_simp [hBa_pos.ne']
            have hg_lt : γ * g n ≤ γ * gStar := mul_le_mul_of_nonneg_left (hga.trans ha.le) hγ0.le
            linarith
          have hterm2 : I₀ - δ / 4 ≤ (v n / v (n + 1)) *
              (((n : ℝ) / v n) * ∫ u in Set.Ioi (v n * (g n - gk n)), survivalFun μ u) := by
            have hle_I := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hI_mono (div_nonneg (Nat.cast_nonneg n) hvn.le))
              (div_pos hvn hvn1).le
            exact hprod_lo.le.trans hle_I
          rw [hdr_n]; dsimp [δ] at *; linarith
        obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
        exact ⟨δ / 2, by positivity, N, hN⟩
      have hneg : ∀ b > gStar, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, b ≤ g n → drift n ≤ -δ := by
        intro b hb
        have hb_pos : 0 < b := hgStar_pos.trans hb
        let y₁ : ℝ := (b + gStar) / 2 - gStar_prev
        have hy₁_gt : gStar - gStar_prev < y₁ := by dsimp [y₁]; linarith
        have hy₁_pos : 0 < y₁ := hΔ_pos.trans hy₁_gt
        let I₁ : ℝ := (γ / (1 - γ)) * y₁ ^ (1 - 1 / γ)
        have hI_y₁ : I₁ < γ * b := by
          have hrp : y₁ ^ (1 - 1 / γ) < (gStar - gStar_prev) ^ (1 - 1 / γ) :=
            Real.rpow_lt_rpow_of_neg hΔ_pos hy₁_gt hexp_neg
          have h1γ : 0 < (1 - γ)⁻¹ := inv_pos.mpr (sub_pos.mpr hγ1)
          have h2 : (1 - γ)⁻¹ * y₁ ^ (1 - 1 / γ) < gStar := by
            rw [← hgStar_eq]
            exact mul_lt_mul_of_pos_left hrp h1γ
          have := mul_lt_mul_of_pos_left (h2.trans hb) hγ0
          linarith [show γ * ((1 - γ)⁻¹ * y₁ ^ (1 - 1 / γ)) = I₁ by dsimp [I₁]; ring]
        let δ : ℝ := γ * b - I₁
        have hδ_pos : 0 < δ := sub_pos.mpr hI_y₁
        let η : ℝ := min (γ / 2) (δ / (4 * b))
        have hη_pos : 0 < η := lt_min (half_pos hγ0) (by positivity)
        have hγη_pos : 0 < γ - η := by linarith [min_le_left (γ / 2) (δ / (4 * b))]
        let ε_b : ℝ := (b - gStar) / 4
        have hε_b : 0 < ε_b := by positivity
        have hI_lim := tendsto_tailIntegral_smooth_frechet μ hγ0 hγ1 hdoa hv_pos hv_eq hy₁_pos
        have hprod_lim : Tendsto (fun n : ℕ ↦
            (v n / v (n + 1)) * (((n : ℝ) / v n) * ∫ u in Set.Ioi (v n * y₁), survivalFun μ u))
            atTop (𝓝 I₁) := by
          simpa only [one_mul] using hv_rat.mul hI_lim
        have h_ev : ∀ᶠ n : ℕ in atTop, b ≤ g n → drift n ≤ -(δ / 2) := by
          filter_upwards [hdrift_eq, hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos,
            ih.eventually (Iio_mem_nhds (by linarith : gStar_prev < gStar_prev + ε_b)),
            hα_lim.eventually (Ioi_mem_nhds (by linarith : γ - η < γ)),
            hprod_lim.eventually (Iio_mem_nhds (by linarith : I₁ < I₁ + δ / 4))]
            with n hdr_n hvn hvn1 hgk_hi hα_lo hprod_hi hgb
          have harg_ge : v n * y₁ ≤ v n * (g n - gk n) := by
            have : y₁ ≤ g n - gk n := by dsimp [y₁, ε_b] at hgk_hi ⊢; linarith
            exact mul_le_mul_of_nonneg_left this hvn.le
          have hI_mono : ∫ u in Set.Ioi (v n * (g n - gk n)), survivalFun μ u ≤
              ∫ u in Set.Ioi (v n * y₁), survivalFun μ u :=
            setIntegral_mono_set (integrableOn_survivalFun_Ioi hint _)
              (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
              (Eventually.of_forall (Set.Ioi_subset_Ioi harg_ge))
          have hterm1 : -((n : ℝ) * (1 - v n / v (n + 1))) * g n ≤ -γ * b + δ / 4 := by
            have hg_nn : 0 ≤ g n := div_nonneg (dpValue_nonneg μ n (k + 1)) hvn.le
            have hmul1 : (γ - η) * b ≤ (γ - η) * g n := mul_le_mul_of_nonneg_left hgb hγη_pos.le
            have hmul2 : (γ - η) * g n ≤ (n : ℝ) * (1 - v n / v (n + 1)) * g n :=
              mul_le_mul_of_nonneg_right hα_lo.le hg_nn
            have hηb : η * b ≤ δ / 4 := by
              have h1 : η ≤ δ / (4 * b) := min_le_right _ _
              calc η * b ≤ (δ / (4 * b)) * b := mul_le_mul_of_nonneg_right h1 hb_pos.le
                _ = δ / 4 := by field_simp [hb_pos.ne']
            linarith
          have hterm2 : (v n / v (n + 1)) *
              (((n : ℝ) / v n) * ∫ u in Set.Ioi (v n * (g n - gk n)), survivalFun μ u) ≤
              I₁ + δ / 4 := by
            have hle_I := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hI_mono (div_nonneg (Nat.cast_nonneg n) hvn.le))
              (div_pos hvn hvn1).le
            exact hle_I.trans hprod_hi.le
          rw [hdr_n]; dsimp [δ] at *; linarith
        obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
        exact ⟨δ / 2, by positivity, N, hN⟩
      exact tendsto_of_trapped_sa_drift hbdd hrec hstep hpos hneg

theorem tendsto_dpValue_div_evtQuantile_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ dpValue μ n k / evtQuantile μ n) atTop (𝓝 (dpScaleSeq γ k)) := by
  cases k with
  | zero => exact absurd hk (by omega)
  | succ k =>
      obtain ⟨v, hv_pos, hv_eq, hv_diff⟩ := exists_smooth_equiv_evtQuantile_frechet μ hγ0 hdoa
      have h1 := tendsto_dpValue_div_smooth_frechet μ h0 hγ0 hγ1 hdoa hv_pos hv_eq hv_diff (k + 1)
      have hq_top : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop atTop :=
        (tendsto_evtQuantile_atTop_of_frechet μ hγ0 hdoa).comp tendsto_natCast_atTop_atTop
      have hq_ne : ∀ᶠ n : ℕ in atTop, evtQuantile μ n ≠ 0 :=
        (hq_top.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ h ↦ h.ne'
      have hrat : Tendsto (fun n : ℕ ↦ v n / evtQuantile μ n) atTop (𝓝 1) :=
        (Asymptotics.isEquivalent_iff_tendsto_one hq_ne).mp hv_eq.symm
      have hmul := h1.mul hrat
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hv_pos, hq_ne] with n hvn hqn
      field_simp [hvn.ne', hqn]

end Papers.arxiv_2602_18756
