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

public import Papers.arxiv_2602_18756.ValueAsymptoticsDPBasic

/-!
# Weibull Smooth Tail-Integral Estimates and DP Deficiency Bounds

Strict right-endpoint gap bounds for `dpValue μ n 1`, smooth survival and uniform tail-integral
limits, and uniform upper bounds on normalized DP deficiencies in the reversed Weibull domain
(`γ < 0`) for `arXiv:2602.18756`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

theorem dpValue_one_lt_rightEndpoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    ∀ n : ℕ, dpValue μ n 1 < xStar := by
  have hint := integrable_id_of_weibull μ h0 hγ hdoa
  obtain ⟨x₀, hx₀_pos, hx₀⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hγ hdoa
  have hx_pos : 0 < xStar := (EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)) ▸ hx₀_pos
  let q₀ : ℝ := evtQuantile μ 2
  have hq₀_lt : q₀ < xStar := evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar one_lt_two
  have hq₀_meas : (1 / 2 : ℝ) ≤ μ.real (Set.Iic q₀) := by
    have hcdf : (1 - (2 : ℝ)⁻¹) ≤ cdf μ q₀ := by
      dsimp [q₀]
      rw [evtQuantile_eq_quantile_one_sub_inv]
      exact Measure.le_cdf_quantile μ (by norm_num : 1 - (2 : ℝ)⁻¹ < 1)
    rw [cdf_eq_real] at hcdf
    linarith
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
  intro n
  induction n with
  | zero => simpa using hx_pos
  | succ n ih =>
      rw [dpValue_eq_integral_max μ hint n 0]
      simp only [dpValue_zero_right, add_zero]
      let m : ℝ := max (dpValue μ n 1) q₀
      have hm_lt : m < xStar := max_lt ih hq₀_lt
      have hi : Integrable (fun x : ℝ ↦ max (dpValue μ n 1) x) μ :=
        (integrable_const _).sup hint
      let g : ℝ → ℝ := fun x ↦ xStar - (Set.Iic q₀).indicator (fun _ ↦ xStar - m) x
      have hg_int : Integrable g μ :=
        (integrable_const xStar).sub ((integrable_const (xStar - m)).indicator measurableSet_Iic)
      have hbd : (fun x : ℝ ↦ max (dpValue μ n 1) x) ≤ᵐ[μ] g := by
        filter_upwards [hae] with x hx
        dsimp [g]
        by_cases hxq : x ∈ Set.Iic q₀
        · rw [Set.indicator_of_mem hxq]
          have h1 : dpValue μ n 1 ≤ m := le_max_left _ _
          have h2 : x ≤ m := hxq.trans (le_max_right _ _)
          linarith [max_le h1 h2]
        · rw [Set.indicator_of_notMem hxq, sub_zero]
          exact max_le ih.le hx
      have hint_g : ∫ x, g x ∂μ = xStar - (xStar - m) * μ.real (Set.Iic q₀) := by
        dsimp [g]
        rw [integral_sub (integrable_const xStar)
            ((integrable_const (xStar - m)).indicator measurableSet_Iic),
          integral_const, smul_eq_mul, probReal_univ, one_mul,
          integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
      have hmono := integral_mono_ae hi hg_int hbd
      rw [hint_g] at hmono
      have hpos_mul : 0 < (xStar - m) * μ.real (Set.Iic q₀) :=
        mul_pos (sub_pos.mpr hm_lt) (lt_of_lt_of_le (by norm_num) hq₀_meas)
      linarith

theorem tendsto_mul_survivalFun_smooth_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ xStar - evtQuantile μ n) ~[atTop] v) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (xStar - v n * y))
      atTop (𝓝 (y ^ (-1 / γ))) := by
  have hgap_pos : ∀ᶠ n : ℕ in atTop, 0 < xStar - evtQuantile μ n :=
    (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦
      sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
        (one_lt_two.trans_le (Nat.cast_le.mpr hn)))
  have hrat : Tendsto (fun n : ℕ ↦ v n / (xStar - evtQuantile μ n)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (hgap_pos.mono fun _ h ↦ h.ne')).mp hv_eq.symm
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcont : ContinuousAt (fun z : ℝ ↦ z ^ (-1 / γ)) y :=
    continuousAt_id.rpow_const (Or.inl hy.ne')
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds (y ^ (-1 / γ)) (half_pos hε)))
  let δ : ℝ := min (η / (2 * y)) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hy_lo_pos : 0 < (1 - δ) * y := by have : δ ≤ 1 / 2 := min_le_right _ _; nlinarith
  have hy_hi_pos : 0 < (1 + δ) * y := by positivity
  have hlo_lt : y ^ (-1 / γ) - ε / 2 < ((1 - δ) * y) ^ (-1 / γ) := by
    have h1 := hball (Metric.mem_ball.mpr (show dist ((1 - δ) * y) y < η by
      rw [Real.dist_eq, show (1 - δ) * y - y = -(δ * y) by ring, abs_neg,
        abs_of_pos (mul_pos hδ hy)]
      have : δ ≤ η / (2 * y) := min_le_left _ _
      calc δ * y ≤ (η / (2 * y)) * y := mul_le_mul_of_nonneg_right this hy.le
        _ = η / 2 := by field_simp [hy.ne']
        _ < η := half_lt_self hη))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at h1; linarith
  have hhi_lt : ((1 + δ) * y) ^ (-1 / γ) < y ^ (-1 / γ) + ε / 2 := by
    have h1 := hball (Metric.mem_ball.mpr (show dist ((1 + δ) * y) y < η by
      rw [Real.dist_eq, show (1 + δ) * y - y = δ * y by ring, abs_of_pos (mul_pos hδ hy)]
      have : δ ≤ η / (2 * y) := min_le_left _ _
      calc δ * y ≤ (η / (2 * y)) * y := mul_le_mul_of_nonneg_right this hy.le
        _ = η / 2 := by field_simp [hy.ne']
        _ < η := half_lt_self hη))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at h1; linarith
  have hlim_lo := (tendsto_mul_survivalFun_weibull μ hγ hdoa hxStar hy_lo_pos).eventually
    (Ioi_mem_nhds hlo_lt)
  have hlim_hi := (tendsto_mul_survivalFun_weibull μ hγ hdoa hxStar hy_hi_pos).eventually
    (Iio_mem_nhds hhi_lt)
  rw [← eventually_atTop]
  filter_upwards [hv_pos, hgap_pos,
    hrat.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)),
    hlim_lo, hlim_hi] with n _ hgn ⟨hr_lo, hr_hi⟩ hS_lo hS_hi
  have harg1 : xStar - v n * y ≤ xStar - (xStar - evtQuantile μ n) * ((1 - δ) * y) := by
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ hgn).mp hr_lo.le) hy.le
    linarith
  have harg2 : xStar - (xStar - evtQuantile μ n) * ((1 + δ) * y) ≤ xStar - v n * y := by
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hgn).mp hr_hi.le) hy.le
    linarith
  have h1 := mul_le_mul_of_nonneg_left (antitone_survivalFun μ harg1) (Nat.cast_nonneg n)
  have h2 := mul_le_mul_of_nonneg_left (antitone_survivalFun μ harg2) (Nat.cast_nonneg n)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem tendsto_tailIntegral_smooth_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ xStar - evtQuantile μ n) ~[atTop] v) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / v n) * ∫ u in Set.Ioo (xStar - v n * y) xStar, survivalFun μ u)
      atTop (𝓝 ((-γ / (1 - γ)) * y ^ (1 - 1 / γ))) := by
  have hgap_zero : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 (xStar - xStar)) :=
      (tendsto_const_nhds (x := xStar)).sub
        (EReal.tendsto_coe.mp (hxStar ▸ (tendsto_quantile_one_sub_inv_rightEndpoint μ).congr
          fun n ↦ by rw [evtQuantile_eq_quantile_one_sub_inv]))
    rwa [sub_self] at hlim
  have hv_zero : Tendsto v atTop (𝓝 0) := by
    have hgap_pos : ∀ᶠ n : ℕ in atTop, xStar - evtQuantile μ n ≠ 0 :=
      (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦
        (sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
          (one_lt_two.trans_le (Nat.cast_le.mpr hn)))).ne'
    have hrat : Tendsto (fun n : ℕ ↦ v n / (xStar - evtQuantile μ n)) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one hgap_pos).mp hv_eq.symm
    have hmul := hrat.mul hgap_zero
    rw [one_mul] at hmul
    exact hmul.congr' (hgap_pos.mono fun n hn ↦ div_mul_cancel₀ (v n) hn)
  have hvy_nhds : Tendsto (fun n : ℕ ↦ v n * y) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hv_zero.mul_const y,
      hv_pos.mono fun _ hvn ↦ mul_pos hvn hy⟩
  have hS_pos : ∀ᶠ n in atTop,
      0 < (-γ / (1 - γ)) * (v n * y) * survivalFun μ (xStar - v n * y) := by
    filter_upwards [hv_pos] with n hvn
    have hS : 0 < survivalFun μ (xStar - v n * y) :=
      survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μ).mp (hxStar ▸
        EReal.coe_lt_coe_iff.mpr (sub_lt_self xStar (mul_pos hvn hy))))
    have h1γ : 0 < 1 - γ := by linarith
    have hng : 0 < -γ := neg_pos.mpr hγ
    positivity
  have h_eq := (tailIntegral_equiv_weibull μ hγ hdoa hxStar).comp_tendsto hvy_nhds
  have h_lim := (Asymptotics.isEquivalent_iff_tendsto_one (hS_pos.mono fun _ h ↦ h.ne')).mp h_eq
  have hsurv := tendsto_mul_survivalFun_smooth_weibull μ hγ hdoa hxStar hv_pos hv_eq hy
  have hprod := h_lim.mul (hsurv.const_mul ((-γ / (1 - γ)) * y))
  rw [one_mul] at hprod
  have hlim_eq : (-γ / (1 - γ)) * y * y ^ (-1 / γ) = (-γ / (1 - γ)) * y ^ (1 - 1 / γ) := by
    have hexp_ne : 1 + -1 / γ ≠ 0 := by
      have : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
      linarith
    rw [mul_assoc, ← Real.rpow_one_add' hy.le hexp_ne]
    congr 2; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hv_pos, hS_pos] with n hvn _
  simp only [Pi.div_apply, Function.comp_apply]
  have hS0 : survivalFun μ (xStar - v n * y) ≠ 0 :=
    (survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μ).mp (hxStar ▸
      EReal.coe_lt_coe_iff.mpr (sub_lt_self xStar (mul_pos hvn hy))))).ne'
  have h1γ : 1 - γ ≠ 0 := by linarith
  field_simp [hvn.ne', hy.ne', hS0, hγ.ne, h1γ]

theorem tendstoUniformlyOn_tailIntegral_smooth_weibull (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ xStar - evtQuantile μ n) ~[atTop] v) {M : ℝ} (hM : 0 ≤ M) :
    TendstoUniformlyOn (fun (n : ℕ) (y : ℝ) ↦
      ((n : ℝ) / v n) * ∫ u in Set.Ioo (xStar - v n * y) xStar, survivalFun μ u)
      (fun y : ℝ ↦ (-γ / (1 - γ)) * y ^ (1 - 1 / γ)) atTop (Set.Icc 0 M) := by
  have hint := integrable_id_of_weibull μ h0 hγ hdoa
  let F : ℕ → ℝ → ℝ := fun n y ↦
    ((n : ℝ) / v n) * ∫ u in Set.Ioo (xStar - v n * y) xStar, survivalFun μ u
  let G : ℝ → ℝ := fun y ↦ (-γ / (1 - γ)) * y ^ (1 - 1 / γ)
  have hexp_pos : 0 < 1 - 1 / γ := by
    have : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
    rw [neg_div] at this
    linarith
  have hF0 : ∀ n : ℕ, F n 0 = 0 := fun n ↦ by
    dsimp [F]; simp
  have hG0 : G 0 = 0 := by
    dsimp [G]; rw [Real.zero_rpow hexp_pos.ne', mul_zero]
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    refine Eventually.of_forall fun n y hy ↦ ?_
    have hy0 : y = 0 := le_antisymm hy.2 hy.1
    subst hy0
    rw [Real.dist_eq]
    change |G 0 - F n 0| < ε
    rw [hF0, hG0, sub_zero, abs_zero]
    exact hε
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hG_cont : ContinuousOn G (Set.Icc 0 M) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦
        Or.inr hexp_pos.le)
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hG_cont) (ε / 2) (half_pos hε)
    obtain ⟨m, hm⟩ := exists_nat_gt (M / δ)
    let K : ℕ := max m 1
    let step : ℝ := M / K
    have hK_pos : (0 : ℝ) < K := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1))
    have hstep_pos : 0 < step := div_pos hM_pos hK_pos
    have hstep_lt : step < δ := by
      calc step ≤ M / m := by
            rcases Nat.eq_zero_or_pos m with rfl | hm0
            · exfalso; have := (div_nonneg hM_pos.le hδ.le).trans_lt hm; simp at this
            · exact div_le_div_of_nonneg_left hM_pos.le (by positivity)
                (by exact_mod_cast le_max_left m 1)
        _ < δ := by
            have hm0 : (0 : ℝ) < m := (div_pos hM_pos hδ).trans hm
            exact (div_lt_iff₀ hm0).mpr (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hm)
    let g : ℕ → ℝ := fun j ↦ j * step
    have hg_mem : ∀ j ≤ K, g j ∈ Set.Icc 0 M := fun j hj ↦ by
      have hjR : (j : ℝ) ≤ K := by exact_mod_cast hj
      refine ⟨mul_nonneg (Nat.cast_nonneg j) hstep_pos.le, ?_⟩
      calc g j = j * step := rfl
        _ ≤ K * step := by gcongr
        _ = M := by dsimp [step]; field_simp [hK_pos.ne']
    have hall : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (K + 1),
        dist (F n (g j)) (G (g j)) < ε / 2 := by
      refine (Finset.finite_toSet (Finset.range (K + 1))).eventually_all.mpr fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · refine Eventually.of_forall fun n ↦ ?_
        have hg0 : g 0 = 0 := by simp [g]
        rw [hg0, Real.dist_eq, hF0, hG0, sub_zero, abs_zero]
        exact half_pos hε
      · have hgj_pos : 0 < g j := mul_pos (Nat.cast_pos.mpr hj_pos) hstep_pos
        exact (tendsto_tailIntegral_smooth_weibull μ hγ hdoa hxStar hv_pos hv_eq hgj_pos).eventually
          (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [hv_pos, hall] with n hvn hgrid y hy
    obtain ⟨j, hjK, hgj_le, hy_le⟩ : ∃ j < K, g j ≤ y ∧ y ≤ g (j + 1) := by
      let j0 : ℕ := ⌊y / step⌋₊
      have hq_nn : 0 ≤ y / step := div_nonneg hy.1 hstep_pos.le
      have hq_le : y / step ≤ K := by
        rw [div_le_iff₀ hstep_pos]
        calc y ≤ M := hy.2
          _ = K * step := by dsimp [step]; field_simp [hK_pos.ne']
      rcases le_or_gt j0 (K - 1) with hj0 | hj0
      · refine ⟨j0, by omega, ?_, ?_⟩
        · dsimp [g]; nlinarith [Nat.floor_le hq_nn, mul_div_cancel₀ y hstep_pos.ne']
        · dsimp [g]; push_cast
          nlinarith [(Nat.lt_floor_add_one (y / step)).le, mul_div_cancel₀ y hstep_pos.ne']
      · have hj0_ge : K ≤ j0 := by omega
        have hyM : y = M := by
          have := hq_le.antisymm ((by exact_mod_cast hj0_ge : (K : ℝ) ≤ j0).trans
            (Nat.floor_le hq_nn))
          dsimp [step] at this; field_simp [hK_pos.ne'] at this; exact this
        have h1K : 1 ≤ K := le_max_right m 1
        refine ⟨K - 1, Nat.sub_lt h1K zero_lt_one, ?_, ?_⟩
        · rw [hyM]
          calc g (K - 1) ≤ g K := by dsimp [g]; gcongr; exact_mod_cast Nat.sub_le K 1
            _ = M := by dsimp [g, step]; field_simp [hK_pos.ne']
        · rw [hyM, Nat.sub_add_cancel h1K]
          dsimp [g, step]; field_simp [hK_pos.ne']; rfl
    have hF_mono : ∀ {a b : ℝ}, a ≤ b → F n a ≤ F n b := fun {a b} hab ↦ by
      dsimp [F]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg n) hvn.le)
      refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
        (Eventually.of_forall (Set.Ioo_subset_Ioo_left (by nlinarith [hvn.le])))
      exact (integrableOn_survivalFun_Ioi hint _).mono_set Set.Ioo_subset_Ioi_self
    have hG_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → G a ≤ G b := fun {a b} ha hab ↦ by
      dsimp [G]
      have hcoeff : 0 ≤ -γ / (1 - γ) := div_nonneg (neg_pos.mpr hγ).le (by linarith)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hexp_pos.le) hcoeff
    have hF_dn := hF_mono hgj_le
    have hF_up := hF_mono hy_le
    have hG_dn := hG_mono (hg_mem j hjK.le).1 hgj_le
    have hG_up := hG_mono hy.1 hy_le
    have hgrid_j := hgrid j (Finset.mem_range.mpr (by omega))
    have hgrid_j1 := hgrid (j + 1) (Finset.mem_range.mpr (by omega))
    rw [Real.dist_eq, abs_lt] at hgrid_j hgrid_j1
    have hstep_G := huc (g j) (hg_mem j hjK.le) (g (j + 1)) (hg_mem (j + 1) (by omega)) (by
      rw [Real.dist_eq, show g j - g (j + 1) = -step by dsimp [g]; push_cast; ring,
        abs_neg, abs_of_pos hstep_pos]; exact hstep_lt)
    rw [Real.dist_eq, abs_lt] at hstep_G
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem weibull_dpValue_sub_div_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 γ))
    (hv_eq : (fun n : ℕ ↦ xStar - evtQuantile μ n) ~[atTop] v) :
    ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ n in atTop,
      |((k : ℝ) * xStar - dpValue μ n k) / v n| ≤ M
  | 0 => ⟨1, Eventually.of_forall fun _ ↦ by simp⟩
  | k + 1 => by
      have hint := integrable_id_of_weibull μ h0 hγ hdoa
      obtain ⟨x₀, hx₀_pos, hx₀⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hγ hdoa
      have hx_pos : 0 < xStar := (EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)) ▸ hx₀_pos
      obtain ⟨M_prev, hM_prev⟩ := weibull_dpValue_sub_div_bdd μ h0 hγ hdoa hxStar
        hv_pos hv_diff hv_eq k
      let C_k : ℝ := max M_prev 0
      have hCk_nn : 0 ≤ C_k := le_max_right _ _
      let h_fn : ℕ → ℕ → ℝ := fun j n ↦ ((j : ℝ) * xStar - dpValue μ n j) / v n
      have h_prev_bd : ∀ᶠ n in atTop, 0 ≤ h_fn k n ∧ h_fn k n ≤ C_k := by
        filter_upwards [hv_pos, hM_prev] with n hvn hMn
        have hnn : 0 ≤ h_fn k n := div_nonneg
          (sub_nonneg.mpr (dpValue_le_mul_rightEndpoint μ hint hxStar hx_pos.le n k)) hvn.le
        exact ⟨hnn, (le_abs_self _ |>.trans hMn).trans (le_max_left _ _)⟩
      have hα_pos : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
      obtain ⟨B, hB_gt1, hB_pow⟩ : ∃ B : ℝ, 1 ≤ B ∧ 4 * (-γ) + 4 < B ^ (-1 / γ) := by
        obtain ⟨N_B, hN_B⟩ := eventually_atTop.mp
          ((tendsto_rpow_atTop hα_pos).eventually (eventually_gt_atTop (4 * (-γ) + 4)))
        exact ⟨max N_B 1, le_max_right _ _, hN_B _ (le_max_left _ _)⟩
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_gt1
      have hS_lim := tendsto_mul_survivalFun_smooth_weibull μ hγ hdoa hxStar hv_pos hv_eq hB_pos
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
      have hlin_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (v n / v (n + 1) - 1)) atTop (𝓝 (-γ)) := by
        have h1 := (hv_succ.neg).mul hv_rat
        rw [mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
        field_simp [hvn.ne', hvn1.ne']; ring
      let M_0 : ℝ := 2 * B + 2 * C_k + 4
      have hM0_pos : 0 < M_0 := by positivity
      have h_all : ∀ᶠ n : ℕ in atTop,
          2 ≤ n ∧ 0 < v n ∧ 0 < v (n + 1) ∧ 0 ≤ h_fn k n ∧ h_fn k n ≤ C_k ∧
          3 / 4 < v n / v (n + 1) ∧ (n : ℝ) * (v n / v (n + 1) - 1) < -γ + 1 / 2 ∧
          4 * (-γ) + 4 < (n : ℝ) * survivalFun μ (xStar - v n * B) := by
        filter_upwards [eventually_ge_atTop (2 : ℕ), hv_pos,
          (tendsto_add_atTop_nat 1).eventually hv_pos, h_prev_bd,
          hv_rat.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
          hlin_lim.eventually (Iio_mem_nhds (by linarith : -γ < -γ + 1 / 2)),
          hS_lim.eventually (Ioi_mem_nhds hB_pow)]
          with n hn2 hvn hvn1 ⟨hk_nn, hk_le⟩ hr_lo hlin_hi hS_lo
        exact ⟨hn2, hvn, hvn1, hk_nn, hk_le, hr_lo, hlin_hi, hS_lo⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp h_all
      have hng : 0 < -γ := neg_pos.mpr hγ
      let K : ℝ := max (h_fn (k + 1) N) ((1 + (-γ + 1) / 2) * M_0)
      have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_right _ _)
      have hbound : ∀ m : ℕ, h_fn (k + 1) (N + m) ≤ K := by
        intro m
        induction m with
        | zero => rw [Nat.add_zero]; exact le_max_left _ _
        | succ m ih =>
            rcases hN (N + m) (Nat.le_add_right N m) with
              ⟨hn2, hvn, hvn1, _, hprev_le, hr_lo, hlin_hi, hS_lo⟩
            have hnR : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by positivity
            have hn2R : (2 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast hn2
            have hrec : h_fn (k + 1) (N + m + 1) =
                (v (N + m) / v (N + m + 1)) * h_fn (k + 1) (N + m) -
                  (1 / v (N + m + 1)) * ∫ u in Set.Ioo
                    (xStar - v (N + m) * (h_fn (k + 1) (N + m) - h_fn k (N + m))) xStar,
                    survivalFun μ u := by
              dsimp [h_fn]
              rw [dpValue_rec_tailIntegral_Ioo μ hint hxStar (N + m) k, dpThreshold_succ_succ]
              have harg : dpValue μ (N + m) (k + 1) - dpValue μ (N + m) k =
                  xStar - v (N + m) * ((((k + 1 : ℕ) : ℝ) * xStar - dpValue μ (N + m) (k + 1)) /
                    v (N + m) - (((k : ℕ) : ℝ) * xStar - dpValue μ (N + m) k) / v (N + m)) := by
                push_cast; field_simp [hvn.ne']; ring
              rw [harg]
              push_cast; field_simp [hvn.ne', hvn1.ne']; ring
            rw [show N + (m + 1) = N + m + 1 by omega, hrec]
            rcases le_or_gt M_0 (h_fn (k + 1) (N + m)) with hge | hlt
            · have hfn_nn : 0 ≤ h_fn (k + 1) (N + m) := hM0_pos.le.trans hge
              let y : ℝ := h_fn (k + 1) (N + m) - h_fn k (N + m)
              have hy_sub : h_fn (k + 1) (N + m) / 2 ≤ y - B := by
                dsimp [y, M_0] at hge ⊢; linarith
              have hyB : B < y := by linarith
              have hS_int_ge : (y - B) * v (N + m) * survivalFun μ (xStar - v (N + m) * B) ≤
                  ∫ u in Set.Ioo (xStar - v (N + m) * y) xStar, survivalFun μ u := by
                have hsub : Set.Ioo (xStar - v (N + m) * y) (xStar - v (N + m) * B) ⊆
                    Set.Ioo (xStar - v (N + m) * y) xStar :=
                  Set.Ioo_subset_Ioo_right (sub_le_self _ (mul_pos hvn hB_pos).le)
                have hint_S : IntegrableOn (survivalFun μ)
                    (Set.Ioo (xStar - v (N + m) * y) xStar) :=
                  (integrableOn_survivalFun_Ioi hint _).mono_set Set.Ioo_subset_Ioi_self
                have h1 : ∫ _ in Set.Ioo (xStar - v (N + m) * y) (xStar - v (N + m) * B),
                      survivalFun μ (xStar - v (N + m) * B) ≤
                    ∫ u in Set.Ioo (xStar - v (N + m) * y) (xStar - v (N + m) * B),
                      survivalFun μ u := by
                  refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                    (hint_S.mono_set hsub) measurableSet_Ioo fun u hu ↦
                      antitone_survivalFun μ hu.2.le
                have h2 : ∫ u in Set.Ioo (xStar - v (N + m) * y) (xStar - v (N + m) * B),
                      survivalFun μ u ≤
                    ∫ u in Set.Ioo (xStar - v (N + m) * y) xStar, survivalFun μ u :=
                  setIntegral_mono_set hint_S (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
                    (Eventually.of_forall hsub)
                have hconst : ∫ _ in Set.Ioo (xStar - v (N + m) * y) (xStar - v (N + m) * B),
                      survivalFun μ (xStar - v (N + m) * B) =
                    (y - B) * v (N + m) * survivalFun μ (xStar - v (N + m) * B) := by
                  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
                    max_eq_left (by nlinarith [hvn.le])]
                  ring
                linarith
              have hstep_neg : (1 / v (N + m + 1)) *
                  ∫ u in Set.Ioo (xStar - v (N + m) * y) xStar, survivalFun μ u ≥
                  (v (N + m) / v (N + m + 1) - 1) * h_fn (k + 1) (N + m) := by
                have hA : (v (N + m) / v (N + m + 1) - 1) * h_fn (k + 1) (N + m) ≤
                    ((-γ + 1 / 2) / ((N + m : ℕ) : ℝ)) * h_fn (k + 1) (N + m) := by
                  have hdiv := (le_div_iff₀' hnR).mpr hlin_hi.le
                  exact mul_le_mul_of_nonneg_right hdiv hfn_nn
                have hB_step : ((-γ + 1 / 2) / ((N + m : ℕ) : ℝ)) * h_fn (k + 1) (N + m) ≤
                    (1 / v (N + m + 1)) *
                      ((y - B) * v (N + m) * survivalFun μ (xStar - v (N + m) * B)) := by
                  have hLHS : (1 / v (N + m + 1)) *
                      ((y - B) * v (N + m) * survivalFun μ (xStar - v (N + m) * B)) =
                      (v (N + m) / v (N + m + 1)) *
                        ((y - B) / ((N + m : ℕ) : ℝ)) *
                        (((N + m : ℕ) : ℝ) * survivalFun μ (xStar - v (N + m) * B)) := by
                    field_simp [hvn1.ne', hnR.ne']
                  rw [hLHS]
                  have h_prod_ge :
                      (3 / 4 : ℝ) * (h_fn (k + 1) (N + m) / 2 / ((N + m : ℕ) : ℝ)) *
                        (4 * (-γ) + 4) ≤ (v (N + m) / v (N + m + 1)) *
                          ((y - B) / ((N + m : ℕ) : ℝ)) *
                          (((N + m : ℕ) : ℝ) * survivalFun μ (xStar - v (N + m) * B)) := by
                    refine mul_le_mul
                      (mul_le_mul hr_lo.le (div_le_div_of_nonneg_right hy_sub hnR.le)
                        (by positivity) (div_pos hvn hvn1).le)
                      hS_lo.le (by positivity) (by positivity)
                  have h_alg : ((-γ + 1 / 2) / ((N + m : ℕ) : ℝ)) * h_fn (k + 1) (N + m) ≤
                      (3 / 4 : ℝ) * (h_fn (k + 1) (N + m) / 2 / ((N + m : ℕ) : ℝ)) *
                        (4 * (-γ) + 4) := by
                    have h_num : -γ + 1 / 2 ≤ (3 / 2) * (-γ + 1) := by linarith
                    calc ((-γ + 1 / 2) / ((N + m : ℕ) : ℝ)) * h_fn (k + 1) (N + m)
                        = (-γ + 1 / 2) * (h_fn (k + 1) (N + m) / ((N + m : ℕ) : ℝ)) := by ring
                      _ ≤ ((3 / 2) * (-γ + 1)) *
                            (h_fn (k + 1) (N + m) / ((N + m : ℕ) : ℝ)) :=
                          mul_le_mul_of_nonneg_right h_num (by positivity)
                      _ = (3 / 4 : ℝ) * (h_fn (k + 1) (N + m) / 2 / ((N + m : ℕ) : ℝ)) *
                            (4 * (-γ) + 4) := by ring
                  exact h_alg.trans h_prod_ge
                have hC : (1 / v (N + m + 1)) *
                    ((y - B) * v (N + m) * survivalFun μ (xStar - v (N + m) * B)) ≤
                    (1 / v (N + m + 1)) *
                      ∫ u in Set.Ioo (xStar - v (N + m) * y) xStar, survivalFun μ u :=
                  mul_le_mul_of_nonneg_left hS_int_ge (one_div_nonneg.mpr hvn1.le)
                exact hA.trans (hB_step.trans hC)
              linarith
            · have hI_nn : 0 ≤ (1 / v (N + m + 1)) * ∫ u in Set.Ioo
                  (xStar - v (N + m) * (h_fn (k + 1) (N + m) - h_fn k (N + m))) xStar,
                  survivalFun μ u :=
                mul_nonneg (one_div_nonneg.mpr hvn1.le)
                  (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ survivalFun_nonneg μ _)
              have hr_le : v (N + m) / v (N + m + 1) ≤ 1 + (-γ + 1) / 2 := by
                have h1 :
                    v (N + m) / v (N + m + 1) - 1 ≤ (-γ + 1 / 2) / ((N + m : ℕ) : ℝ) :=
                  (le_div_iff₀' hnR).mpr hlin_hi.le
                have hnum_nn : 0 ≤ -γ + 1 / 2 := by linarith
                have h2 : (-γ + 1 / 2) / ((N + m : ℕ) : ℝ) ≤ (-γ + 1 / 2) / 2 :=
                  div_le_div_of_nonneg_left hnum_nn (by norm_num : (0 : ℝ) < 2) hn2R
                linarith
              have hnn_h : 0 ≤ h_fn (k + 1) (N + m) := div_nonneg
                (sub_nonneg.mpr (dpValue_le_mul_rightEndpoint μ hint hxStar hx_pos.le (N + m)
                  (k + 1))) hvn.le
              calc
                (v (N + m) / v (N + m + 1)) * h_fn (k + 1) (N + m) -
                    (1 / v (N + m + 1)) * ∫ u in Set.Ioo
                      (xStar - v (N + m) * (h_fn (k + 1) (N + m) - h_fn k (N + m))) xStar,
                      survivalFun μ u
                  ≤ (v (N + m) / v (N + m + 1)) * h_fn (k + 1) (N + m) := by linarith
                _ ≤ (1 + (-γ + 1) / 2) * M_0 := mul_le_mul hr_le hlt.le hnn_h (by positivity)
                _ ≤ K := le_max_right _ _
      refine ⟨K, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_comm m N]
      have hvn := (hN (N + m) (Nat.le_add_right N m)).2.1
      have hnn : 0 ≤ ((↑(k + 1) * xStar - dpValue μ (N + m) (k + 1)) / v (N + m)) :=
        div_nonneg (sub_nonneg.mpr
          (dpValue_le_mul_rightEndpoint μ hint hxStar hx_pos.le (N + m) (k + 1))) hvn.le
      rw [abs_of_nonneg hnn]
      exact hbound m

end Papers.arxiv_2602_18756
