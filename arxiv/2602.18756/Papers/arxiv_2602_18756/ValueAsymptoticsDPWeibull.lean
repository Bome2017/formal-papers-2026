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

public import Papers.arxiv_2602_18756.ValueAsymptoticsDPWeibullBasic

/-!
# Dynamic-Programming Value Asymptotics in the Reversed Weibull Domain

Exact DP value asymptotics in the reversed Weibull extreme-value domain of attraction (`γ < 0`)
for `arXiv:2602.18756`.

## Main declarations

- `Papers.arxiv_2602_18756.tendsto_dpValue_sub_div_weibull`: sharp endpoint-gap asymptotics
  `((k : ℝ) * xStar - dpValue μ n k) / (xStar - evtQuantile μ n) → dpScaleSeq γ k`
  (`prop:dp-value-gamma-le-0`).
- `Papers.arxiv_2602_18756.tendsto_dpValue_weibull`: first-order convergence
  `dpValue μ n k → k * xStar` for all `γ < 0`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

private theorem weibull_drift_identity {γ g0 Δ y : ℝ} (hΔ : 0 < Δ) (hy : 0 ≤ y)
    (heq : (1 - γ)⁻¹ * Δ ^ (1 - 1 / γ) = g0 + Δ) :
    (-γ) * (g0 + y) - (-γ / (1 - γ)) * y ^ (1 - 1 / γ) =
      (-γ) * ((1 - (y / Δ) ^ (1 - 1 / γ)) * g0 + (y / Δ - (y / Δ) ^ (1 - 1 / γ)) * Δ) := by
  have hy_eq : y = (y / Δ) * Δ := (div_mul_cancel₀ y hΔ.ne').symm
  have hpow : y ^ (1 - 1 / γ) = (y / Δ) ^ (1 - 1 / γ) * Δ ^ (1 - 1 / γ) := by
    conv_lhs => rw [hy_eq]
    exact Real.mul_rpow (div_nonneg hy hΔ.le) hΔ.le
  have hphi : (-γ / (1 - γ)) * y ^ (1 - 1 / γ) = (-γ) * ((y / Δ) ^ (1 - 1 / γ) * (g0 + Δ)) := by
    rw [hpow]
    calc (-γ / (1 - γ)) * ((y / Δ) ^ (1 - 1 / γ) * Δ ^ (1 - 1 / γ))
        = (-γ) * ((y / Δ) ^ (1 - 1 / γ) * ((1 - γ)⁻¹ * Δ ^ (1 - 1 / γ))) := by ring
      _ = (-γ) * ((y / Δ) ^ (1 - 1 / γ) * (g0 + Δ)) := by rw [heq]
  rw [hphi]
  nth_rw 1 [hy_eq]
  ring

private theorem tendsto_dpValue_sub_div_smooth_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ xStar - evtQuantile μ n) ~[atTop] v)
    (hv_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 γ)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ ((k : ℝ) * xStar - dpValue μ n k) / v n)
      atTop (𝓝 (dpScaleSeq γ k))
  | 0 => by simp
  | k + 1 => by
      have hint := integrable_id_of_weibull μ h0 hγ hdoa
      obtain ⟨x₀, hx₀_pos, hx₀⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hγ hdoa
      have hx_pos : 0 < xStar := (EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)) ▸ hx₀_pos
      have ih := tendsto_dpValue_sub_div_smooth_weibull μ h0 hγ hdoa hxStar
        hv_pos hv_eq hv_diff k
      let hk : ℕ → ℝ := fun n ↦ ((k : ℝ) * xStar - dpValue μ n k) / v n
      let h : ℕ → ℝ := fun n ↦ (((k + 1 : ℕ) : ℝ) * xStar - dpValue μ n (k + 1)) / v n
      let hStar_prev : ℝ := dpScaleSeq γ k
      let hStar : ℝ := dpScaleSeq γ (k + 1)
      have hhStar_eq : (1 - γ)⁻¹ * (hStar - hStar_prev) ^ (1 - 1 / γ) = hStar := by
        cases k with
        | zero =>
            dsimp [hStar, hStar_prev]
            rw [dpScaleSeq_def, dpScaleSeq_def, dpSeq_one, dpSeq_zero, zero_div, sub_zero]
            have h1γ : 0 < 1 - γ := by linarith
            rw [one_div, ← Real.rpow_neg h1γ.le, ← Real.rpow_mul h1γ.le,
              show (-γ) * (1 - 1 / γ) = 1 - γ by field_simp [hγ.ne]; ring,
              ← Real.rpow_neg_one, ← Real.rpow_add h1γ]
            congr 1; ring
        | succ k' =>
            have h1 := dpScaleSeq_succ_eq (by linarith : γ < 1) hγ.ne (by omega : 1 ≤ k' + 1)
            rw [show -(1 - γ) / γ = 1 - 1 / γ by field_simp [hγ.ne]; ring] at h1
            exact h1.symm
      have hΔ_pos : 0 < hStar - hStar_prev := by
        dsimp [hStar, hStar_prev]
        rw [dpScaleSeq_def, dpScaleSeq_def, ← sub_div]
        exact div_pos (sub_pos.mpr (dpSeq_strictMono (by linarith : γ < 1) hγ.ne
          (Nat.lt_succ_self k))) (Real.rpow_pos_of_pos (by linarith : 0 < 1 - γ) γ)
      have hhStar_prev_nn : 0 ≤ hStar_prev := by
        cases k with
        | zero => simp [hStar_prev]
        | succ k' =>
            dsimp [hStar_prev]
            rw [dpScaleSeq_def]
            exact div_nonneg (dpSeq_pos (by linarith : γ < 1) hγ.ne (Nat.succ_pos k')).le
              (Real.rpow_nonneg (by linarith : 0 ≤ 1 - γ) _)
      have hhStar_pos : 0 < hStar := by linarith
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
        field_simp [hvn.ne', hvn1.ne']
        ring
      obtain ⟨M_bd, hM_bd⟩ := weibull_dpValue_sub_div_bdd μ h0 hγ hdoa hxStar
        hv_pos hv_diff hv_eq (k + 1)
      let M_nn : ℝ := max M_bd 1
      have hM_nn : 0 < M_nn := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h_le_hk : ∀ᶠ n in atTop, hk n ≤ h n :=
        hv_pos.mono fun n hvn ↦ by
          dsimp [h, hk]
          have hth := dpThreshold_le_rightEndpoint μ hint hxStar hx_pos.le (n + 1) (k + 1)
          rw [dpThreshold_succ_succ] at hth
          refine div_le_div_of_nonneg_right ?_ hvn.le
          push_cast; linarith
      have h_nonneg : ∀ᶠ n in atTop, 0 ≤ h n :=
        hv_pos.mono fun n hvn ↦ div_nonneg
          (sub_nonneg.mpr (dpValue_le_mul_rightEndpoint μ hint hxStar hx_pos.le n (k + 1))) hvn.le
      have h_hk_nonneg : ∀ᶠ n in atTop, 0 ≤ hk n :=
        hv_pos.mono fun n hvn ↦ div_nonneg
          (sub_nonneg.mpr (dpValue_le_mul_rightEndpoint μ hint hxStar hx_pos.le n k)) hvn.le
      let drift : ℕ → ℝ := fun n ↦ (n : ℝ) * (h (n + 1) - h n)
      have hrec : ∀ᶠ n in atTop, h (n + 1) - h n = (1 / (n : ℝ)) * drift n :=
        (eventually_gt_atTop 0).mono fun n hn ↦ by
          have hnR : (n : ℝ) ≠ 0 := by positivity
          dsimp [drift]; field_simp [hnR]
      have h_eq_step : (fun n : ℕ ↦ h (n + 1) - h n) =ᶠ[atTop] fun n ↦
          (v n / v (n + 1) - 1) * h n - (v n / v (n + 1)) * (n : ℝ)⁻¹ *
            (((n : ℝ) / v n) * ∫ u in Set.Ioo (xStar - v n * (h n - hk n)) xStar,
              survivalFun μ u) := by
        filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos, eventually_gt_atTop 0]
          with n hvn hvn1 hn0
        have hnR : (n : ℝ) ≠ 0 := by positivity
        dsimp [h, hk]
        rw [dpValue_rec_tailIntegral_Ioo μ hint hxStar n k, dpThreshold_succ_succ]
        have harg : dpValue μ n (k + 1) - dpValue μ n k =
            xStar - v n * ((((k + 1 : ℕ) : ℝ) * xStar - dpValue μ n (k + 1)) / v n -
              ((k : ℝ) * xStar - dpValue μ n k) / v n) := by
          push_cast; field_simp [hvn.ne']; ring
        rw [harg]
        push_cast; field_simp [hvn.ne', hvn1.ne', hnR]; ring
      have hstep : Tendsto (fun n : ℕ ↦ h (n + 1) - h n) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (v n / v (n + 1) - 1) * h n) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (g := fun n : ℕ ↦ |v n / v (n + 1) - 1| * M_bd)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hM_bd.mono fun n hn ↦ ?_) ?_)
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
          · simpa using ((hv_rat.sub_const 1).abs.mul_const M_bd)
        have hI_M := tendsto_tailIntegral_smooth_weibull μ hγ hdoa hxStar hv_pos hv_eq hM_nn
        have h2 : Tendsto (fun n : ℕ ↦ (v n / v (n + 1)) * (n : ℝ)⁻¹ *
            (((n : ℝ) / v n) * ∫ u in Set.Ioo (xStar - v n * (h n - hk n)) xStar,
              survivalFun μ u)) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (g := fun n : ℕ ↦ (v n / v (n + 1)) * (n : ℝ)⁻¹ *
              (((n : ℝ) / v n) * ∫ u in Set.Ioo (xStar - v n * M_nn) xStar, survivalFun μ u))
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
          · filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos,
              hM_bd, h_le_hk, h_hk_nonneg] with n hvn hvn1 hMn hle hk_nn
            have hdiff_le : h n - hk n ≤ M_nn := by
              have := (le_abs_self (h n)).trans hMn
              linarith [le_max_left M_bd 1]
            have hI_nn : 0 ≤ ((n : ℝ) / v n) *
                ∫ u in Set.Ioo (xStar - v n * (h n - hk n)) xStar, survivalFun μ u :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg n) hvn.le)
                (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ survivalFun_nonneg μ _)
            have hI_le : ((n : ℝ) / v n) *
                  ∫ u in Set.Ioo (xStar - v n * (h n - hk n)) xStar, survivalFun μ u ≤
                ((n : ℝ) / v n) *
                  ∫ u in Set.Ioo (xStar - v n * M_nn) xStar, survivalFun μ u := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg n) hvn.le)
              refine setIntegral_mono_set
                ((integrableOn_survivalFun_Ioi hint _).mono_set Set.Ioo_subset_Ioi_self)
                (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
                (Eventually.of_forall (Set.Ioo_subset_Ioo_left (by nlinarith [hvn.le])))
            have hcoeff_nn : 0 ≤ (v n / v (n + 1)) * (n : ℝ)⁻¹ :=
              mul_nonneg (div_pos hvn hvn1).le (inv_nonneg.mpr (Nat.cast_nonneg n))
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoeff_nn hI_nn)]
            exact mul_le_mul_of_nonneg_left hI_le hcoeff_nn
          · have hprod := (hv_rat.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul
              hI_M
            simpa only [Function.comp_apply, mul_zero, zero_mul] using hprod
        have hsub := h1.sub h2
        rw [sub_zero] at hsub
        exact hsub.congr' (h_eq_step.mono fun _ hh ↦ hh.symm)
      have hc1_pos : ∃ c₁ > 0, ∀ᶠ n in atTop, c₁ ≤ h n := by
        cases k with
        | zero =>
            have h_pos_all : ∀ᶠ n in atTop, 0 < h n :=
              hv_pos.mono fun n hvn ↦ by
                dsimp [h]
                rw [Nat.cast_one, one_mul]
                exact div_pos (sub_pos.mpr (dpValue_one_lt_rightEndpoint μ h0 hγ hdoa hxStar n))
                  hvn
            have hng : 0 < -γ := neg_pos.mpr hγ
            let p_exp : ℝ := -1 / γ
            have hp_pos : 0 < p_exp := div_pos_of_neg_of_neg (by norm_num) hγ
            let c : ℝ := (((-γ) / 16) ^ (1 / p_exp)) / 2
            have hc_pos : 0 < c := by positivity
            have h2c_pow : (2 * c) ^ (-1 / γ) = (-γ) / 16 := by
              dsimp [c]
              rw [mul_div_cancel₀ _ two_ne_zero, show (-1 / γ) = p_exp by rfl,
                ← Real.rpow_mul (by positivity : 0 ≤ (-γ) / 16),
                one_div_mul_cancel hp_pos.ne', Real.rpow_one]
            have hS_lim := tendsto_mul_survivalFun_smooth_weibull μ hγ hdoa hxStar hv_pos hv_eq
              (mul_pos two_pos hc_pos)
            rw [h2c_pow] at hS_lim
            have h_all : ∀ᶠ n : ℕ in atTop,
                1 ≤ n ∧ 0 < h n ∧ 0 < v n ∧ 0 < v (n + 1) ∧ v n / v (n + 1) < 2 ∧
                (-γ) / 2 < (n : ℝ) * (v n / v (n + 1) - 1) ∧
                (n : ℝ) * survivalFun μ (xStar - v n * (2 * c)) < (-γ) / 8 ∧
                |h (n + 1) - h n| < c := by
              filter_upwards [eventually_ge_atTop (1 : ℕ), h_pos_all, hv_pos,
                (tendsto_add_atTop_nat 1).eventually hv_pos,
                hv_rat.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
                hlin_lim.eventually (Ioi_mem_nhds (by linarith : (-γ) / 2 < -γ)),
                hS_lim.eventually (Iio_mem_nhds (by linarith : (-γ) / 16 < (-γ) / 8)),
                hstep.eventually (Metric.ball_mem_nhds (0 : ℝ) hc_pos)]
                with n hn1 hh_pos hvn hvn1 hr_hi hlin_lo hS_hi hst
              have hst' : |h (n + 1) - h n| < c := by simpa [Real.dist_eq] using hst
              exact ⟨hn1, hh_pos, hvn, hvn1, hr_hi, hlin_lo, hS_hi, hst'⟩
            obtain ⟨N, hN⟩ := eventually_atTop.mp h_all
            refine ⟨min (h N) c, lt_min (hN N le_rfl).2.1 hc_pos,
              eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
            rw [Nat.add_comm m N]
            induction m with
            | zero => rw [Nat.add_zero]; exact min_le_left _ _
            | succ m ihm =>
                rcases hN (N + m) (Nat.le_add_right N m) with
                  ⟨hn1, hh_pos, hvn, hvn1, hr_hi, hlin_lo, hS_hi, hst⟩
                have hnR : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast hn1
                rw [show N + (m + 1) = N + m + 1 by omega]
                rcases le_or_gt (h (N + m)) (2 * c) with hle | hgt
                · have hrec_n : h (N + m + 1) - h (N + m) =
                      (v (N + m) / v (N + m + 1) - 1) * h (N + m) -
                        (1 / v (N + m + 1)) *
                          ∫ u in Set.Ioo (xStar - v (N + m) * h (N + m)) xStar,
                            survivalFun μ u := by
                    dsimp [h]
                    rw [dpValue_rec_tailIntegral_Ioo μ hint hxStar (N + m) 0,
                      dpThreshold_succ_succ, dpValue_zero_right, sub_zero]
                    have harg : dpValue μ (N + m) 1 =
                        xStar - v (N + m) * ((((0 + 1 : ℕ) : ℝ) * xStar - dpValue μ (N + m) 1) /
                          v (N + m)) := by
                      push_cast; field_simp [hvn.ne']; ring
                    rw [harg]
                    push_cast; field_simp [hvn.ne', hvn1.ne']; ring
                  have hI_bd : ∫ u in Set.Ioo (xStar - v (N + m) * h (N + m)) xStar,
                        survivalFun μ u ≤
                      h (N + m) * v (N + m) * survivalFun μ (xStar - v (N + m) * (2 * c)) := by
                    have hint_S : IntegrableOn (survivalFun μ)
                        (Set.Ioo (xStar - v (N + m) * h (N + m)) xStar) :=
                      (integrableOn_survivalFun_Ioi hint _).mono_set Set.Ioo_subset_Ioi_self
                    have h1 : ∫ u in Set.Ioo (xStar - v (N + m) * h (N + m)) xStar,
                          survivalFun μ u ≤
                        ∫ _ in Set.Ioo (xStar - v (N + m) * h (N + m)) xStar,
                          survivalFun μ (xStar - v (N + m) * (2 * c)) :=
                      setIntegral_mono_on hint_S (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                        measurableSet_Ioo
                        fun u hu ↦ antitone_survivalFun μ (by nlinarith [hu.1, hvn.le])
                    have h2 : ∫ _ in Set.Ioo (xStar - v (N + m) * h (N + m)) xStar,
                          survivalFun μ (xStar - v (N + m) * (2 * c)) =
                        h (N + m) * v (N + m) * survivalFun μ (xStar - v (N + m) * (2 * c)) := by
                      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
                        max_eq_left (by nlinarith [hvn.le, hh_pos.le])]
                      ring
                    linarith
                  have hstep_pos : 0 ≤ h (N + m + 1) - h (N + m) := by
                    rw [hrec_n]
                    have hA : ((-γ) / 2 / ((N + m : ℕ) : ℝ)) * h (N + m) ≤
                        (v (N + m) / v (N + m + 1) - 1) * h (N + m) :=
                      mul_le_mul_of_nonneg_right ((div_le_iff₀' hnR).mpr hlin_lo.le) hh_pos.le
                    have hB : (1 / v (N + m + 1)) *
                        ∫ u in Set.Ioo (xStar - v (N + m) * h (N + m)) xStar, survivalFun μ u ≤
                        2 * ((-γ) / 8 / ((N + m : ℕ) : ℝ)) * h (N + m) := by
                      have h1 := mul_le_mul_of_nonneg_left hI_bd (one_div_nonneg.mpr hvn1.le)
                      have h2 : (1 / v (N + m + 1)) * (h (N + m) * v (N + m) *
                          survivalFun μ (xStar - v (N + m) * (2 * c))) =
                          (v (N + m) / v (N + m + 1)) *
                            (((N + m : ℕ) : ℝ) * survivalFun μ (xStar - v (N + m) * (2 * c))) /
                            ((N + m : ℕ) : ℝ) * h (N + m) := by
                        field_simp [hvn1.ne', hnR.ne']
                      have hS_nn : 0 ≤ ((N + m : ℕ) : ℝ) *
                          survivalFun μ (xStar - v (N + m) * (2 * c)) :=
                        mul_nonneg hnR.le (survivalFun_nonneg μ _)
                      have h3 : (v (N + m) / v (N + m + 1)) *
                          (((N + m : ℕ) : ℝ) * survivalFun μ (xStar - v (N + m) * (2 * c))) ≤
                          2 * ((-γ) / 8) :=
                        mul_le_mul hr_hi.le hS_hi.le hS_nn (by norm_num)
                      have h4 := div_le_div_of_nonneg_right h3 hnR.le
                      rw [h2] at h1
                      have h5 := mul_le_mul_of_nonneg_right h4 hh_pos.le
                      rw [show 2 * (-γ / 8) / ((N + m : ℕ) : ℝ) * h (N + m) =
                        2 * (-γ / 8 / ((N + m : ℕ) : ℝ)) * h (N + m) by ring] at h5
                      exact h1.trans h5
                    have hdiff_nn : 2 * (-γ / 8 / ((N + m : ℕ) : ℝ)) * h (N + m) ≤
                        (-γ / 2 / ((N + m : ℕ) : ℝ)) * h (N + m) := by
                      have h1' : 2 * (-γ / 8 / ((N + m : ℕ) : ℝ)) =
                          (-γ / 4) / ((N + m : ℕ) : ℝ) := by ring
                      have h2' : (-γ / 2 / ((N + m : ℕ) : ℝ)) =
                          (-γ / 2) / ((N + m : ℕ) : ℝ) := by ring
                      rw [h1', h2']
                      exact mul_le_mul_of_nonneg_right
                        (div_le_div_of_nonneg_right (by linarith : -γ / 4 ≤ -γ / 2) hnR.le)
                        hh_pos.le
                    linarith
                  exact (ihm (by omega)).trans (by linarith)
                · have := (abs_lt.mp hst).1
                  exact (min_le_right (h N) c).trans (by linarith)
        | succ k' =>
            have hhStar_prev_pos : 0 < hStar_prev := by
              dsimp [hStar_prev]
              rw [dpScaleSeq_def]
              exact div_pos (dpSeq_pos (by linarith : γ < 1) hγ.ne (Nat.succ_pos k'))
                (Real.rpow_pos_of_pos (by linarith : 0 < 1 - γ) γ)
            refine ⟨hStar_prev / 2, half_pos hhStar_prev_pos, ?_⟩
            filter_upwards [ih.eventually (Ioi_mem_nhds (half_lt_self hhStar_prev_pos)), h_le_hk]
              with n hkn hle
            exact hkn.le.trans hle
      obtain ⟨c₁, hc₁_pos, hc₁⟩ := hc1_pos
      have hdrift_eq : ∀ᶠ n in atTop, drift n =
          ((n : ℝ) * (v n / v (n + 1) - 1)) * h n - (v n / v (n + 1)) *
            (((n : ℝ) / v n) * ∫ u in Set.Ioo (xStar - v n * (h n - hk n)) xStar,
              survivalFun μ u) := by
        filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos, eventually_gt_atTop 0]
          with n hvn hvn1 hn0
        have hnR : (n : ℝ) ≠ 0 := by positivity
        dsimp [drift, h, hk]
        rw [dpValue_rec_tailIntegral_Ioo μ hint hxStar n k, dpThreshold_succ_succ]
        have harg : dpValue μ n (k + 1) - dpValue μ n k =
            xStar - v n * ((((k + 1 : ℕ) : ℝ) * xStar - dpValue μ n (k + 1)) / v n -
              ((k : ℝ) * xStar - dpValue μ n k) / v n) := by
          push_cast; field_simp [hvn.ne']; ring
        rw [harg]
        push_cast; field_simp [hvn.ne', hvn1.ne', hnR]; ring
      let B_unif : ℝ := M_nn + hStar + hStar_prev + 2
      have hB_unif : 0 ≤ B_unif := by positivity
      let φ : ℝ → ℝ := fun y ↦ (-γ / (1 - γ)) * y ^ (1 - 1 / γ)
      have hexp_gt1 : 1 < 1 - 1 / γ := by
        have : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
        rw [neg_div] at this
        linarith
      have hφ_cont : ContinuousOn φ (Set.Icc 0 B_unif) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦
          Or.inr (zero_lt_one.trans hexp_gt1).le)
      have hunif := Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_tailIntegral_smooth_weibull μ h0 hγ hdoa hxStar hv_pos hv_eq
          hB_unif)
      have hdrift_approx :
          Tendsto (fun n : ℕ ↦ |drift n - ((-γ) * h n - φ (h n - hk n))|) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε₀ hε₀
        let ε : ℝ := min ε₀ 4
        have hε : 0 < ε := lt_min hε₀ (by norm_num)
        let M_φ : ℝ := φ B_unif + 2
        have hMφ_pos : 0 < M_φ := by
          have : 0 ≤ φ B_unif := mul_nonneg (div_pos (neg_pos.mpr hγ) (by linarith)).le
            (Real.rpow_nonneg hB_unif _)
          linarith
        rw [← eventually_atTop]
        filter_upwards [hdrift_eq, hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos,
          hM_bd, h_le_hk, h_hk_nonneg, hunif (ε / 4) (by positivity),
          hlin_lim.eventually (Metric.ball_mem_nhds (-γ)
            (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 4)) hM_nn)),
          hv_rat.eventually (Metric.ball_mem_nhds (1 : ℝ)
            (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 4)) hMφ_pos))]
          with n hdr_n hvn _ hMn hle hk_nn hunif_n hlin_n hrat_n
        have hdiff_mem : h n - hk n ∈ Set.Icc 0 B_unif := by
          refine ⟨sub_nonneg.mpr hle, ?_⟩
          have := (le_abs_self (h n)).trans hMn
          dsimp [B_unif, M_nn]
          linarith [le_max_left M_bd 1, hhStar_pos.le, hhStar_prev_nn]
        let T_n : ℝ := ((n : ℝ) / v n) *
          ∫ u in Set.Ioo (xStar - v n * (h n - hk n)) xStar, survivalFun μ u
        have hTn_err : |T_n - φ (h n - hk n)| < ε / 4 := by
          have h1 := hunif_n (h n - hk n) hdiff_mem
          rw [Real.dist_eq, abs_sub_comm] at h1
          exact h1
        have hTn_bd : |T_n| ≤ M_φ := by
          have hTn_nn : 0 ≤ T_n := mul_nonneg (div_nonneg (Nat.cast_nonneg n) hvn.le)
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ survivalFun_nonneg μ _)
          have hφ_le : φ (h n - hk n) ≤ φ B_unif := by
            dsimp [φ]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdiff_mem.1 hdiff_mem.2
              (zero_lt_one.trans hexp_gt1).le) (div_pos (neg_pos.mpr hγ) (by linarith)).le
          rw [abs_of_nonneg hTn_nn]
          have := (abs_lt.mp hTn_err).2
          have hε4 : ε / 4 ≤ 1 := by linarith [min_le_right ε₀ 4]
          dsimp [M_φ]; linarith
        have ht1 : |((n : ℝ) * (v n / v (n + 1) - 1) - (-γ)) * h n| < ε / 4 := by
          have h1 : |(n : ℝ) * (v n / v (n + 1) - 1) - (-γ)| < ε / 4 / M_nn := by
            rw [Real.dist_eq] at hlin_n
            exact hlin_n
          rw [abs_mul]
          calc |(n : ℝ) * (v n / v (n + 1) - 1) - (-γ)| * |h n|
              ≤ |(n : ℝ) * (v n / v (n + 1) - 1) - (-γ)| * M_nn :=
                mul_le_mul_of_nonneg_left (hMn.trans (le_max_left _ _)) (abs_nonneg _)
            _ < (ε / 4 / M_nn) * M_nn := mul_lt_mul_of_pos_right h1 hM_nn
            _ = ε / 4 := div_mul_cancel₀ _ hM_nn.ne'
        have ht2 : |(v n / v (n + 1) - 1) * T_n| < ε / 4 := by
          have h1 : |v n / v (n + 1) - 1| < ε / 4 / M_φ := by
            rw [Real.dist_eq] at hrat_n
            exact hrat_n
          rw [abs_mul]
          calc |v n / v (n + 1) - 1| * |T_n|
              ≤ |v n / v (n + 1) - 1| * M_φ := mul_le_mul_of_nonneg_left hTn_bd (abs_nonneg _)
            _ < (ε / 4 / M_φ) * M_φ := mul_lt_mul_of_pos_right h1 hMφ_pos
            _ = ε / 4 := div_mul_cancel₀ _ hMφ_pos.ne'
        have hdecomp : drift n - ((-γ) * h n - φ (h n - hk n)) =
            ((n : ℝ) * (v n / v (n + 1) - 1) - (-γ)) * h n -
              (v n / v (n + 1) - 1) * T_n - (T_n - φ (h n - hk n)) := by
          rw [hdr_n]; dsimp [T_n]; ring
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _), hdecomp]
        have hε_le : ε ≤ ε₀ := min_le_left _ _
        calc |((n : ℝ) * (v n / v (n + 1) - 1) - (-γ)) * h n -
              (v n / v (n + 1) - 1) * T_n - (T_n - φ (h n - hk n))|
            ≤ |((n : ℝ) * (v n / v (n + 1) - 1) - (-γ)) * h n -
                (v n / v (n + 1) - 1) * T_n| + |T_n - φ (h n - hk n)| := abs_sub _ _
          _ ≤ |((n : ℝ) * (v n / v (n + 1) - 1) - (-γ)) * h n| +
                |(v n / v (n + 1) - 1) * T_n| + |T_n - φ (h n - hk n)| :=
              add_le_add (abs_sub _ _) le_rfl
          _ < ε / 4 + ε / 4 + ε / 4 := by linarith
          _ < ε := by linarith
          _ ≤ ε₀ := hε_le
      have huc := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont)
      have hpos : ∀ a < hStar, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, h n ≤ a → δ ≤ drift n := by
        intro a ha
        cases k with
        | zero =>
            rcases lt_or_ge a c₁ with ha_lt | ha_ge
            · refine ⟨1, one_pos, ?_⟩
              obtain ⟨N, hN⟩ := eventually_atTop.mp hc₁
              exact ⟨N, fun n hn hha ↦ absurd ((hN n hn).trans hha) ha_lt.not_ge⟩
            · let s_lo : ℝ := c₁ / hStar
              let s_a : ℝ := a / hStar
              have hs_lo : 0 < s_lo := div_pos hc₁_pos hhStar_pos
              have hs_a : s_a < 1 := (div_lt_one hhStar_pos).mpr ha
              have hp_sub : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
              have hsa_pow : s_a ^ (-1 / γ) < 1 :=
                Real.rpow_lt_one (div_nonneg (hc₁_pos.le.trans ha_ge) hhStar_pos.le) hs_a hp_sub
              let c_gap : ℝ := (-γ) * hStar * s_lo * (1 - s_a ^ (-1 / γ))
              have hc_gap : 0 < c_gap := by
                have hng : 0 < -γ := neg_pos.mpr hγ
                have h1p : 0 < 1 - s_a ^ (-1 / γ) := sub_pos.mpr hsa_pow
                positivity
              have h_ev : ∀ᶠ n : ℕ in atTop, h n ≤ a → c_gap / 2 ≤ drift n := by
                filter_upwards [hc₁, hdrift_approx.eventually (Iio_mem_nhds (half_pos hc_gap))]
                  with n hc1_n hdiff_n hha
                have hk0 : hk n = 0 := by simp [hk]
                rw [hk0, sub_zero] at hdiff_n
                have hid := weibull_drift_identity hhStar_pos (hc₁_pos.le.trans hc1_n) (by
                  dsimp [hStar_prev] at hhStar_eq
                  rw [dpScaleSeq_def, dpSeq_zero, zero_div, sub_zero] at hhStar_eq
                  rw [zero_add]
                  exact hhStar_eq)
                rw [zero_add] at hid
                let s : ℝ := h n / hStar
                have hs_ge : s_lo ≤ s := div_le_div_of_nonneg_right hc1_n hhStar_pos.le
                have hs_le : s ≤ s_a := div_le_div_of_nonneg_right hha hhStar_pos.le
                have hs_pos : 0 < s := hs_lo.trans_le hs_ge
                have hpow_split : s ^ (1 - 1 / γ) = s * s ^ (-1 / γ) := by
                  rw [← Real.rpow_one_add' hs_pos.le (by linarith : 1 + -1 / γ ≠ 0)]
                  congr 1; ring
                have hs_p : s ^ (-1 / γ) ≤ s_a ^ (-1 / γ) :=
                  Real.rpow_le_rpow hs_pos.le hs_le hp_sub.le
                have hsub_ge : s_lo * (1 - s_a ^ (-1 / γ)) ≤ s - s ^ (1 - 1 / γ) := by
                  rw [hpow_split, show s - s * s ^ (-1 / γ) = s * (1 - s ^ (-1 / γ)) by ring]
                  exact mul_le_mul hs_ge (by linarith) (by linarith) hs_pos.le
                have hgap_ge : c_gap ≤ (-γ) * h n - φ (h n) := by
                  rw [show φ (h n) = (-γ / (1 - γ)) * (h n) ^ (1 - 1 / γ) by rfl, hid, mul_zero,
                    zero_add]
                  dsimp [c_gap]
                  have := mul_le_mul_of_nonneg_left hsub_ge
                    (mul_pos (neg_pos.mpr hγ) hhStar_pos).le
                  linarith [show (-γ) * (s - s ^ (1 - 1 / γ)) * hStar =
                    (-γ) * hStar * (s - s ^ (1 - 1 / γ)) by ring]
                linarith [(abs_lt.mp hdiff_n).1]
              obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
              exact ⟨c_gap / 2, half_pos hc_gap, N, hN⟩
        | succ k' =>
            have hhStar_prev_pos : 0 < hStar_prev := by
              dsimp [hStar_prev]
              rw [dpScaleSeq_def]
              exact div_pos (dpSeq_pos (by linarith : γ < 1) hγ.ne (Nat.succ_pos k'))
                (Real.rpow_pos_of_pos (by linarith : 0 < 1 - γ) γ)
            rcases lt_or_ge a hStar_prev with ha_lt | ha_ge
            · have h_ev : ∀ᶠ n : ℕ in atTop, h n ≤ a → (1 : ℝ) ≤ drift n := by
                filter_upwards [h_le_hk, ih.eventually (Ioi_mem_nhds ha_lt)] with n hle hkn hha
                have hkn' : a < hk n := by simpa [hk] using hkn
                exact absurd ((hkn'.trans_le hle).trans_le hha) (lt_irrefl a)
              obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
              exact ⟨1, one_pos, N, hN⟩
            · let s_a : ℝ := (a - hStar_prev) / (hStar - hStar_prev)
              have hsa_nn : 0 ≤ s_a := div_nonneg (sub_nonneg.mpr ha_ge) hΔ_pos.le
              have hsa_lt1 : s_a < 1 := (div_lt_one hΔ_pos).mpr (by linarith)
              have hsa_pow : s_a ^ (1 - 1 / γ) < 1 :=
                Real.rpow_lt_one hsa_nn hsa_lt1 (zero_lt_one.trans hexp_gt1)
              let c_gap : ℝ := (-γ) * (1 - s_a ^ (1 - 1 / γ)) * hStar_prev
              have hc_gap : 0 < c_gap := by
                have hng : 0 < -γ := neg_pos.mpr hγ
                have h1p : 0 < 1 - s_a ^ (1 - 1 / γ) := sub_pos.mpr hsa_pow
                positivity
              obtain ⟨δ_uc, hδ_uc, huc_bound⟩ := huc (c_gap / 4) (by positivity)
              let ε_a : ℝ := min δ_uc (c_gap / (4 * (-γ)))
              have hε_a : 0 < ε_a :=
                lt_min hδ_uc (div_pos hc_gap (mul_pos (by norm_num : (0 : ℝ) < 4) (neg_pos.mpr hγ)))
              have h_ev : ∀ᶠ n : ℕ in atTop, h n ≤ a → c_gap / 4 ≤ drift n := by
                filter_upwards [h_le_hk, hM_bd, h_hk_nonneg,
                  ih.eventually (Metric.ball_mem_nhds hStar_prev hε_a),
                  hdrift_approx.eventually
                    (Iio_mem_nhds (div_pos hc_gap (by norm_num : (0 : ℝ) < 4)))]
                  with n hle hMn hk_nn hhk_ball hdiff_n hha
                have hhk_dist : |hk n - hStar_prev| < ε_a := by
                  simpa [hk, Real.dist_eq] using hhk_ball
                have hdiff_nn : 0 ≤ h n - hk n := sub_nonneg.mpr hle
                have hdiff_mem : h n - hk n ∈ Set.Icc 0 B_unif := by
                  refine ⟨hdiff_nn, ?_⟩
                  have := (le_abs_self (h n)).trans hMn
                  dsimp [B_unif, M_nn]
                  linarith [le_max_left M_bd 1, hhStar_pos.le, hhStar_prev_nn]
                let y_c : ℝ := max (h n - hStar_prev) 0
                have hyc_nn : 0 ≤ y_c := le_max_right _ _
                have hyc_le_a : y_c ≤ a - hStar_prev :=
                  max_le (sub_le_sub_right hha _) (sub_nonneg.mpr ha_ge)
                have hyc_mem : y_c ∈ Set.Icc 0 B_unif := by
                  refine ⟨hyc_nn, ?_⟩
                  dsimp [B_unif, M_nn]
                  linarith [le_max_left M_bd 1, hhStar_prev_nn]
                have hyc_dist : |(h n - hk n) - y_c| ≤ |hk n - hStar_prev| := by
                  rcases le_or_gt hStar_prev (h n) with h1 | h1
                  · rw [show y_c = h n - hStar_prev by
                      dsimp [y_c]; exact max_eq_left (sub_nonneg.mpr h1)]
                    rw [show h n - hk n - (h n - hStar_prev) = -(hk n - hStar_prev) by ring,
                      abs_neg]
                  · rw [show y_c = 0 by dsimp [y_c]; exact max_eq_right (sub_nonpos.mpr h1.le),
                      sub_zero, abs_of_nonneg hdiff_nn]
                    have hsub_le : h n - hk n ≤ hStar_prev - hk n := by linarith
                    rw [abs_sub_comm]
                    exact hsub_le.trans (le_abs_self _)
                have hφ_err : |φ (h n - hk n) - φ y_c| < c_gap / 4 := by
                  simpa [Real.dist_eq] using huc_bound (h n - hk n) hdiff_mem y_c hyc_mem
                    (by
                      rw [Real.dist_eq]
                      exact hyc_dist.trans_lt (hhk_dist.trans_le (min_le_left _ _)))
                have h_lin_err : (-γ) * (hStar_prev + y_c) - (-γ) * h n < c_gap / 4 := by
                  have hsub_le : hStar_prev + y_c - h n ≤ |hk n - hStar_prev| := by
                    rcases le_or_gt hStar_prev (h n) with h1 | h1
                    · rw [show y_c = h n - hStar_prev by
                        dsimp [y_c]; exact max_eq_left (sub_nonneg.mpr h1)]
                      linarith [abs_nonneg (hk n - hStar_prev)]
                    · rw [show y_c = 0 by
                        dsimp [y_c]; exact max_eq_right (sub_nonpos.mpr h1.le), add_zero]
                      have h1' : hStar_prev - h n ≤ hStar_prev - hk n := by linarith
                      rw [abs_sub_comm]; exact h1'.trans (le_abs_self _)
                  have hlt_ε : hStar_prev + y_c - h n < c_gap / (4 * (-γ)) :=
                    hsub_le.trans_lt (hhk_dist.trans_le (min_le_right _ _))
                  calc (-γ) * (hStar_prev + y_c) - (-γ) * h n
                      = (-γ) * (hStar_prev + y_c - h n) := by ring
                    _ < (-γ) * (c_gap / (4 * (-γ))) := mul_lt_mul_of_pos_left hlt_ε (neg_pos.mpr hγ)
                    _ = c_gap / 4 := by field_simp [hγ.ne]
                have hid := weibull_drift_identity (g0 := hStar_prev) hΔ_pos hyc_nn
                  (by rw [hhStar_eq]; ring)
                let s : ℝ := y_c / (hStar - hStar_prev)
                have hs_nn : 0 ≤ s := div_nonneg hyc_nn hΔ_pos.le
                have hs_le_sa : s ≤ s_a := div_le_div_of_nonneg_right hyc_le_a hΔ_pos.le
                have hs_le1 : s ≤ 1 := hs_le_sa.trans hsa_lt1.le
                have hsp_le_sa : s ^ (1 - 1 / γ) ≤ s_a ^ (1 - 1 / γ) :=
                  Real.rpow_le_rpow hs_nn hs_le_sa (zero_lt_one.trans hexp_gt1).le
                have hsp_le_s : s ^ (1 - 1 / γ) ≤ s := by
                  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
                  · rw [← hs0, Real.zero_rpow (zero_lt_one.trans hexp_gt1).ne']
                  · simpa only [Real.rpow_one] using
                      Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 hexp_gt1.le
                have hid_ge : c_gap ≤ (-γ) * (hStar_prev + y_c) - φ y_c := by
                  rw [show φ y_c = (-γ / (1 - γ)) * y_c ^ (1 - 1 / γ) by rfl, hid]
                  have ht1 : (1 - s_a ^ (1 - 1 / γ)) * hStar_prev ≤
                      (1 - s ^ (1 - 1 / γ)) * hStar_prev :=
                    mul_le_mul_of_nonneg_right (by linarith) hhStar_prev_nn
                  have ht2 : 0 ≤ (s - s ^ (1 - 1 / γ)) * (hStar - hStar_prev) :=
                    mul_nonneg (sub_nonneg.mpr hsp_le_s) hΔ_pos.le
                  have h3 := mul_le_mul_of_nonneg_left (by linarith :
                    (1 - s_a ^ (1 - 1 / γ)) * hStar_prev ≤
                      (1 - s ^ (1 - 1 / γ)) * hStar_prev +
                        (s - s ^ (1 - 1 / γ)) * (hStar - hStar_prev))
                    (neg_pos.mpr hγ).le
                  linarith [show (-γ) * ((1 - s_a ^ (1 - 1 / γ)) * hStar_prev) = c_gap by
                    dsimp [c_gap]; ring]
                have hφ_err' := abs_lt.mp hφ_err
                linarith [(abs_lt.mp hdiff_n).1]
              obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
              exact ⟨c_gap / 4, by positivity, N, hN⟩
      have hneg : ∀ b > hStar, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, b ≤ h n → drift n ≤ -δ := by
        intro b hb
        let s_b : ℝ := (b - hStar_prev) / (hStar - hStar_prev)
        have hs_b : 1 < s_b := (one_lt_div hΔ_pos).mpr (by linarith)
        have hp_sub : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
        have hsb_pow : 1 < s_b ^ (-1 / γ) := Real.one_lt_rpow hs_b hp_sub
        let c_gap : ℝ := (-γ) * s_b * (s_b ^ (-1 / γ) - 1) * (hStar - hStar_prev)
        have hc_gap : 0 < c_gap := by
          have hng : 0 < -γ := neg_pos.mpr hγ
          have h1p : 0 < s_b ^ (-1 / γ) - 1 := sub_pos.mpr hsb_pow
          positivity
        obtain ⟨δ_uc, hδ_uc, huc_bound⟩ := huc (c_gap / 4) (by positivity)
        have h_ev : ∀ᶠ n : ℕ in atTop, b ≤ h n → drift n ≤ -(c_gap / 2) := by
          filter_upwards [hM_bd, h_le_hk, h_hk_nonneg,
            ih.eventually (Metric.ball_mem_nhds hStar_prev hδ_uc),
            hdrift_approx.eventually (Iio_mem_nhds (div_pos hc_gap (by norm_num : (0 : ℝ) < 4)))]
            with n hMn hle hk_nn hhk_ball hdiff_n hbn
          have hhk_dist : |hk n - hStar_prev| < δ_uc := by simpa [hk, Real.dist_eq] using hhk_ball
          have hdiff_nn : 0 ≤ h n - hk n := sub_nonneg.mpr hle
          have hdiff_mem : h n - hk n ∈ Set.Icc 0 B_unif := by
            refine ⟨hdiff_nn, ?_⟩
            have := (le_abs_self (h n)).trans hMn
            dsimp [B_unif, M_nn]
            linarith [le_max_left M_bd 1, hhStar_pos.le, hhStar_prev_nn]
          let y_n : ℝ := h n - hStar_prev
          have hyn_nn : 0 ≤ y_n := by dsimp [y_n]; linarith
          have hyn_mem : y_n ∈ Set.Icc 0 B_unif := by
            refine ⟨hyn_nn, ?_⟩
            have := (le_abs_self (h n)).trans hMn
            dsimp [y_n, B_unif, M_nn]
            linarith [le_max_left M_bd 1, hhStar_pos.le, hhStar_prev_nn]
          have hφ_err : |φ (h n - hk n) - φ y_n| < c_gap / 4 := by
            simpa [Real.dist_eq] using huc_bound (h n - hk n) hdiff_mem y_n hyn_mem (by
              rw [Real.dist_eq, show h n - hk n - y_n = hStar_prev - hk n by dsimp [y_n]; ring,
                abs_sub_comm]
              exact hhk_dist)
          have hid := weibull_drift_identity (g0 := hStar_prev) hΔ_pos hyn_nn
            (by rw [hhStar_eq]; ring)
          let s : ℝ := y_n / (hStar - hStar_prev)
          have hs_ge : s_b ≤ s := div_le_div_of_nonneg_right (by dsimp [y_n]; linarith) hΔ_pos.le
          have hs_pos : 0 < s := (zero_lt_one.trans hs_b).trans_le hs_ge
          have hs_ge1 : 1 ≤ s := (hs_b.trans_le hs_ge).le
          have hsp_ge1 : 1 ≤ s ^ (1 - 1 / γ) :=
            Real.one_le_rpow hs_ge1 (zero_lt_one.trans hexp_gt1).le
          have hpow_split : s ^ (1 - 1 / γ) = s * s ^ (-1 / γ) := by
            rw [← Real.rpow_one_add' hs_pos.le (by linarith : 1 + -1 / γ ≠ 0)]
            congr 1; ring
          have hs_p : s_b ^ (-1 / γ) ≤ s ^ (-1 / γ) :=
            Real.rpow_le_rpow (zero_lt_one.trans hs_b).le hs_ge hp_sub.le
          have hsub_le : s - s ^ (1 - 1 / γ) ≤ -(s_b * (s_b ^ (-1 / γ) - 1)) := by
            rw [hpow_split, show s - s * s ^ (-1 / γ) = -(s * (s ^ (-1 / γ) - 1)) by ring]
            have hmul : s_b * (s_b ^ (-1 / γ) - 1) ≤ s * (s ^ (-1 / γ) - 1) :=
              mul_le_mul hs_ge (by linarith) (sub_pos.mpr hsb_pow).le hs_pos.le
            linarith
          have hid_le : (-γ) * (hStar_prev + y_n) - φ y_n ≤ -c_gap := by
            rw [show φ y_n = (-γ / (1 - γ)) * y_n ^ (1 - 1 / γ) by rfl, hid]
            have ht1 : (1 - s ^ (1 - 1 / γ)) * hStar_prev ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hhStar_prev_nn
            have ht2 : (s - s ^ (1 - 1 / γ)) * (hStar - hStar_prev) ≤
                -(s_b * (s_b ^ (-1 / γ) - 1) * (hStar - hStar_prev)) := by
              have := mul_le_mul_of_nonneg_right hsub_le hΔ_pos.le
              linarith
            have h3 := mul_le_mul_of_nonneg_left (by linarith :
              (1 - s ^ (1 - 1 / γ)) * hStar_prev +
                (s - s ^ (1 - 1 / γ)) * (hStar - hStar_prev) ≤
                -(s_b * (s_b ^ (-1 / γ) - 1) * (hStar - hStar_prev))) (neg_pos.mpr hγ).le
            linarith [show (-γ) * (-(s_b * (s_b ^ (-1 / γ) - 1) * (hStar - hStar_prev))) =
              -c_gap by dsimp [c_gap]; ring]
          have hφ_err' := abs_lt.mp hφ_err
          have hdiff_n' := (abs_lt.mp hdiff_n).2
          have hmul_eq : (-γ) * h n = (-γ) * (hStar_prev + y_n) := by dsimp [y_n]; ring
          linarith
        obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
        exact ⟨c_gap / 2, half_pos hc_gap, N, hN⟩
      exact tendsto_of_trapped_sa_drift ⟨M_bd, hM_bd⟩ hrec hstep hpos hneg

theorem tendsto_dpValue_sub_div_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((k : ℝ) * xStar - dpValue μ n k) / (xStar - evtQuantile μ n))
      atTop (𝓝 (dpScaleSeq γ k)) := by
  cases k with
  | zero => exact absurd hk (by omega)
  | succ k =>
      obtain ⟨v, hv_pos, hv_eq, hv_diff⟩ := exists_smooth_equiv_gap_weibull μ hγ hdoa hxStar
      have h1 := tendsto_dpValue_sub_div_smooth_weibull μ h0 hγ hdoa hxStar
        hv_pos hv_eq hv_diff (k + 1)
      have hgap_pos : ∀ᶠ n : ℕ in atTop, 0 < xStar - evtQuantile μ n :=
        (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦
          sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
            (one_lt_two.trans_le (Nat.cast_le.mpr hn)))
      have hrat : Tendsto (fun n : ℕ ↦ v n / (xStar - evtQuantile μ n)) atTop (𝓝 1) :=
        (Asymptotics.isEquivalent_iff_tendsto_one (hgap_pos.mono fun _ h ↦ h.ne')).mp hv_eq.symm
      have hmul := h1.mul hrat
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hv_pos, hgap_pos] with n hvn hgn
      field_simp [hvn.ne', hgn.ne']

theorem tendsto_dpValue_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ dpValue μ n k) atTop (𝓝 ((k : ℝ) * xStar)) := by
  have h1 := tendsto_dpValue_sub_div_weibull μ h0 hγ hdoa hxStar hk
  have hgap_zero : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 (xStar - xStar)) :=
      (tendsto_const_nhds (x := xStar)).sub
        (EReal.tendsto_coe.mp (hxStar ▸ (tendsto_quantile_one_sub_inv_rightEndpoint μ).congr
          fun n ↦ by rw [evtQuantile_eq_quantile_one_sub_inv]))
    rwa [sub_self] at hlim
  have hdiff : Tendsto (fun n : ℕ ↦ (k : ℝ) * xStar - dpValue μ n k) atTop (𝓝 0) := by
    have hprod := h1.mul hgap_zero
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [(eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦
      (sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
        (one_lt_two.trans_le (Nat.cast_le.mpr hn)))).ne'] with n hgn
    exact div_mul_cancel₀ _ hgn
  have hlim : Tendsto (fun n : ℕ ↦ (k : ℝ) * xStar - ((k : ℝ) * xStar - dpValue μ n k))
      atTop (𝓝 ((k : ℝ) * xStar - 0)) := tendsto_const_nhds.sub hdiff
  rw [sub_zero] at hlim
  exact hlim.congr fun n ↦ by ring

end Papers.arxiv_2602_18756
