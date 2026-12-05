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
public import Papers.arxiv_2602_18756.ValueAsymptoticsDPWeibull
public import Papers.arxiv_2602_18756.ValueAsymptoticsGumbel

/-!
# Dynamic-Programming Value Asymptotics in the Gumbel Domain

Second-order and first-order DP value asymptotics in the Gumbel extreme-value domain of attraction
(`γ = 0`) for `arXiv:2602.18756`, completing all three extreme-value regimes for the dynamic
program without assuming CDF continuity.

## Main declarations

- `Papers.arxiv_2602_18756.tendsto_dpValue_gumbel_second_order`:
  `(dpValue μ n k - k * evtQuantile μ n) / gumbelScale μ n → -Real.log (k.factorial : ℝ)`.
- `Papers.arxiv_2602_18756.tendsto_dpValue_div_gumbel`:
  `dpValue μ n k / (k * evtQuantile μ n) → 1` (`prop:dp-value-gamma-eq-0`).
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

private theorem tendsto_dpValue_gumbel_smooth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {V aHat : ℕ → ℝ}
    (haHat_pos : ∀ᶠ n in atTop, 0 < aHat n)
    (ha_eq : (fun n : ℕ ↦ gumbelScale μ n) ~[atTop] aHat)
    (haHat_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - aHat (n - 1) / aHat n)) atTop (𝓝 0))
    (hV_sub : Tendsto (fun n : ℕ ↦ (V n - evtQuantile μ n) / aHat n) atTop (𝓝 0))
    (hV_inc : Tendsto (fun n : ℕ ↦ (n : ℝ) * (V (n + 1) - V n) / aHat n) atTop (𝓝 1))
    (hsurv : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (V n + aHat n * y))
      atTop (𝓝 (Real.exp (-y))))
    (htail : ∀ B : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (y : ℝ) ↦
        ((n : ℝ) / aHat n) * ∫ u in Set.Ioi (V n + aHat n * y), survivalFun μ u)
      (fun y ↦ Real.exp (-y)) atTop (Set.Icc (-B) B)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (dpValue μ n k - (k : ℝ) * V n) / aHat n)
      atTop (𝓝 (-Real.log (k.factorial : ℝ)))
  | 0 => by simp
  | k + 1 => by
      have hint := integrable_id_of_gumbel μ h0 hdoa
      have ih := tendsto_dpValue_gumbel_smooth μ h0 hdoa haHat_pos ha_eq haHat_diff
        hV_sub hV_inc hsurv htail k
      let z : ℕ → ℕ → ℝ := fun j n ↦ (dpValue μ n j - (j : ℝ) * V n) / aHat n
      let zStar_prev : ℝ := -Real.log (k.factorial : ℝ)
      let zStar : ℝ := -Real.log (((k + 1).factorial : ℝ))
      have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
      have ha_rat : Tendsto (fun n : ℕ ↦ aHat n / gumbelScale μ n) atTop (𝓝 1) :=
        (Asymptotics.isEquivalent_iff_tendsto_one (ha_pos.mono fun _ h ↦ h.ne')).mp ha_eq.symm
      have hU_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
        tendsto_natCast_atTop_atTop.eventually
          (isSlowlyVarying_evtQuantile_gumbel μ h0 hdoa).eventually_pos
      have haHat_div_U : Tendsto (fun n : ℕ ↦ aHat n / evtQuantile μ n) atTop (𝓝 0) := by
        have h1 := ha_rat.mul (tendsto_gumbelScale_div_evtQuantile_nat_zero μ h0 hdoa)
        rw [one_mul] at h1
        refine h1.congr' (ha_pos.mono fun n han ↦ ?_)
        field_simp [han.ne']
      have hV_div_U : Tendsto (fun n : ℕ ↦ V n / evtQuantile μ n) atTop (𝓝 1) := by
        have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add (hV_sub.mul haHat_div_U)
        rw [mul_zero, add_zero] at h1
        refine h1.congr' ((haHat_pos.and hU_pos).mono fun n ⟨haHn, hUn⟩ ↦ ?_)
        field_simp [haHn.ne', hUn.ne']; ring
      have hV_pos : ∀ᶠ n : ℕ in atTop, 0 < V n := by
        filter_upwards [hU_pos, hV_div_U.eventually (Ioi_mem_nhds zero_lt_one)] with n hUn hVn
        exact (mul_pos hVn hUn).trans_eq (div_mul_cancel₀ _ hUn.ne')
      have haHat_succ : Tendsto (fun n : ℕ ↦ (n : ℝ) * (aHat (n + 1) / aHat n - 1)) atTop (𝓝 0) :=
        Asymptotics.tendsto_mul_div_succ_sub_one_of_tendsto_mul_one_sub_div haHat_pos haHat_diff
      have haHat_rat : Tendsto (fun n : ℕ ↦ aHat n / aHat (n + 1)) atTop (𝓝 1) := by
        have h1 := (haHat_succ.div_atTop tendsto_natCast_atTop_atTop).add_const 1
        rw [zero_add] at h1
        have hrat_succ : Tendsto (fun n : ℕ ↦ aHat (n + 1) / aHat n) atTop (𝓝 1) := by
          refine h1.congr' ?_
          filter_upwards [haHat_pos, eventually_gt_atTop 0] with n _ hn0
          have hnR : (n : ℝ) ≠ 0 := by positivity
          field_simp [hnR]; ring
        have hinv := hrat_succ.inv₀ one_ne_zero
        rw [inv_one] at hinv
        exact hinv.congr fun n ↦ by rw [inv_div]
      have haHat_lin :
          Tendsto (fun n : ℕ ↦ (n : ℝ) * (aHat n / aHat (n + 1) - 1)) atTop (𝓝 0) := by
        have h1 := (haHat_succ.neg).mul haHat_rat
        rw [neg_zero, zero_mul] at h1
        refine h1.congr' ?_
        filter_upwards [haHat_pos, (tendsto_add_atTop_nat 1).eventually haHat_pos]
          with n haHn haHn1
        field_simp [haHn.ne', haHn1.ne']; ring
      have hV_inc' :
          Tendsto (fun n : ℕ ↦ (n : ℝ) * (V (n + 1) - V n) / aHat (n + 1)) atTop (𝓝 1) := by
        have h1 := hV_inc.mul haHat_rat
        rw [mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [haHat_pos, (tendsto_add_atTop_nat 1).eventually haHat_pos]
          with n haHn haHn1
        field_simp [haHn.ne', haHn1.ne']
      have hrec_eq : ∀ᶠ n : ℕ in atTop, z (k + 1) (n + 1) - z (k + 1) n =
          (aHat n / aHat (n + 1) - 1) * z (k + 1) n -
            ((k + 1 : ℕ) : ℝ) * (V (n + 1) - V n) / aHat (n + 1) +
            (aHat n / aHat (n + 1)) * (n : ℝ)⁻¹ *
              (((n : ℝ) / aHat n) *
                ∫ u in Set.Ioi (V n + aHat n * (z (k + 1) n - z k n)), survivalFun μ u) := by
        filter_upwards [haHat_pos, (tendsto_add_atTop_nat 1).eventually haHat_pos,
          eventually_gt_atTop 0] with n haHn haHn1 hn0
        have hnR : (n : ℝ) ≠ 0 := by positivity
        dsimp [z]
        rw [dpValue_rec_tailIntegral μ hint n k, dpThreshold_succ_succ]
        have harg : dpValue μ n (k + 1) - dpValue μ n k =
            V n + aHat n * ((dpValue μ n (k + 1) - ((k + 1 : ℕ) : ℝ) * V n) / aHat n -
              (dpValue μ n k - (k : ℝ) * V n) / aHat n) := by
          push_cast; field_simp [haHn.ne']; ring
        rw [harg]
        push_cast; field_simp [haHn.ne', haHn1.ne', hnR]; ring
      have hz_hi : ∀ᶠ n : ℕ in atTop, z (k + 1) n ≤ 2 := by
        have hI0 := (htail 1).tendsto_at (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
        simp only [mul_zero, add_zero, neg_zero, Real.exp_zero] at hI0
        filter_upwards [haHat_pos, hV_pos, hI0.eventually (Iio_mem_nhds one_lt_two)]
          with n haHn hVn hI0_lt
        have hdp := dpValue_le_add_mul_integral_pos_sub μ hint hVn.le n (k + 1)
        rw [expectation_pos_sub_eq_integral_survivalFun μ hint (V n)] at hdp
        have hdiv : (dpValue μ n (k + 1) - ((k + 1 : ℕ) : ℝ) * V n) / aHat n ≤
            ((n : ℝ) / aHat n) * ∫ u in Set.Ioi (V n), survivalFun μ u := by
          rw [div_le_iff₀ haHn]
          have h1 : (n : ℝ) / aHat n * (∫ u in Set.Ioi (V n), survivalFun μ u) * aHat n =
              (n : ℝ) * ∫ u in Set.Ioi (V n), survivalFun μ u := by field_simp [haHn.ne']
          linarith
        exact hdiv.trans hI0_lt.le
      have hz_lo : ∃ C_lo : ℝ, ∀ᶠ n : ℕ in atTop, C_lo ≤ z (k + 1) n := by
        let M₀ : ℝ := 2 * |zStar_prev| + 4 * ((k + 1 : ℕ) : ℝ) + 10
        have hM0_pos : 0 < M₀ := by positivity
        have hexp2 : (3 : ℝ) < Real.exp 2 := by
          have := Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)
          linarith
        have hS_m2 := hsurv (-2)
        rw [neg_neg] at hS_m2
        have haHat_rat_sub : Tendsto (fun n : ℕ ↦ aHat n / aHat (n + 1) - 1) atTop (𝓝 0) := by
          simpa only [sub_self] using haHat_rat.sub_const 1
        have h_all : ∀ᶠ n : ℕ in atTop,
            1 ≤ n ∧ 0 < aHat n ∧ 0 < aHat (n + 1) ∧ z (k + 1) n ≤ 2 ∧
            |z k n - zStar_prev| < 1 ∧
            1 / 2 < aHat n / aHat (n + 1) ∧
            |(n : ℝ) * (aHat n / aHat (n + 1) - 1)| < 1 / 4 ∧
            |aHat n / aHat (n + 1) - 1| < 1 / M₀ ∧
            (n : ℝ) * (V (n + 1) - V n) / aHat (n + 1) < 2 ∧
            2 * ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) ∧
            (3 : ℝ) < (n : ℝ) * survivalFun μ (V n + aHat n * (-2)) ∧
            z (k + 1) (n + 1) - z (k + 1) n =
              (aHat n / aHat (n + 1) - 1) * z (k + 1) n -
                ((k + 1 : ℕ) : ℝ) * (V (n + 1) - V n) / aHat (n + 1) +
                (aHat n / aHat (n + 1)) * (n : ℝ)⁻¹ *
                  (((n : ℝ) / aHat n) *
                    ∫ u in Set.Ioi (V n + aHat n * (z (k + 1) n - z k n)),
                      survivalFun μ u) := by
          filter_upwards [eventually_ge_atTop (max (2 * (k + 1) + 1) 1), haHat_pos,
            (tendsto_add_atTop_nat 1).eventually haHat_pos, hz_hi,
            ih.eventually (Metric.ball_mem_nhds zStar_prev one_pos),
            haHat_rat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
            haHat_lin.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)),
            haHat_rat_sub.eventually (Metric.ball_mem_nhds (0 : ℝ) (one_div_pos.mpr hM0_pos)),
            hV_inc'.eventually (Iio_mem_nhds one_lt_two),
            hS_m2.eventually (Ioi_mem_nhds hexp2), hrec_eq]
            with n hn_ge haHn haHn1 hzi hzk hr_lo hlin hrat hVi hS hrec_n
          have h1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
          have h2 : 2 * ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            have : 2 * (k + 1) ≤ n := by have := (le_max_left _ _).trans hn_ge; omega
            exact_mod_cast this
          have hzk' : |z k n - zStar_prev| < 1 := by simpa [z, Real.dist_eq] using hzk
          have hlin' : |(n : ℝ) * (aHat n / aHat (n + 1) - 1)| < 1 / 4 := by
            simpa [Real.dist_eq] using hlin
          have hrat' : |aHat n / aHat (n + 1) - 1| < 1 / M₀ := by
            simpa [Real.dist_eq] using hrat
          exact ⟨h1, haHn, haHn1, hzi, hzk', hr_lo, hlin', hrat', hVi, h2, hS, hrec_n⟩
        obtain ⟨N, hN⟩ := eventually_atTop.mp h_all
        let L : ℝ := min (z (k + 1) N) (-M₀ - 2)
        refine ⟨L, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_comm m N]
        induction m with
        | zero => rw [Nat.add_zero]; exact min_le_left _ _
        | succ m ihm =>
            rcases hN (N + m) (Nat.le_add_right N m) with
              ⟨hn1, haHn, haHn1, hzi, hzk, hr_lo, hlin, hrat, hVi, hk_le_n, hS_lo, hrec_n⟩
            have hnR : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast hn1
            rw [show N + (m + 1) = N + m + 1 by omega]
            rcases le_or_gt (z (k + 1) (N + m)) (-M₀) with hle | hgt
            · let y_n : ℝ := z (k + 1) (N + m) - z k (N + m)
              have hzk_abs := abs_lt.mp hzk
              have hy_le : y_n ≤ -2 := by
                have := neg_abs_le zStar_prev
                dsimp [y_n, M₀] at hle ⊢
                linarith
              have hwidth_ge : (-z (k + 1) (N + m)) / 2 ≤ -2 - y_n := by
                have := neg_abs_le zStar_prev
                dsimp [y_n, M₀] at hle ⊢
                linarith
              have hI_ge : (-2 - y_n) * aHat (N + m) *
                  survivalFun μ (V (N + m) + aHat (N + m) * (-2)) ≤
                  ∫ u in Set.Ioi (V (N + m) + aHat (N + m) * y_n), survivalFun μ u := by
                let a_pt : ℝ := V (N + m) + aHat (N + m) * y_n
                let b_pt : ℝ := V (N + m) + aHat (N + m) * (-2)
                have hab : a_pt ≤ b_pt := by dsimp [a_pt, b_pt]; nlinarith [haHn.le]
                have hint_S : IntegrableOn (survivalFun μ) (Set.Ioi a_pt) :=
                  integrableOn_survivalFun_Ioi hint _
                have h1 : ∫ _ in Set.Ioo a_pt b_pt, survivalFun μ b_pt ≤
                    ∫ u in Set.Ioo a_pt b_pt, survivalFun μ u :=
                  setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                    (hint_S.mono_set Set.Ioo_subset_Ioi_self) measurableSet_Ioo
                    fun u hu ↦ antitone_survivalFun μ hu.2.le
                have h2 : ∫ u in Set.Ioo a_pt b_pt, survivalFun μ u ≤
                    ∫ u in Set.Ioi a_pt, survivalFun μ u :=
                  setIntegral_mono_set hint_S (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
                    (Eventually.of_forall Set.Ioo_subset_Ioi_self)
                have hconst : ∫ _ in Set.Ioo a_pt b_pt, survivalFun μ b_pt =
                    (-2 - y_n) * aHat (N + m) * survivalFun μ b_pt := by
                  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
                    max_eq_left (sub_nonneg.mpr hab)]
                  dsimp [a_pt, b_pt]; ring
                linarith
              have htail_ge : (3 / 4 : ℝ) * (-z (k + 1) (N + m)) / ((N + m : ℕ) : ℝ) ≤
                  (aHat (N + m) / aHat (N + m + 1)) * ((N + m : ℕ) : ℝ)⁻¹ *
                    ((((N + m : ℕ) : ℝ) / aHat (N + m)) *
                      ∫ u in Set.Ioi (V (N + m) + aHat (N + m) * y_n), survivalFun μ u) := by
                have h1 : (aHat (N + m) / aHat (N + m + 1)) * ((N + m : ℕ) : ℝ)⁻¹ *
                      ((((N + m : ℕ) : ℝ) / aHat (N + m)) *
                        ((-2 - y_n) * aHat (N + m) *
                          survivalFun μ (V (N + m) + aHat (N + m) * (-2)))) ≤
                    (aHat (N + m) / aHat (N + m + 1)) * ((N + m : ℕ) : ℝ)⁻¹ *
                      ((((N + m : ℕ) : ℝ) / aHat (N + m)) *
                        ∫ u in Set.Ioi (V (N + m) + aHat (N + m) * y_n), survivalFun μ u) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_ge
                    (div_nonneg hnR.le haHn.le))
                    (mul_nonneg (div_pos haHn haHn1).le (inv_nonneg.mpr hnR.le))
                have h2 : (aHat (N + m) / aHat (N + m + 1)) * ((N + m : ℕ) : ℝ)⁻¹ *
                      ((((N + m : ℕ) : ℝ) / aHat (N + m)) *
                        ((-2 - y_n) * aHat (N + m) *
                          survivalFun μ (V (N + m) + aHat (N + m) * (-2)))) =
                    ((aHat (N + m) / aHat (N + m + 1)) * (-2 - y_n) *
                      (((N + m : ℕ) : ℝ) * survivalFun μ (V (N + m) + aHat (N + m) * (-2)))) /
                        ((N + m : ℕ) : ℝ) := by
                  field_simp [haHn.ne', hnR.ne']
                have hz_neg : 0 ≤ -z (k + 1) (N + m) := by dsimp [M₀] at hle; linarith
                have h3 : (3 / 4 : ℝ) * (-z (k + 1) (N + m)) ≤
                    (aHat (N + m) / aHat (N + m + 1)) * (-2 - y_n) *
                      (((N + m : ℕ) : ℝ) * survivalFun μ (V (N + m) + aHat (N + m) * (-2))) := by
                  have ha := mul_le_mul hr_lo.le hwidth_ge (by positivity) (div_pos haHn haHn1).le
                  have hb := mul_le_mul ha hS_lo.le (by norm_num) (by positivity)
                  linarith
                exact (div_le_div_of_nonneg_right h3 hnR.le).trans (h2 ▸ h1)
              have hlin_ge : -(1 / 4 : ℝ) * (-z (k + 1) (N + m)) / ((N + m : ℕ) : ℝ) ≤
                  (aHat (N + m) / aHat (N + m + 1) - 1) * z (k + 1) (N + m) := by
                have hz_neg : 0 ≤ -z (k + 1) (N + m) := by dsimp [M₀] at hle; linarith
                have hbd := (abs_lt.mp hlin).2
                have hdiv : aHat (N + m) / aHat (N + m + 1) - 1 ≤
                    (1 / 4 : ℝ) / ((N + m : ℕ) : ℝ) := (le_div_iff₀' hnR).mpr hbd.le
                have hneg := mul_le_mul_of_nonneg_right hdiv hz_neg
                rw [show (aHat (N + m) / aHat (N + m + 1) - 1) * (-z (k + 1) (N + m)) =
                    -((aHat (N + m) / aHat (N + m + 1) - 1) * z (k + 1) (N + m)) by ring,
                  show (1 / 4 : ℝ) / ((N + m : ℕ) : ℝ) * (-z (k + 1) (N + m)) =
                    (1 / 4 : ℝ) * (-z (k + 1) (N + m)) / ((N + m : ℕ) : ℝ) by ring] at hneg
                rw [show -(1 / 4 : ℝ) * (-z (k + 1) (N + m)) / ((N + m : ℕ) : ℝ) =
                  -((1 / 4 : ℝ) * (-z (k + 1) (N + m)) / ((N + m : ℕ) : ℝ)) by ring]
                linarith
              have hV_ge : -(2 * ((k + 1 : ℕ) : ℝ)) / ((N + m : ℕ) : ℝ) ≤
                  -(((k + 1 : ℕ) : ℝ) * (V (N + m + 1) - V (N + m)) / aHat (N + m + 1)) := by
                have h1 : (V (N + m + 1) - V (N + m)) / aHat (N + m + 1) ≤
                    2 / ((N + m : ℕ) : ℝ) := by
                  rw [div_le_div_iff₀ haHn1 hnR]
                  have := (div_lt_iff₀ haHn1).mp hVi
                  linarith
                have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k + 1))
                rw [mul_div_assoc', mul_div_assoc', mul_comm ((k + 1 : ℕ) : ℝ) 2] at h2
                rw [neg_div]
                exact neg_le_neg h2
              have hstep_nn : 0 ≤ z (k + 1) (N + m + 1) - z (k + 1) (N + m) := by
                rw [hrec_n]
                have hnum_nn : 0 ≤ ((1 / 2 : ℝ) * (-z (k + 1) (N + m)) -
                    2 * ((k + 1 : ℕ) : ℝ)) / ((N + m : ℕ) : ℝ) := by
                  refine div_nonneg ?_ hnR.le
                  have := abs_nonneg zStar_prev
                  have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                  dsimp [M₀] at hle; linarith
                have hcomb : ((1 / 2 : ℝ) * (-z (k + 1) (N + m)) -
                      2 * ((k + 1 : ℕ) : ℝ)) / ((N + m : ℕ) : ℝ) =
                    -(1 / 4 : ℝ) * (-z (k + 1) (N + m)) / ((N + m : ℕ) : ℝ) +
                      -(2 * ((k + 1 : ℕ) : ℝ)) / ((N + m : ℕ) : ℝ) +
                      (3 / 4 : ℝ) * (-z (k + 1) (N + m)) / ((N + m : ℕ) : ℝ) := by ring
                linarith
              exact (ihm (by omega)).trans (by linarith)
            · have hz_abs : |z (k + 1) (N + m)| ≤ M₀ := by
                have := abs_nonneg zStar_prev
                have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                rw [abs_le]; constructor <;> [linarith; (dsimp [M₀]; linarith)]
              have ht1 : -(1 : ℝ) ≤
                  (aHat (N + m) / aHat (N + m + 1) - 1) * z (k + 1) (N + m) := by
                have hmul :
                    |(aHat (N + m) / aHat (N + m + 1) - 1) * z (k + 1) (N + m)| ≤ 1 := by
                  rw [abs_mul]
                  calc |aHat (N + m) / aHat (N + m + 1) - 1| * |z (k + 1) (N + m)|
                      ≤ (1 / M₀) * M₀ := mul_le_mul hrat.le hz_abs (abs_nonneg _) (by positivity)
                    _ = 1 := div_mul_cancel₀ _ hM0_pos.ne'
                exact (abs_le.mp hmul).1
              have ht2 : -(1 : ℝ) ≤
                  -(((k + 1 : ℕ) : ℝ) * (V (N + m + 1) - V (N + m)) / aHat (N + m + 1)) := by
                have h1 : ((k + 1 : ℕ) : ℝ) * (V (N + m + 1) - V (N + m)) / aHat (N + m + 1) ≤
                    (2 * ((k + 1 : ℕ) : ℝ)) / ((N + m : ℕ) : ℝ) := by
                  have h' : (V (N + m + 1) - V (N + m)) / aHat (N + m + 1) ≤
                      2 / ((N + m : ℕ) : ℝ) := by
                    rw [div_le_div_iff₀ haHn1 hnR]
                    linarith [(div_lt_iff₀ haHn1).mp hVi]
                  calc ((k + 1 : ℕ) : ℝ) * (V (N + m + 1) - V (N + m)) / aHat (N + m + 1)
                      = ((k + 1 : ℕ) : ℝ) * ((V (N + m + 1) - V (N + m)) / aHat (N + m + 1)) := by
                        ring
                    _ ≤ ((k + 1 : ℕ) : ℝ) * (2 / ((N + m : ℕ) : ℝ)) :=
                        mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
                    _ = (2 * ((k + 1 : ℕ) : ℝ)) / ((N + m : ℕ) : ℝ) := by ring
                have h2 : (2 * ((k + 1 : ℕ) : ℝ)) / ((N + m : ℕ) : ℝ) ≤ 1 :=
                  (div_le_one hnR).mpr hk_le_n
                linarith
              have ht3 : 0 ≤ (aHat (N + m) / aHat (N + m + 1)) * ((N + m : ℕ) : ℝ)⁻¹ *
                  ((((N + m : ℕ) : ℝ) / aHat (N + m)) *
                    ∫ u in Set.Ioi (V (N + m) + aHat (N + m) * (z (k + 1) (N + m) - z k (N + m))),
                      survivalFun μ u) :=
                mul_nonneg (mul_nonneg (div_pos haHn haHn1).le (inv_nonneg.mpr hnR.le))
                  (mul_nonneg (div_nonneg hnR.le haHn.le)
                    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ survivalFun_nonneg μ _))
              have hstep_ge : -(2 : ℝ) ≤ z (k + 1) (N + m + 1) - z (k + 1) (N + m) := by
                rw [hrec_n]
                linarith
              have : -M₀ - 2 ≤ z (k + 1) (N + m + 1) := by linarith
              exact (min_le_right (z (k + 1) N) (-M₀ - 2)).trans this
      obtain ⟨C_lo, hC_lo⟩ := hz_lo
      let M : ℝ := max (-C_lo) 2 + 1
      have hM_pos : 0 < M := by positivity
      have hM_bd : ∀ᶠ n : ℕ in atTop, |z (k + 1) n| ≤ M := by
        filter_upwards [hC_lo, hz_hi] with n hlo hhi
        rw [abs_le]
        constructor <;> [linarith [le_max_left (-C_lo) 2]; linarith [le_max_right (-C_lo) 2]]
      let drift : ℕ → ℝ := fun n ↦ (n : ℝ) * (z (k + 1) (n + 1) - z (k + 1) n)
      have hrec : ∀ᶠ n in atTop, z (k + 1) (n + 1) - z (k + 1) n = (1 / (n : ℝ)) * drift n :=
        (eventually_gt_atTop 0).mono fun n hn ↦ by
          have hnR : (n : ℝ) ≠ 0 := by positivity
          dsimp [drift]; field_simp [hnR]
      let B_unif : ℝ := M + |zStar_prev| + |zStar| + 2
      have hB_unif : 0 ≤ B_unif := by positivity
      have hstep : Tendsto (fun n : ℕ ↦ z (k + 1) (n + 1) - z (k + 1) n) atTop (𝓝 0) := by
        have h1 :
            Tendsto (fun n : ℕ ↦ (aHat n / aHat (n + 1) - 1) * z (k + 1) n) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (g := fun n : ℕ ↦ |aHat n / aHat (n + 1) - 1| * M)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hM_bd.mono fun n hMn ↦ ?_) ?_)
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left hMn (abs_nonneg _)
          · simpa using ((haHat_rat.sub_const 1).abs.mul_const M)
        have h2 : Tendsto (fun n : ℕ ↦
            ((k + 1 : ℕ) : ℝ) * (V (n + 1) - V n) / aHat (n + 1)) atTop (𝓝 0) := by
          have hprod := (hV_inc'.const_mul ((k + 1 : ℕ) : ℝ)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          simpa only [Function.comp_apply, mul_zero] using
            hprod.congr' ((eventually_gt_atTop 0).mono fun n hn0 ↦ by
              have hnR : (n : ℝ) ≠ 0 := by positivity
              dsimp only [Function.comp_apply]
              field_simp [hnR])
        have hI_B := (htail B_unif).tendsto_at
          (by constructor <;> linarith : -B_unif ∈ Set.Icc (-B_unif) B_unif)
        have h3 : Tendsto (fun n : ℕ ↦
            (aHat n / aHat (n + 1)) * (n : ℝ)⁻¹ *
              (((n : ℝ) / aHat n) *
                ∫ u in Set.Ioi (V n + aHat n * (z (k + 1) n - z k n)), survivalFun μ u))
            atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (g := fun n : ℕ ↦ (aHat n / aHat (n + 1)) * (n : ℝ)⁻¹ *
              (((n : ℝ) / aHat n) *
                ∫ u in Set.Ioi (V n + aHat n * (-B_unif)), survivalFun μ u))
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
          · filter_upwards [haHat_pos, (tendsto_add_atTop_nat 1).eventually haHat_pos,
              hM_bd, ih.eventually (Metric.ball_mem_nhds zStar_prev one_pos)]
              with n haHn haHn1 hMn hzk
            have hzk' : |z k n - zStar_prev| < 1 := by simpa [z, Real.dist_eq] using hzk
            have hlo_diff : -B_unif ≤ z (k + 1) n - z k n := by
              have := (abs_le.mp hMn).1
              have := (abs_lt.mp hzk').2
              have := le_abs_self zStar_prev
              have := abs_nonneg zStar
              dsimp [B_unif]; linarith
            have harg_ge : V n + aHat n * (-B_unif) ≤ V n + aHat n * (z (k + 1) n - z k n) := by
              nlinarith [haHn.le]
            have hI_nn : 0 ≤ ((n : ℝ) / aHat n) *
                ∫ u in Set.Ioi (V n + aHat n * (z (k + 1) n - z k n)), survivalFun μ u :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg n) haHn.le)
                (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ survivalFun_nonneg μ _)
            have hI_le : ((n : ℝ) / aHat n) *
                  ∫ u in Set.Ioi (V n + aHat n * (z (k + 1) n - z k n)), survivalFun μ u ≤
                ((n : ℝ) / aHat n) *
                  ∫ u in Set.Ioi (V n + aHat n * (-B_unif)), survivalFun μ u :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set (integrableOn_survivalFun_Ioi hint _)
                  (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
                  (Eventually.of_forall (Set.Ioi_subset_Ioi harg_ge)))
                (div_nonneg (Nat.cast_nonneg n) haHn.le)
            have hcoeff_nn : 0 ≤ (aHat n / aHat (n + 1)) * (n : ℝ)⁻¹ :=
              mul_nonneg (div_pos haHn haHn1).le (inv_nonneg.mpr (Nat.cast_nonneg n))
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoeff_nn hI_nn)]
            exact mul_le_mul_of_nonneg_left hI_le hcoeff_nn
          · have hprod := (haHat_rat.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul hI_B
            simpa only [Function.comp_apply, mul_zero, zero_mul] using hprod
        have hcomb := (h1.sub h2).add h3
        rw [sub_zero, add_zero] at hcomb
        exact hcomb.congr' (hrec_eq.mono fun _ h ↦ h.symm)
      have hdrift_eq : ∀ᶠ n : ℕ in atTop, drift n =
          ((n : ℝ) * (aHat n / aHat (n + 1) - 1)) * z (k + 1) n -
            ((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (V (n + 1) - V n) / aHat (n + 1)) +
            (aHat n / aHat (n + 1)) *
              (((n : ℝ) / aHat n) *
                ∫ u in Set.Ioi (V n + aHat n * (z (k + 1) n - z k n)), survivalFun μ u) := by
        filter_upwards [hrec_eq, eventually_gt_atTop 0] with n hrec_n hn0
        have hnR : (n : ℝ) ≠ 0 := by positivity
        dsimp [drift]
        rw [hrec_n]
        field_simp [hnR]
      have hunif := Metric.tendstoUniformlyOn_iff.mp (htail B_unif)
      have hdrift_approx : Tendsto (fun n : ℕ ↦
          |drift n - (Real.exp (-(z (k + 1) n - z k n)) - ((k + 1 : ℕ) : ℝ))|)
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε₀ hε₀
        let ε : ℝ := min ε₀ 4
        have hε : 0 < ε := lt_min hε₀ (by norm_num)
        let M_exp : ℝ := Real.exp B_unif + 2
        have hMexp_pos : 0 < M_exp := by positivity
        rw [← eventually_atTop]
        filter_upwards [hdrift_eq, haHat_pos, hM_bd,
          ih.eventually (Metric.ball_mem_nhds zStar_prev one_pos),
          hunif (ε / 5) (by positivity),
          haHat_lin.eventually (Metric.ball_mem_nhds (0 : ℝ)
            (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 5)) hM_pos)),
          hV_inc'.eventually (Metric.ball_mem_nhds (1 : ℝ)
            (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 5))
              (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)))),
          haHat_rat.eventually (Metric.ball_mem_nhds (1 : ℝ)
            (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 5)) hMexp_pos))]
          with n hdr_n haHn hMn hzk hunif_n hlin_n hV_n hrat_n
        have hzk' : |z k n - zStar_prev| < 1 := by simpa [z, Real.dist_eq] using hzk
        have hdiff_mem : z (k + 1) n - z k n ∈ Set.Icc (-B_unif) B_unif := by
          have := abs_le.mp hMn
          have := abs_lt.mp hzk'
          have := neg_abs_le zStar_prev
          have := le_abs_self zStar_prev
          have := abs_nonneg zStar
          dsimp [B_unif]
          constructor <;> linarith
        let T_n : ℝ := ((n : ℝ) / aHat n) *
          ∫ u in Set.Ioi (V n + aHat n * (z (k + 1) n - z k n)), survivalFun μ u
        have hTn_err : |T_n - Real.exp (-(z (k + 1) n - z k n))| < ε / 5 := by
          have h1 := hunif_n (z (k + 1) n - z k n) hdiff_mem
          rw [Real.dist_eq, abs_sub_comm] at h1
          exact h1
        have hTn_bd : |T_n| ≤ M_exp := by
          have hTn_nn : 0 ≤ T_n := mul_nonneg (div_nonneg (Nat.cast_nonneg n) haHn.le)
            (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ survivalFun_nonneg μ _)
          have hexp_le : Real.exp (-(z (k + 1) n - z k n)) ≤ Real.exp B_unif :=
            Real.exp_le_exp.mpr (by linarith [hdiff_mem.1])
          rw [abs_of_nonneg hTn_nn]
          have := (abs_lt.mp hTn_err).2
          have hε5 : ε / 5 ≤ 1 := by linarith [min_le_right ε₀ 4]
          dsimp [M_exp]; linarith
        have ht1 : |((n : ℝ) * (aHat n / aHat (n + 1) - 1)) * z (k + 1) n| < ε / 5 := by
          rw [Real.dist_eq, sub_zero] at hlin_n
          rw [abs_mul]
          calc |(n : ℝ) * (aHat n / aHat (n + 1) - 1)| * |z (k + 1) n|
              ≤ |(n : ℝ) * (aHat n / aHat (n + 1) - 1)| * M :=
                mul_le_mul_of_nonneg_left hMn (abs_nonneg _)
            _ < (ε / 5 / M) * M := mul_lt_mul_of_pos_right hlin_n hM_pos
            _ = ε / 5 := div_mul_cancel₀ _ hM_pos.ne'
        have ht2 : |((k + 1 : ℕ) : ℝ) *
            ((n : ℝ) * (V (n + 1) - V n) / aHat (n + 1) - 1)| < ε / 5 := by
          rw [Real.dist_eq] at hV_n
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (k + 1))]
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          calc ((k + 1 : ℕ) : ℝ) * |(n : ℝ) * (V (n + 1) - V n) / aHat (n + 1) - 1|
              < ((k + 1 : ℕ) : ℝ) * (ε / 5 / ((k + 1 : ℕ) : ℝ)) :=
                mul_lt_mul_of_pos_left hV_n hk1_pos
            _ = ε / 5 := mul_div_cancel₀ _ hk1_pos.ne'
        have ht3 : |(aHat n / aHat (n + 1) - 1) * T_n| < ε / 5 := by
          rw [Real.dist_eq] at hrat_n
          rw [abs_mul]
          calc |aHat n / aHat (n + 1) - 1| * |T_n|
              ≤ |aHat n / aHat (n + 1) - 1| * M_exp :=
                mul_le_mul_of_nonneg_left hTn_bd (abs_nonneg _)
            _ < (ε / 5 / M_exp) * M_exp := mul_lt_mul_of_pos_right hrat_n hMexp_pos
            _ = ε / 5 := div_mul_cancel₀ _ hMexp_pos.ne'
        have hdecomp : drift n - (Real.exp (-(z (k + 1) n - z k n)) - ((k + 1 : ℕ) : ℝ)) =
            ((n : ℝ) * (aHat n / aHat (n + 1) - 1)) * z (k + 1) n -
              ((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (V (n + 1) - V n) / aHat (n + 1) - 1) +
              (aHat n / aHat (n + 1) - 1) * T_n +
              (T_n - Real.exp (-(z (k + 1) n - z k n))) := by
          rw [hdr_n]; dsimp [T_n]; ring
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _), hdecomp]
        have htri1 := abs_add_le
          (((n : ℝ) * (aHat n / aHat (n + 1) - 1)) * z (k + 1) n -
            ((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (V (n + 1) - V n) / aHat (n + 1) - 1) +
            (aHat n / aHat (n + 1) - 1) * T_n)
          (T_n - Real.exp (-(z (k + 1) n - z k n)))
        have htri2 := abs_add_le
          (((n : ℝ) * (aHat n / aHat (n + 1) - 1)) * z (k + 1) n -
            ((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (V (n + 1) - V n) / aHat (n + 1) - 1))
          ((aHat n / aHat (n + 1) - 1) * T_n)
        have htri3 := abs_sub
          (((n : ℝ) * (aHat n / aHat (n + 1) - 1)) * z (k + 1) n)
          (((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (V (n + 1) - V n) / aHat (n + 1) - 1))
        have hε_le : ε ≤ ε₀ := min_le_left _ _
        linarith
      have hz_diff_eq : zStar - zStar_prev = -Real.log ((k + 1 : ℕ) : ℝ) := by
        dsimp [zStar, zStar_prev]
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
          (by positivity : (k.factorial : ℝ) ≠ 0)]
        ring
      have hpos : ∀ a < zStar, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, z (k + 1) n ≤ a → δ ≤ drift n := by
        intro a ha
        let δ_a : ℝ := zStar - a
        have hδ_a : 0 < δ_a := sub_pos.mpr ha
        let c_gap : ℝ := ((k + 1 : ℕ) : ℝ) * (Real.exp (δ_a / 2) - 1)
        have hc_gap : 0 < c_gap :=
          mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hδ_a)))
        have h_ev : ∀ᶠ n : ℕ in atTop, z (k + 1) n ≤ a → c_gap / 2 ≤ drift n := by
          filter_upwards [ih.eventually (Metric.ball_mem_nhds zStar_prev (half_pos hδ_a)),
            hdrift_approx.eventually (Iio_mem_nhds (half_pos hc_gap))]
            with n hzk hdiff_n hza
          have hzk' : |z k n - zStar_prev| < δ_a / 2 := by simpa [z, Real.dist_eq] using hzk
          have harg_ge : Real.log ((k + 1 : ℕ) : ℝ) + δ_a / 2 ≤ -(z (k + 1) n - z k n) := by
            have := (abs_lt.mp hzk').1
            linarith [hz_diff_eq]
          have hexp_ge : c_gap ≤ Real.exp (-(z (k + 1) n - z k n)) - ((k + 1 : ℕ) : ℝ) := by
            have h1 := Real.exp_le_exp.mpr harg_ge
            rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))] at h1
            dsimp [c_gap]; linarith
          linarith [(abs_lt.mp hdiff_n).1]
        obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
        exact ⟨c_gap / 2, half_pos hc_gap, N, hN⟩
      have hneg : ∀ b > zStar, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, b ≤ z (k + 1) n → drift n ≤ -δ := by
        intro b hb
        let δ_b : ℝ := b - zStar
        have hδ_b : 0 < δ_b := sub_pos.mpr hb
        let c_gap : ℝ := ((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-(δ_b / 2)))
        have hc_gap : 0 < c_gap :=
          mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
        have h_ev : ∀ᶠ n : ℕ in atTop, b ≤ z (k + 1) n → drift n ≤ -(c_gap / 2) := by
          filter_upwards [ih.eventually (Metric.ball_mem_nhds zStar_prev (half_pos hδ_b)),
            hdrift_approx.eventually (Iio_mem_nhds (half_pos hc_gap))]
            with n hzk hdiff_n hzb
          have hzk' : |z k n - zStar_prev| < δ_b / 2 := by simpa [z, Real.dist_eq] using hzk
          have harg_le : -(z (k + 1) n - z k n) ≤ Real.log ((k + 1 : ℕ) : ℝ) - δ_b / 2 := by
            have := (abs_lt.mp hzk').2
            linarith [hz_diff_eq]
          have hexp_le : Real.exp (-(z (k + 1) n - z k n)) - ((k + 1 : ℕ) : ℝ) ≤ -c_gap := by
            have h1 := Real.exp_le_exp.mpr harg_le
            rw [sub_eq_add_neg (Real.log _), Real.exp_add,
              Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))] at h1
            dsimp [c_gap]; linarith
          linarith [(abs_lt.mp hdiff_n).2]
        obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
        exact ⟨c_gap / 2, half_pos hc_gap, N, hN⟩
      exact tendsto_of_trapped_sa_drift ⟨M, hM_bd⟩ hrec hstep hpos hneg

theorem tendsto_dpValue_gumbel_second_order (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (dpValue μ n k - (k : ℝ) * evtQuantile μ n) / gumbelScale μ n)
      atTop (𝓝 (-Real.log (k.factorial : ℝ))) := by
  obtain ⟨V, aHat, haHat_pos, ha_eq, haHat_diff, hV_sub, hV_inc, hsurv, htail⟩ :=
    exists_smooth_gumbel_pair μ hdoa
  have h1 := tendsto_dpValue_gumbel_smooth μ h0 hdoa haHat_pos ha_eq haHat_diff
    hV_sub hV_inc hsurv htail k
  have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
  have ha_rat : Tendsto (fun n : ℕ ↦ aHat n / gumbelScale μ n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (ha_pos.mono fun _ h ↦ h.ne')).mp ha_eq.symm
  have hprod := ha_rat.mul (h1.add (hV_sub.const_mul (k : ℝ)))
  rw [mul_zero, add_zero, one_mul] at hprod
  refine hprod.congr' ((ha_pos.and haHat_pos).mono fun n ⟨han, haHn⟩ ↦ ?_)
  field_simp [han.ne', haHn.ne']
  ring

theorem tendsto_dpValue_div_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ dpValue μ n k / ((k : ℝ) * evtQuantile μ n)) atTop (𝓝 1) := by
  have h2 := tendsto_dpValue_gumbel_second_order μ h0 hdoa k
  have ha_U := tendsto_gumbelScale_div_evtQuantile_nat_zero μ h0 hdoa
  have hU_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
    tendsto_natCast_atTop_atTop.eventually
      (isSlowlyVarying_evtQuantile_gumbel μ h0 hdoa).eventually_pos
  have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.add ((h2.mul ha_U).div_const (k : ℝ))
  rw [mul_zero, zero_div, add_zero] at hlim
  refine hlim.congr' ((hU_pos.and ha_pos).mono fun n ⟨hUn, han⟩ ↦ ?_)
  field_simp [hUn.ne', han.ne', hk0]
  ring

end Papers.arxiv_2602_18756
