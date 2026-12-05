module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.AnnealedWindow

/-! # Exterior Tail Vanishing for Annealed Binomial–Pareto Integrals

Proves integrability of shifted binomial–Pareto weight kernels on `(1, ∞)` and super-polynomial
vanishing of the exterior weight regions `(1, w_-(n, k_n)]` and `[w_+(n, k_n), ∞)` under any
polynomial prefactor `(k_n)^p` (equations (S22)–(S24) of Supplementary Information Section I).

## Main declarations

* `integrableOn_binomial_pareto_Ioi`: integrability of a shifted binomial probability mass function
  multiplied by `paretoPDFReal 1 α` on `(1, ∞)`.
* `tendsto_binomial_pareto_tail_zero`: super-polynomial vanishing of the exterior Pareto weight
  regions `(1, w_-(n, k_n)]` and `[w_+(n, k_n), ∞)` in scaled binomial–Pareto integrals (equations
  (S22)–(S24)).

## Source correspondence

* Supplementary Information Section I (`app:firstMoments`), equations (S22)–(S24) in
  `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped Topology
open MeasureTheory Real Set Filter ProbabilityTheory

namespace Papers.arxiv_2603_13159

private lemma tendsto_rpow_mul_exp_neg_rpow_zero {p q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x ^ p * Real.exp (-c * x ^ q)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y ^ (p / q) * Real.exp (-c * y)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ (t / c) ^ (p / q) * Real.exp (-t)) atTop (𝓝 0) := by
      have hconst : (fun t : ℝ ↦ (t / c) ^ (p / q) * Real.exp (-t)) =ᶠ[atTop]
          fun t : ℝ ↦ c ^ (-(p / q)) * (t ^ (p / q) * Real.exp (-t)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [div_eq_mul_inv, mul_rpow ht.le (inv_nonneg.mpr hc.le), inv_rpow hc.le,
          ← rpow_neg hc.le]
        ring
      have hexp0 : Tendsto (fun t : ℝ ↦ t ^ (p / q) * Real.exp (-t)) atTop (𝓝 0) := by
        simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / q) 1 zero_lt_one
      have h0 : Tendsto (fun t : ℝ ↦ c ^ (-(p / q)) * (t ^ (p / q) * Real.exp (-t)))
          atTop (𝓝 (c ^ (-(p / q)) * 0)) :=
        tendsto_const_nhds.mul hexp0
      rw [mul_zero] at h0
      exact h0.congr' (hconst.mono fun _ h ↦ h.symm)
    have hmul_c : Tendsto (fun y : ℝ ↦ c * y) atTop atTop := Tendsto.const_mul_atTop hc tendsto_id
    refine (h2.comp hmul_c).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
    dsimp only [Function.comp_def]
    rw [mul_div_cancel_left₀ y hc.ne']
    ring_nf
  refine (h1.comp (tendsto_rpow_atTop hq)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  rw [← rpow_mul hx.le, mul_div_cancel₀ _ hq.ne']

/-- Integrability of a shifted binomial probability mass function against `paretoPDFReal 1 α`
on `(1, ∞)`. -/
lemma integrableOn_binomial_pareto_Ioi {m n k : ℕ} {α : ℝ} (hα0 : 0 < α) (hkm : k ≤ n) :
    IntegrableOn
      (fun w ↦ ((Nat.choose n k : ℝ) * successProb m α w ^ k *
        (1 - successProb m α w) ^ (n - k)) * paretoPDFReal 1 α w)
      (Ioi (1 : ℝ)) := by
  have hsp := continuousOn_successProb m hα0
  have hcont_pmf : ContinuousOn
      (fun w ↦ (Nat.choose n k : ℝ) * successProb m α w ^ k *
        (1 - successProb m α w) ^ (n - k))
      (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (hsp.pow _)).mul ((continuousOn_const.sub hsp).pow _)
  have hmeas : AEStronglyMeasurable
      (fun w ↦ (Nat.choose n k : ℝ) * successProb m α w ^ k *
        (1 - successProb m α w) ^ (n - k))
      (volume.restrict (Ioi (1 : ℝ))) :=
    (hcont_pmf.mono (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_paretoPDFReal_Ioi hα0).bdd_mul (c := 1) hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun w hw ↦ ?_)
  have hw0 : 0 ≤ w := zero_le_one.trans hw.le
  have hp0 := successProb_nonneg (n := m) hα0 hw0
  have hp1 := successProb_le_one (n := m) hα0 hw0
  have hle1 : (Nat.choose n k : ℝ) * successProb m α w ^ k *
      (1 - successProb m α w) ^ (n - k) ≤ 1 := by
    simpa using binomial_pmf_tail_bound (Δ := 0) hkm hp0 hp1 le_rfl (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hle1

/-- Super-polynomial vanishing of the exterior Pareto weight regions `(1, w_-(n, k_n)]` and
`[w_+(n, k_n), ∞)` in scaled binomial–Pareto integrals (equations (S22)–(S24)). -/
theorem tendsto_binomial_pareto_tail_zero {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (c_m c_k : ℕ) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ p *
      ((∫ w in Ioc (1 : ℝ) (windowLower n α (k n)),
          ((Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
            (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k))) *
          paretoPDFReal 1 α w) +
        (∫ w in Ici (windowUpper n α (k n)),
          ((Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
            (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k))) *
          paretoPDFReal 1 α w)))
      atTop (𝓝 0) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat
  set θ := windowExp
  have hθ_val : θ = 5 / 8 := windowExp_def
  have h2θ_pos : 0 < 2 * θ - 1 := by rw [hθ_val]; norm_num
  have hdom_lim : Tendsto
      (fun n : ℕ ↦ 2 * ((k n : ℝ) ^ p *
        Real.exp (-(1 / 128 : ℝ) * (k n : ℝ) ^ (2 * θ - 1))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_mul_exp_neg_rpow_zero (p := p) (q := 2 * θ - 1) (c := 1 / 128)
        h2θ_pos (by norm_num)).comp hk_top)
  refine squeeze_zero' ?_ ?_ hdom_lim
  · filter_upwards [eventually_gt_atTop c_m] with n _
    refine mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (add_nonneg ?_ ?_)
    · refine setIntegral_nonneg measurableSet_Ioc fun w hw ↦ ?_
      have hw0 : 0 ≤ w := zero_le_one.trans hw.1.le
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
          (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
        (paretoPDFReal_nonneg zero_le_one hα0.le w)
    · refine setIntegral_nonneg measurableSet_Ici fun w _ ↦ ?_
      by_cases hw1 : 1 ≤ w
      · have hw0 : 0 ≤ w := zero_le_one.trans hw1
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (successProb_nonneg hα0 hw0) _))
            (pow_nonneg (sub_nonneg.mpr (successProb_le_one hα0 hw0)) _))
          (paretoPDFReal_nonneg zero_le_one hα0.le w)
      · have hpdf0 : paretoPDFReal 1 α w = 0 := by simp [paretoPDFReal, hw1]
        rw [hpdf0, mul_zero]
  · have hwl_lim := tendsto_windowLower_rescaled hα0 hα1 ha hk
    have hc_pos : 0 < a ^ (1 / α) * tauConst α :=
      mul_pos (rpow_pos_of_pos ha _) (tauConst_pos hα1)
    have hwl_gt_one : ∀ᶠ n : ℕ in atTop, 1 < windowLower n α (k n) := by
      have h1 : ∀ᶠ n : ℕ in atTop,
          (a ^ (1 / α) * tauConst α) / 2 < windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) :=
        (tendsto_order.mp hwl_lim).1 _ (by linarith)
      have h2 : ∀ᶠ n : ℕ in atTop,
          2 / (a ^ (1 / α) * tauConst α) < (n : ℝ) ^ (1 / (2 * α)) :=
        ((tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * α))).comp
          tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
      filter_upwards [eventually_gt_atTop 0, h1, h2] with n hn h1n h2n
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmul := mul_lt_mul'' h1n h2n (div_nonneg hc_pos.le zero_le_two)
        (div_nonneg zero_le_two hc_pos.le)
      have hcan1 : ((a ^ (1 / α) * tauConst α) / 2) * (2 / (a ^ (1 / α) * tauConst α)) = 1 :=
        (div_mul_div_cancel₀' hc_pos.ne' 2 2).trans (div_self two_ne_zero)
      have hcan2 : windowLower n α (k n) * (n : ℝ) ^ (-(1 / (2 * α))) *
          (n : ℝ) ^ (1 / (2 * α)) = windowLower n α (k n) := by
        rw [mul_assoc, ← rpow_add hnR, neg_add_cancel, rpow_zero, mul_one]
      rwa [hcan1, hcan2] at hmul
    have hz_lim := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
    have hosc_lim := tendsto_window_rem_osc_div_k_rpow hα0 hα1 ha hk
    have hosc_small : ∀ᶠ n : ℕ in atTop,
        (α / (1 - α)) * (windowUpper n α (k n) - windowLower n α (k n)) *
          (n : ℝ) * msmScale n α < (k n : ℝ) ^ θ / 4 := by
      filter_upwards [(tendsto_order.mp hosc_lim).2 (1 / 4) (by norm_num),
        hk_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hlt hk0
      have hpos : 0 < (k n : ℝ) ^ θ := rpow_pos_of_pos hk0 _
      have := (div_lt_iff₀ hpos).mp hlt
      linarith
    have hk_theta_gt : ∀ᶠ n : ℕ in atTop,
        4 * ((c_k : ℝ) + (c_m : ℝ) + 2) < (k n : ℝ) ^ θ :=
      ((tendsto_rpow_atTop (by rw [hθ_val]; norm_num : 0 < θ)).comp hk_top).eventually
        (eventually_gt_atTop _)
    have hk_sub_lt : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ^ θ < (k n : ℝ) / 2 := by
      have hneg : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 - θ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by rw [hθ_val]; norm_num)).comp hk_top
      filter_upwards [(tendsto_order.mp hneg).2 (1 / 2) (by norm_num),
        hk_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hlt hk0
      have hmul := mul_lt_mul_of_pos_left hlt hk0
      have hpow : (k n : ℝ) * (k n : ℝ) ^ (-(1 - θ)) = (k n : ℝ) ^ θ := by
        nth_rw 1 [← rpow_one (k n : ℝ)]
        rw [← rpow_add hk0]
        congr 1; ring
      rw [hpow] at hmul
      linarith
    have hk_le_n : ∀ᶠ n : ℕ in atTop, k n + c_m + 1 < n := by
      have hratio : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + (c_m : ℝ) + 1) / (n : ℝ))
          atTop (𝓝 0) := by
        have h1 := tendsto_div_n_zero_of_div_sqrt_tendsto hk
        have h2 : Tendsto (fun n : ℕ ↦ ((c_m : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [add_div, add_assoc] using h1.add h2
      filter_upwards [eventually_gt_atTop 0,
        (tendsto_order.mp hratio).2 1 zero_lt_one] with n hn hlt
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact_mod_cast (div_lt_one hnR).mp hlt
    filter_upwards [eventually_gt_atTop (c_m + 1), hk_nat.eventually (eventually_gt_atTop c_k),
      hwl_gt_one, hosc_small, hk_theta_gt, hk_sub_lt, hk_le_n,
      (tendsto_order.mp hz_lim).1 (3 / 4) (by norm_num)] with
      n hn_cm hk_ck hwl1 hosc hk_th hk_th_half hk_n hz_gt
    have hn_pos : 0 < n := by omega
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hk_pos : 0 < k n := Nat.zero_le c_k |>.trans_lt hk_ck
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk_pos
    have hk_lt_n_now : k n < n := by omega
    have hkm_le : k n - c_k ≤ n - c_m := by omega
    have hcast_m : ((n - c_m : ℕ) : ℝ) = (n : ℝ) - (c_m : ℝ) := Nat.cast_sub (by omega)
    have hcast_k : ((k n - c_k : ℕ) : ℝ) = (k n : ℝ) - (c_k : ℝ) := Nat.cast_sub hk_ck.le
    set B := Real.exp (-(1 / 128 : ℝ) * (k n : ℝ) ^ (2 * θ - 1))
    have hB_pos : 0 < B := Real.exp_pos _
    have hz_ge : 3 * (k n : ℝ) / 4 < windowCenterZ n α (k n) := by
      have := (lt_div_iff₀ hkR).mp hz_gt
      linarith
    have hwl_pos : 0 < windowLower n α (k n) := zero_lt_one.trans hwl1
    have hwu_pos : 0 < windowUpper n α (k n) := by
      rw [windowUpper_def]
      exact rpow_pos_of_pos (div_pos (by linarith [rpow_nonneg hkR.le θ]) hG) _
    have hwl_alpha : (windowLower n α (k n)) ^ α * Real.Gamma (1 - α) =
        windowCenterZ n α (k n) - (k n : ℝ) ^ θ := by
      rw [windowLower_def, ← rpow_mul (div_nonneg (by linarith) hG.le),
        one_div_mul_cancel hα0.ne', rpow_one, div_mul_cancel₀ _ hG.ne']
    have hwu_alpha : (windowUpper n α (k n)) ^ α * Real.Gamma (1 - α) =
        windowCenterZ n α (k n) + (k n : ℝ) ^ θ := by
      rw [windowUpper_def,
        ← rpow_mul (div_nonneg (by linarith [rpow_nonneg hkR.le θ]) hG.le),
        one_div_mul_cancel hα0.ne', rpow_one, div_mul_cancel₀ _ hG.ne']
    have hws_eq :
        saddleWeight n α (k n) = (windowCenterZ n α (k n) / Real.Gamma (1 - α)) ^ (1 / α) := by
      rw [windowCenterZ_def, mul_div_cancel_right₀ _ hG.ne',
        ← rpow_mul (saddleWeight_nonneg n α (k n)), mul_one_div_cancel hα0.ne', rpow_one]
    have hwl_le_ws : windowLower n α (k n) ≤ saddleWeight n α (k n) := by
      rw [hws_eq, windowLower_def]
      exact rpow_le_rpow (div_nonneg (by linarith) hG.le)
        (div_le_div_of_nonneg_right (by linarith [rpow_nonneg hkR.le θ]) hG.le) (by positivity)
    have hws_le_wu : saddleWeight n α (k n) ≤ windowUpper n α (k n) := by
      rw [hws_eq, windowUpper_def]
      exact rpow_le_rpow (div_nonneg (by linarith) hG.le)
        (div_le_div_of_nonneg_right (by linarith [rpow_nonneg hkR.le θ]) hG.le) (by positivity)
    have hwl_le_wu : windowLower n α (k n) ≤ windowUpper n α (k n) := hwl_le_ws.trans hws_le_wu
    have hn_sp_ws := mul_successProb_saddleWeight (α := α) hα0 hk_pos hk_lt_n_now
    have hn_sp_wl : (n : ℝ) * successProb n α (windowLower n α (k n)) ≤
        (k n : ℝ) - 3 * (k n : ℝ) ^ θ / 4 := by
      have hlip := abs_mul_successProb_rem_sub_le (n := n) hα0 hα1 hn_pos
        hwl_pos.le (saddleWeight_nonneg n α (k n))
      rw [hwl_alpha, hn_sp_ws, ← windowCenterZ_def] at hlip
      have hws_sub_wl : |saddleWeight n α (k n) - windowLower n α (k n)| ≤
          windowUpper n α (k n) - windowLower n α (k n) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hwl_le_ws)]
        linarith
      have hlip' : |(windowCenterZ n α (k n) - (k n : ℝ)) -
          (windowCenterZ n α (k n) - (k n : ℝ) ^ θ -
            (n : ℝ) * successProb n α (windowLower n α (k n)))| ≤ (k n : ℝ) ^ θ / 4 := by
        calc _ ≤ (α / (1 - α)) * |saddleWeight n α (k n) - windowLower n α (k n)| *
              (n : ℝ) * msmScale n α := hlip
          _ ≤ (α / (1 - α)) * (windowUpper n α (k n) - windowLower n α (k n)) *
              (n : ℝ) * msmScale n α := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hws_sub_wl (div_nonneg hα0.le (by linarith))) hnR.le)
                (msmScale_nonneg n α)
          _ ≤ (k n : ℝ) ^ θ / 4 := hosc.le
      linarith [(abs_le.mp hlip').1, (abs_le.mp hlip').2]
    have hn_sp_wu : (k n : ℝ) + 3 * (k n : ℝ) ^ θ / 4 ≤
        (n : ℝ) * successProb n α (windowUpper n α (k n)) := by
      have hlip := abs_mul_successProb_rem_sub_le (n := n) hα0 hα1 hn_pos
        (saddleWeight_nonneg n α (k n)) hwu_pos.le
      rw [hwu_alpha, hn_sp_ws, ← windowCenterZ_def] at hlip
      have hwu_sub_ws : |windowUpper n α (k n) - saddleWeight n α (k n)| ≤
          windowUpper n α (k n) - windowLower n α (k n) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hws_le_wu)]
        linarith
      have hlip' : |(windowCenterZ n α (k n) + (k n : ℝ) ^ θ -
            (n : ℝ) * successProb n α (windowUpper n α (k n))) -
          (windowCenterZ n α (k n) - (k n : ℝ))| ≤ (k n : ℝ) ^ θ / 4 := by
        calc _ ≤ (α / (1 - α)) * |windowUpper n α (k n) - saddleWeight n α (k n)| *
              (n : ℝ) * msmScale n α := hlip
          _ ≤ (α / (1 - α)) * (windowUpper n α (k n) - windowLower n α (k n)) *
              (n : ℝ) * msmScale n α := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hwu_sub_ws (div_nonneg hα0.le (by linarith))) hnR.le)
                (msmScale_nonneg n α)
          _ ≤ (k n : ℝ) ^ θ / 4 := hosc.le
      linarith [(abs_le.mp hlip').1, (abs_le.mp hlip').2]
    have hsq_pow : ((k n : ℝ) ^ θ) ^ 2 / (k n : ℝ) = (k n : ℝ) ^ (2 * θ - 1) := by
      rw [← rpow_natCast ((k n : ℝ) ^ θ) 2, ← rpow_mul hkR.le, div_eq_mul_inv,
        ← rpow_neg_one (k n : ℝ), ← rpow_add hkR]
      congr 1; push_cast; ring
    have hlow_pt : ∀ w ∈ Ioc (1 : ℝ) (windowLower n α (k n)),
        (Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
          (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k)) ≤ B := by
      intro w hw
      have hw0 : 0 ≤ w := zero_le_one.trans hw.1.le
      have hp0 := successProb_nonneg (n := n) hα0 hw0
      have hp1 := successProb_le_one (n := n) hα0 hw0
      have hmp_le : ((n - c_m : ℕ) : ℝ) * successProb n α w ≤
          (k n : ℝ) - 3 * (k n : ℝ) ^ θ / 4 := by
        calc ((n - c_m : ℕ) : ℝ) * successProb n α w
            ≤ (n : ℝ) * successProb n α w := by rw [hcast_m]; nlinarith
          _ ≤ (n : ℝ) * successProb n α (windowLower n α (k n)) :=
              mul_le_mul_of_nonneg_left (successProb_mono hα0 hw0 hw.2) hnR.le
          _ ≤ (k n : ℝ) - 3 * (k n : ℝ) ^ θ / 4 := hn_sp_wl
      set Δ := (k n : ℝ) ^ θ / 2
      have hΔ0 : 0 ≤ Δ := by positivity
      have hdiff_ge : Δ ≤ ((k n - c_k : ℕ) : ℝ) - ((n - c_m : ℕ) : ℝ) * successProb n α w := by
        rw [hcast_k]; dsimp [Δ]; linarith
      have hΔ_abs : Δ ≤ |((k n - c_k : ℕ) : ℝ) - ((n - c_m : ℕ) : ℝ) * successProb n α w| :=
        hdiff_ge.trans (le_abs_self _)
      have hbern := binomial_pmf_tail_bound hkm_le hp0 hp1 hΔ0 hΔ_abs
      refine hbern.trans (Real.exp_le_exp.mpr ?_)
      have hden_pos : 0 < ((n - c_m : ℕ) : ℝ) * successProb n α w + Δ := by
        dsimp [Δ]
        have : 0 < (k n : ℝ) ^ θ := rpow_pos_of_pos hkR _
        have : 0 ≤ ((n - c_m : ℕ) : ℝ) * successProb n α w := by positivity
        linarith
      have hden_le : ((n - c_m : ℕ) : ℝ) * successProb n α w + Δ ≤ 2 * (k n : ℝ) := by
        dsimp [Δ]; linarith [rpow_pos_of_pos hkR θ]
      have hdelta_eq : Δ ^ 2 / (8 * (2 * (k n : ℝ))) =
          (1 / 64 : ℝ) * (k n : ℝ) ^ (2 * θ - 1) := by
        dsimp [Δ]
        rw [← hsq_pow]
        ring
      have hexp_le : -(1 / 128 : ℝ) * (k n : ℝ) ^ (2 * θ - 1) ≥
          -Δ ^ 2 / (8 * (2 * (k n : ℝ))) := by
        have h1 : -Δ ^ 2 / (8 * (2 * (k n : ℝ))) = -(1 / 64 : ℝ) * (k n : ℝ) ^ (2 * θ - 1) := by
          rw [neg_div, hdelta_eq]; ring
        rw [h1]
        linarith [rpow_pos_of_pos hkR (2 * θ - 1)]
      have hden_gt : 0 < 8 * (((n - c_m : ℕ) : ℝ) * successProb n α w + Δ) := by linarith
      have hdiv_le : Δ ^ 2 / (8 * (2 * (k n : ℝ))) ≤
          Δ ^ 2 / (8 * (((n - c_m : ℕ) : ℝ) * successProb n α w + Δ)) :=
        div_le_div_of_nonneg_left (sq_nonneg Δ) hden_gt (by linarith)
      have hdiv_neg : -Δ ^ 2 / (8 * (((n - c_m : ℕ) : ℝ) * successProb n α w + Δ)) ≤
          -Δ ^ 2 / (8 * (2 * (k n : ℝ))) := by
        simpa only [neg_div] using neg_le_neg hdiv_le
      exact hdiv_neg.trans hexp_le
    have hhi_pt : ∀ w ∈ Ici (windowUpper n α (k n)),
        (Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
          (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k)) ≤ B := by
      intro w hw
      have hwu_ge1 : 1 ≤ windowUpper n α (k n) := hwl1.le.trans hwl_le_wu
      have hw0 : 0 ≤ w := zero_le_one.trans (hwu_ge1.trans hw)
      have hp0 := successProb_nonneg (n := n) hα0 hw0
      have hp1 := successProb_le_one (n := n) hα0 hw0
      have hmp_ge : (k n : ℝ) + (k n : ℝ) ^ θ / 2 ≤
          ((n - c_m : ℕ) : ℝ) * successProb n α w := by
        have hcm_sp : (c_m : ℝ) * successProb n α w ≤ (c_m : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg c_m) hp1
        have hmono_sp : (n : ℝ) * successProb n α (windowUpper n α (k n)) ≤
            (n : ℝ) * successProb n α w :=
          mul_le_mul_of_nonneg_left (successProb_mono hα0 hwu_pos.le hw) hnR.le
        rw [hcast_m, sub_mul]
        linarith
      set μ := ((n - c_m : ℕ) : ℝ) * successProb n α w
      set k' := ((k n - c_k : ℕ) : ℝ)
      set Δ := μ - k'
      have hk'_le : k' ≤ (k n : ℝ) := by
        rw [hcast_k]; linarith [(Nat.cast_nonneg c_k : (0 : ℝ) ≤ c_k)]
      have hk'_nn : 0 ≤ k' := Nat.cast_nonneg _
      have hΔ_ge : (k n : ℝ) ^ θ / 2 ≤ Δ := by dsimp [Δ]; linarith
      have hΔ0 : 0 ≤ Δ := (by positivity : (0 : ℝ) ≤ (k n : ℝ) ^ θ / 2).trans hΔ_ge
      have hΔ_abs : Δ ≤ |k' - μ| := by
        have hneg : k' - μ = -Δ := by dsimp [Δ]; ring
        rw [hneg, abs_neg, abs_of_nonneg hΔ0]
      have hbern := binomial_pmf_tail_bound hkm_le hp0 hp1 hΔ0 hΔ_abs
      refine hbern.trans (Real.exp_le_exp.mpr ?_)
      have hpow_le : (k n : ℝ) ^ (2 * θ - 1) ≤ (k n : ℝ) ^ θ :=
        rpow_le_rpow_of_exponent_le (by linarith [hk_th] : 1 ≤ (k n : ℝ))
          (by rw [hθ_val]; norm_num)
      have hratio_ge : (1 / 128 : ℝ) * (k n : ℝ) ^ (2 * θ - 1) ≤ Δ ^ 2 / (8 * (μ + Δ)) := by
        by_cases hμ2 : μ ≤ 2 * (k n : ℝ)
        · have hΔ_le : Δ ≤ 2 * (k n : ℝ) := by dsimp [Δ]; linarith
          have hden4 : 8 * (μ + Δ) ≤ 32 * (k n : ℝ) := by linarith
          have hden_pos : 0 < 8 * (μ + Δ) := by linarith
          have hsq : (1 / 128 : ℝ) * (k n : ℝ) ^ (2 * θ - 1) =
              ((k n : ℝ) ^ θ / 2) ^ 2 / (32 * (k n : ℝ)) := by
            rw [← hsq_pow]; ring
          calc (1 / 128 : ℝ) * (k n : ℝ) ^ (2 * θ - 1)
              = ((k n : ℝ) ^ θ / 2) ^ 2 / (32 * (k n : ℝ)) := hsq
            _ ≤ Δ ^ 2 / (32 * (k n : ℝ)) :=
                div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hΔ_ge 2) (by linarith)
            _ ≤ Δ ^ 2 / (8 * (μ + Δ)) :=
                div_le_div_of_nonneg_left (sq_nonneg Δ) hden_pos hden4
        · push Not at hμ2
          have hΔ_half_μ : μ / 2 ≤ Δ := by dsimp [Δ]; linarith
          have hΔ_le_μ : Δ ≤ μ := by dsimp [Δ]; linarith
          have hden_pos : 0 < 8 * (μ + Δ) := by linarith
          rw [le_div_iff₀ hden_pos]
          have ha1 : (k n : ℝ) ^ (2 * θ - 1) ≤ 2 * Δ := by linarith
          have hb1 : 8 * (μ + Δ) ≤ 16 * μ := by linarith
          have h1 : (1 / 128 : ℝ) * (k n : ℝ) ^ (2 * θ - 1) * (8 * (μ + Δ)) ≤
              (1 / 128 : ℝ) * (2 * Δ) * (16 * μ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by norm_num)) hb1
              hden_pos.le (by positivity)
          have h2 : (1 / 128 : ℝ) * (2 * Δ) * (16 * μ) ≤ Δ ^ 2 := by
            have hprod : (1 / 2 : ℝ) * μ ≤ Δ := by linarith
            have hmul : (1 / 2 : ℝ) * (Δ * μ) ≤ Δ ^ 2 := by
              calc (1 / 2 : ℝ) * (Δ * μ) = Δ * ((1 / 2 : ℝ) * μ) := by ring
                _ ≤ Δ * Δ := mul_le_mul_of_nonneg_left hprod hΔ0
                _ = Δ ^ 2 := (sq Δ).symm
            have hlin_eq : (1 / 128 : ℝ) * (2 * Δ) * (16 * μ) = (1 / 4 : ℝ) * (Δ * μ) := by ring
            have hnn_prod : 0 ≤ Δ * μ := mul_nonneg hΔ0 (by linarith)
            linarith
          linarith
      rw [neg_div]
      linarith
    have hint_all := integrableOn_binomial_pareto_Ioi (m := n) hα0 hkm_le
    have hwu_ge1 : 1 ≤ windowUpper n α (k n) := hwl1.le.trans hwl_le_wu
    have hint_pareto := integrableOn_paretoPDFReal_Ioi hα0
    have hlow_int : (∫ w in Ioc (1 : ℝ) (windowLower n α (k n)),
        ((Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
          (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k))) * paretoPDFReal 1 α w) ≤ B := by
      calc _ ≤ ∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), B * paretoPDFReal 1 α w := by
            refine setIntegral_mono_on (hint_all.mono_set Ioc_subset_Ioi_self)
              ((hint_pareto.mono_set Ioc_subset_Ioi_self).const_mul B)
              measurableSet_Ioc fun w hw ↦ ?_
            exact mul_le_mul_of_nonneg_right (hlow_pt w hw)
              (paretoPDFReal_nonneg zero_le_one hα0.le w)
        _ = B * ∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), paretoPDFReal 1 α w :=
            integral_const_mul _ _
        _ ≤ B * ∫ w in Ioi (1 : ℝ), paretoPDFReal 1 α w := by
            refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
            exact setIntegral_mono_set hint_pareto
              (ae_of_all _ fun w ↦ paretoPDFReal_nonneg zero_le_one hα0.le w)
              (Eventually.of_forall Ioc_subset_Ioi_self)
        _ = B := by rw [integral_paretoPDFReal_Ioi hα0, mul_one]
    have hhi_int : (∫ w in Ici (windowUpper n α (k n)),
        ((Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
          (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k))) * paretoPDFReal 1 α w) ≤ B := by
      rw [integral_Ici_eq_integral_Ioi]
      calc _ ≤ ∫ w in Ioi (windowUpper n α (k n)), B * paretoPDFReal 1 α w := by
            refine setIntegral_mono_on (hint_all.mono_set (Ioi_subset_Ioi hwu_ge1))
              ((hint_pareto.mono_set (Ioi_subset_Ioi hwu_ge1)).const_mul B)
              measurableSet_Ioi fun w hw ↦ ?_
            exact mul_le_mul_of_nonneg_right (hhi_pt w hw.le)
              (paretoPDFReal_nonneg zero_le_one hα0.le w)
        _ = B * ∫ w in Ioi (windowUpper n α (k n)), paretoPDFReal 1 α w :=
            integral_const_mul _ _
        _ ≤ B * ∫ w in Ioi (1 : ℝ), paretoPDFReal 1 α w := by
            refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
            exact setIntegral_mono_set hint_pareto
              (ae_of_all _ fun w ↦ paretoPDFReal_nonneg zero_le_one hα0.le w)
              (Eventually.of_forall (Ioi_subset_Ioi hwu_ge1))
        _ = B := by rw [integral_paretoPDFReal_Ioi hα0, mul_one]
    have hsum_le :
        (∫ w in Ioc (1 : ℝ) (windowLower n α (k n)),
          ((Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
            (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k))) * paretoPDFReal 1 α w) +
        (∫ w in Ici (windowUpper n α (k n)),
          ((Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
            (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k))) * paretoPDFReal 1 α w) ≤
        2 * B := by linarith
    calc (k n : ℝ) ^ p * _
        ≤ (k n : ℝ) ^ p * (2 * B) := mul_le_mul_of_nonneg_left hsum_le (rpow_nonneg hkR.le p)
      _ = 2 * ((k n : ℝ) ^ p * B) := by ring

end Papers.arxiv_2603_13159
