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

public import Papers.arxiv_2603_13159.AnnealedWindowEst

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Scaling Limit of the Annealed Degree Count

Formalizes the scaling limit of the expected degree count `𝔼[N_{k_n}]` (equation (S29) of
Supplementary Information Section I `app:firstMoments`, lines 464–512 of
`draft_short.tex`) and unified binomial–Pareto integral asymptotics
for the multi-scale model (MSM) of Catanzaro–van der Hofstad–Garlaschelli (`arXiv:2603.13159`).

## Main declarations

* `tendsto_binomial_pareto_window`: Gaussian saddle-point evaluation of the central Pareto window
  `w ∈ (w_-(n, k_n), w_+(n, k_n))` via `binomial_pmf_local_limit` and `u = (z - z_*) / √k`
  (equations (S25)–(S29)).
* `tendsto_annealedDegreeCount_scaled`: scaling limit
  `((k_n^2 / n) * annealedDegreeCount n α (k_n)) → Γ(1 - α)` whenever `k_n / √n → a > 0`
  (equation (S29)).

## Source correspondence

* Supplementary Information Section I (`app:firstMoments`), equations (S25)–(S29) in
  `draft_short.tex`.

## Formalization Notes

* In equation (S29), `draft_short.tex` retains an extraneous factor of `α` when substituting
  `dw = z^{(1 - α)/α} Γ(1 - α)^{-1/α} dz` into `α w^{-(α + 1)} dw = Γ(1 - α) z^{-2} dz`, giving
  `(k_n^2 / n) 𝔼[N_{k_n}] → Γ(1 - α)` rather than `α Γ(1 - α)`; the factor cancels in the
  ratio `barC_n(k_n)` of Theorem 1.
-/

public section

open scoped Topology
open MeasureTheory Real Set Filter ProbabilityTheory

namespace Papers.arxiv_2603_13159

/-! ### Central Window Evaluation and Annealed Degree Count Scaling Limit -/

private lemma integral_std_gaussian :
    ∫ u : ℝ, Real.exp (-(u ^ 2 / 2)) = Real.sqrt (2 * π) := by
  have heq : (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) =
      fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    ext u; congr 1; ring
  rw [heq, integral_gaussian (1 / 2 : ℝ)]
  congr 1; ring
private lemma tendsto_window_gaussian_dom {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (c_m c_k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      ‖windowIntegrand n α (k n) c_m c_k u‖ ≤
        8 * Real.Gamma (1 - α) * Real.exp (-(u ^ 2 / 16)) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat
  have hk_sqrt_gt : ∀ᶠ n : ℕ in atTop, 4 * ((c_k : ℝ) + (c_m : ℝ) + 4) < Real.sqrt (k n) :=
    (Real.tendsto_sqrt_atTop.comp hk_top).eventually (eventually_gt_atTop _)
  have hk_div_n_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) < 1 / 16 :=
    (tendsto_order.mp (tendsto_div_n_zero_of_div_sqrt_tendsto hk)).2 (1 / 16) (by norm_num)
  filter_upwards [eventually_gt_atTop c_m, hk_nat.eventually (eventually_gt_atTop c_k),
    hk_sqrt_gt, hk_div_n_small,
    (tendsto_order.mp (tendsto_windowRemRate_zero hα0 hα1 ha hk)).2 (1 / 4) (by norm_num),
    (tendsto_order.mp (tendsto_windowErrMax_zero ha hk)).2 (Real.log 2) (Real.log_pos one_lt_two),
    tendsto_window_cov_and_jac hα0 hα1 ha hk c_m c_k,
    tendsto_window_rem_and_mean hα0 hα1 ha hk c_m c_k,
    tendsto_window_gauss_sandwich hα0 hα1 ha hk c_m c_k] with
    n hn_cm hk_ck hk_sqrt hk_dn hε_lt herr_lt ⟨_, _, hjac_u⟩ hrm_u hsand_u
  have hk_pos : 0 < k n := by omega
  have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk_pos
  have hsqrt_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkR
  have hcast_m : ((n - c_m : ℕ) : ℝ) = (n : ℝ) - (c_m : ℝ) := Nat.cast_sub (by omega)
  have hcast_k : ((k n - c_k : ℕ) : ℝ) = (k n : ℝ) - (c_k : ℝ) := Nat.cast_sub (by omega)
  intro u
  by_cases hu : u ∈ Ioo (-windowL (k n)) (windowL (k n))
  · obtain ⟨hφ_gt1, hzu_lo, _⟩ := hjac_u u hu
    obtain ⟨hrem_u, hmp_lo, hmp_hi, hp_le_3kn⟩ := hrm_u u hu
    obtain ⟨_, hhi⟩ := hsand_u u hu
    have hφ_nn : 0 ≤ windowPhi n α (k n) u := zero_le_one.trans hφ_gt1.le
    have hF_nn : 0 ≤ windowIntegrand n α (k n) c_m c_k u := by
      rw [windowIntegrand_apply, Set.indicator_of_mem hu]
      have hφ'_nn : 0 ≤ windowPhiDeriv n α (k n) u := by
        rw [windowPhiDeriv_apply]
        exact mul_nonneg (by positivity) (rpow_nonneg (div_nonneg (by linarith) hG.le) _)
      have hp0 := successProb_nonneg (n := n) hα0 hφ_nn
      have hp1 := successProb_le_one (n := n) hα0 hφ_nn
      have hpmf_nn : 0 ≤ shiftedBinomPmf n α (k n) c_m c_k (windowPhi n α (k n) u) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
          (pow_nonneg (sub_nonneg.mpr hp1) _)
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg hφ'_nn (mul_nonneg hpmf_nn (paretoPDFReal_nonneg zero_le_one hα0.le _)))
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    have hexp_err : Real.exp (windowErrMax (k n)) ≤ 2 := by
      calc Real.exp (windowErrMax (k n)) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.mpr herr_lt.le
        _ = 2 := Real.exp_log zero_lt_two
    have hden_z_ge :
        (3 / 4 : ℝ) ≤ windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n) := by
      have h2 : (windowCenterZ n α (k n) + u * Real.sqrt (k n)) / (k n : ℝ) =
          windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n) := by
        rw [add_div]
        congr 1
        have hsqk : (k n : ℝ) = Real.sqrt (k n) * Real.sqrt (k n) :=
          (Real.mul_self_sqrt hkR.le).symm
        nth_rw 2 [hsqk]
        field_simp [hsqrt_pos.ne']
      rw [← h2, le_div_iff₀ hkR]
      linarith
    have hfac1 : Real.Gamma (1 - α) /
        (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2 ≤
        2 * Real.Gamma (1 - α) := by
      have hsq_ge : (9 / 16 : ℝ) ≤
          (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hden_z_ge 2
        linarith
      calc Real.Gamma (1 - α) /
            (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2
          ≤ Real.Gamma (1 - α) / (9 / 16 : ℝ) :=
            div_le_div_of_nonneg_left hG.le (by norm_num) hsq_ge
        _ ≤ 2 * Real.Gamma (1 - α) := by linarith
    set p := successProb n α (windowPhi n α (k n) u)
    set m := n - c_m
    set k' := k n - c_k
    have hp_lt_quarter : p < 1 / 4 := by linarith [hk_dn]
    have h2pimp_ge : (k n : ℝ) ≤ 2 * π * (m : ℝ) * p * (1 - p) := by
      have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
      have h1p : (3 / 4 : ℝ) ≤ 1 - p := by linarith [hp_lt_quarter]
      have hprod1 : (9 / 16 : ℝ) * (k n : ℝ) ≤ (m : ℝ) * p * (1 - p) := by
        calc (9 / 16 : ℝ) * (k n : ℝ)
            = ((3 / 4 : ℝ) * (k n : ℝ)) * (3 / 4 : ℝ) := by ring
          _ ≤ ((m : ℝ) * p) * (1 - p) :=
              mul_le_mul hmp_lo h1p (by norm_num) (by linarith [hkR, hmp_lo])
      nlinarith
    have hfac2 : Real.sqrt (k n) * (2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have hrpow_le : (2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ)) ≤
          (k n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [rpow_neg (by linarith [hkR, h2pimp_ge]), rpow_neg hkR.le]
        exact inv_anti₀ (rpow_pos_of_pos hkR _)
          (rpow_le_rpow hkR.le h2pimp_ge (by norm_num))
      calc Real.sqrt (k n) * (2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ))
          ≤ Real.sqrt (k n) * (k n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le hsqrt_pos.le
        _ = 1 := by
            rw [Real.sqrt_eq_rpow, ← rpow_add hkR]
            norm_num
    have hexp_gauss : Real.exp (-((k' : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p))) ≤
        2 * Real.exp (-(u ^ 2 / 16)) := by
      by_cases hu2 : |u| ≤ 2
      · have hu_sq : u ^ 2 ≤ 4 := by
          have := sq_le_sq.mpr (show |u| ≤ |2| by simpa using hu2)
          linarith
        have h1 : Real.exp (-((k' : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p))) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hden_pos : 0 ≤ 2 * (m : ℝ) * p * (1 - p) := by
            have h1 : 0 ≤ (m : ℝ) * p := (mul_nonneg (by norm_num) hkR.le).trans hmp_lo
            have h2 : 0 ≤ 1 - p := by linarith only [hp_lt_quarter]
            calc (0 : ℝ) ≤ (2 * ((m : ℝ) * p)) * (1 - p) :=
                  mul_nonneg (mul_nonneg zero_le_two h1) h2
              _ = 2 * (m : ℝ) * p * (1 - p) := by ring
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hden_pos
        have h2 : (1 : ℝ) ≤ 2 * Real.exp (-(u ^ 2 / 16)) := by
          have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(u ^ 2 / 16)) := by
            have hlin_ge : (1 / 2 : ℝ) ≤ 1 - u ^ 2 / 16 := by linarith [hu_sq]
            exact hlin_ge.trans (Real.one_sub_le_exp_neg (u ^ 2 / 16))
          linarith [hexp_ge]
        exact h1.trans h2
      · push Not at hu2
        have hcmp_ck : |(c_m : ℝ) * p - (c_k : ℝ)| ≤ (|u| / 4) * Real.sqrt (k n) := by
          have hp1 : p ≤ 1 := by linarith [hp_lt_quarter]
          have hcmp_nn : 0 ≤ (c_m : ℝ) * p :=
            mul_nonneg (Nat.cast_nonneg _) (successProb_nonneg (n := n) hα0 hφ_nn)
          have hcmp_le : (c_m : ℝ) * p ≤ (c_m : ℝ) :=
            mul_le_of_le_one_right (Nat.cast_nonneg _) hp1
          have h1 : |(c_m : ℝ) * p - (c_k : ℝ)| ≤ (c_k : ℝ) + (c_m : ℝ) := by
            rw [abs_le]
            exact ⟨by linarith [(Nat.cast_nonneg c_k : (0 : ℝ) ≤ c_k), hcmp_nn],
              by linarith [(Nat.cast_nonneg c_k : (0 : ℝ) ≤ c_k), hcmp_le]⟩
          have h2 : (c_k : ℝ) + (c_m : ℝ) ≤ Real.sqrt (k n) / 4 := by linarith [hk_sqrt]
          have h3 : Real.sqrt (k n) / 4 ≤ (|u| / 4) * Real.sqrt (k n) := by
            have hu_ge : (1 / 4 : ℝ) ≤ |u| / 4 := by linarith [hu2]
            calc Real.sqrt (k n) / 4 = (1 / 4 : ℝ) * Real.sqrt (k n) := by ring
              _ ≤ (|u| / 4) * Real.sqrt (k n) := mul_le_mul_of_nonneg_right hu_ge hsqrt_pos.le
          exact (h1.trans h2).trans h3
        have hrem_quarter : |(n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)| ≤
            (|u| / 4) * Real.sqrt (k n) := by
          calc _ ≤ windowRemRate n α (k n) * |u| * Real.sqrt (k n) := hrem_u
            _ ≤ (1 / 4 : ℝ) * |u| * Real.sqrt (k n) := by
                have := mul_le_mul_of_nonneg_right hε_lt.le (mul_nonneg (abs_nonneg u) hsqrt_pos.le)
                linarith
            _ = (|u| / 4) * Real.sqrt (k n) := by ring
        have hdev_ge : (|u| / 2) * Real.sqrt (k n) ≤ |(k' : ℝ) - (m : ℝ) * p| := by
          have hdecomp : -u * Real.sqrt (k n) =
              ((k' : ℝ) - (m : ℝ) * p) +
                ((n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)) -
                ((c_m : ℝ) * p - (c_k : ℝ)) := by
            rw [hcast_k, hcast_m]; ring
          have htri : |-u * Real.sqrt (k n)| ≤
              |(k' : ℝ) - (m : ℝ) * p| +
                |(n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)| +
                |(c_m : ℝ) * p - (c_k : ℝ)| := by
            rw [hdecomp]
            have hsub_le : |((k' : ℝ) - (m : ℝ) * p) +
                  ((n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)) -
                  ((c_m : ℝ) * p - (c_k : ℝ))| ≤
                |((k' : ℝ) - (m : ℝ) * p) +
                  ((n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n))| +
                |(c_m : ℝ) * p - (c_k : ℝ)| := by
              simpa using abs_sub_le _ (0 : ℝ) _
            calc _ ≤ |((k' : ℝ) - (m : ℝ) * p) +
                      ((n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n))| +
                    |(c_m : ℝ) * p - (c_k : ℝ)| := hsub_le
              _ ≤ (|(k' : ℝ) - (m : ℝ) * p| +
                      |(n : ℝ) * p - (k n : ℝ) - u * Real.sqrt (k n)|) +
                    |(c_m : ℝ) * p - (c_k : ℝ)| := by gcongr; exact abs_add_le _ _
          have habs_u : |-u * Real.sqrt (k n)| = |u| * Real.sqrt (k n) := by
            rw [abs_mul, abs_neg, abs_of_pos hsqrt_pos]
          linarith only [habs_u, htri, hrem_quarter, hcmp_ck]
        have hden_le_4k : 2 * (m : ℝ) * p * (1 - p) ≤ 4 * (k n : ℝ) := by
          have hp0 : 0 ≤ p := successProb_nonneg (n := n) hα0 hφ_nn
          have h1p_le1 : 1 - p ≤ 1 := sub_le_self 1 hp0
          have hmp_nn : 0 ≤ (m : ℝ) * p := (mul_nonneg (by norm_num) hkR.le).trans hmp_lo
          have hmp2_nn : 0 ≤ 2 * ((m : ℝ) * p) := mul_nonneg zero_le_two hmp_nn
          calc 2 * (m : ℝ) * p * (1 - p)
              = (2 * ((m : ℝ) * p)) * (1 - p) := by ring
            _ ≤ (2 * ((m : ℝ) * p)) * 1 := mul_le_mul_of_nonneg_left h1p_le1 hmp2_nn
            _ = 2 * ((m : ℝ) * p) := mul_one _
            _ ≤ 2 * ((5 / 4 : ℝ) * (k n : ℝ)) := mul_le_mul_of_nonneg_left hmp_hi zero_le_two
            _ ≤ 4 * (k n : ℝ) := by linarith only [hkR]
        have hden_pos : 0 < 2 * (m : ℝ) * p * (1 - p) := by
          have hmp_pos : 0 < (m : ℝ) * p := by linarith only [hkR, hmp_lo]
          have h1p_pos : 0 < 1 - p := by linarith only [hp_lt_quarter]
          calc (0 : ℝ) < (2 * ((m : ℝ) * p)) * (1 - p) :=
                mul_pos (mul_pos zero_lt_two hmp_pos) h1p_pos
            _ = 2 * (m : ℝ) * p * (1 - p) := by ring
        have hquot_ge : u ^ 2 / 16 ≤
            ((k' : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p)) := by
          have hsq_ge : ((|u| / 2) * Real.sqrt (k n)) ^ 2 ≤ ((k' : ℝ) - (m : ℝ) * p) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hdev_ge 2
            rwa [sq_abs] at this
          have hsq_eq : ((|u| / 2) * Real.sqrt (k n)) ^ 2 / (4 * (k n : ℝ)) = u ^ 2 / 16 := by
            rw [mul_pow, Real.sq_sqrt hkR.le, div_pow, sq_abs]
            field_simp [hkR.ne']; ring
          rw [← hsq_eq]
          calc ((|u| / 2) * Real.sqrt (k n)) ^ 2 / (4 * (k n : ℝ))
              ≤ ((k' : ℝ) - (m : ℝ) * p) ^ 2 / (4 * (k n : ℝ)) :=
                div_le_div_of_nonneg_right hsq_ge (by positivity)
            _ ≤ ((k' : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p)) :=
                div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le_4k
        have hexp1 : Real.exp (-((k' : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p))) ≤
            Real.exp (-(u ^ 2 / 16)) := by
          rw [neg_div]
          exact Real.exp_le_exp.mpr (neg_le_neg hquot_ge)
        have hexp_pos : 0 < Real.exp (-(u ^ 2 / 16)) := Real.exp_pos _
        calc Real.exp (-((k' : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p)))
            ≤ Real.exp (-(u ^ 2 / 16)) := hexp1
          _ ≤ 2 * Real.exp (-(u ^ 2 / 16)) := by linarith only [hexp_pos]
    rw [windowGaussApprox_apply] at hhi
    have h1_nn : 0 ≤ Real.Gamma (1 - α) /
        (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2 :=
      div_nonneg hG.le (sq_nonneg _)
    have h2_nn : 0 ≤ Real.sqrt (k n) * (2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg (by linarith [hkR, h2pimp_ge]) _)
    calc windowIntegrand n α (k n) c_m c_k u
        ≤ Real.exp (windowErrMax (k n)) *
            (Real.Gamma (1 - α) /
              (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2 *
              (Real.sqrt (k n) * (2 * π * (m : ℝ) * p * (1 - p)) ^ (-(1 / 2 : ℝ))) *
              Real.exp (-((k' : ℝ) - (m : ℝ) * p) ^ 2 / (2 * (m : ℝ) * p * (1 - p)))) := hhi
      _ ≤ 2 * ((2 * Real.Gamma (1 - α)) * 1 * (2 * Real.exp (-(u ^ 2 / 16)))) := by
          refine mul_le_mul hexp_err ?_
            (mul_nonneg (mul_nonneg h1_nn h2_nn) (Real.exp_pos _).le) zero_le_two
          refine mul_le_mul ?_ hexp_gauss (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg zero_le_two hG.le) zero_le_one)
          exact mul_le_mul hfac1 hfac2 h2_nn (mul_nonneg zero_le_two hG.le)
      _ = 8 * Real.Gamma (1 - α) * Real.exp (-(u ^ 2 / 16)) := by ring
  · rw [windowIntegrand_apply, Set.indicator_of_notMem hu, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hG.le) (Real.exp_pos _).le

private lemma tendsto_window_pointwise_lim {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (c_m c_k : ℕ) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ windowIntegrand n α (k n) c_m c_k u) atTop
      (𝓝 (Real.Gamma (1 - α) * ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 2))))) := by
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_nat
  have hz_lim := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
  have hL_top : Tendsto (fun n : ℕ ↦ windowL (k n)) atTop atTop := by
    simp_rw [windowL_def]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hk_top
  have hε_rem_zero := tendsto_windowRemRate_zero hα0 hα1 ha hk
  have herr_max_zero := tendsto_windowErrMax_zero ha hk
  have hrm_all := tendsto_window_rem_and_mean hα0 hα1 ha hk c_m c_k
  have hsand_all := tendsto_window_gauss_sandwich hα0 hα1 ha hk c_m c_k
  have hk_div_n_small : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) < 1 / 16 :=
    (tendsto_order.mp (tendsto_div_n_zero_of_div_sqrt_tendsto hk)).2 (1 / 16) (by norm_num)
  have hu_in : ∀ᶠ n : ℕ in atTop, u ∈ Ioo (-windowL (k n)) (windowL (k n)) := by
    filter_upwards [hL_top.eventually (eventually_gt_atTop |u|)] with n hgt
    exact abs_lt.mp hgt
  have hden_z_lim : Tendsto
      (fun n : ℕ ↦ windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n))
      atTop (𝓝 1) := by
    have hu_div : Tendsto (fun n : ℕ ↦ u / Real.sqrt (k n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hk_top)
    simpa using hz_lim.add hu_div
  have hfac1_lim : Tendsto
      (fun n : ℕ ↦ Real.Gamma (1 - α) /
        (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2)
      atTop (𝓝 (Real.Gamma (1 - α))) := by
    have hdiv : Tendsto
        (fun n : ℕ ↦ Real.Gamma (1 - α) /
          (windowCenterZ n α (k n) / (k n : ℝ) + u / Real.sqrt (k n)) ^ 2)
        atTop (𝓝 (Real.Gamma (1 - α) / 1 ^ 2)) :=
      tendsto_const_nhds.div (hden_z_lim.pow 2) (by norm_num)
    rwa [one_pow, div_one] at hdiv
  have hp_lim : Tendsto (fun n : ℕ ↦ successProb n α (windowPhi n α (k n) u)) atTop (𝓝 0) := by
    have h3kn : Tendsto (fun n : ℕ ↦ 3 * ((k n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_div_n_zero_of_div_sqrt_tendsto hk)
    refine squeeze_zero' ?_ ?_ h3kn
    · filter_upwards [eventually_gt_atTop c_m, hu_in, hrm_all] with n hn_cm hu hrm
      have hm_pos : (0 : ℝ) < (n - c_m : ℕ) := Nat.cast_pos.mpr (by omega)
      have hmp_lo := (hrm u hu).2.1
      have hmp_nn : 0 ≤ ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) := by
        linarith only [hmp_lo, (Nat.cast_nonneg (k n) : (0 : ℝ) ≤ k n)]
      exact nonneg_of_mul_nonneg_right hmp_nn hm_pos
    · filter_upwards [hu_in, hrm_all] with n hu hrm
      exact (hrm u hu).2.2.2
  have hdev_div_sqrt_lim : Tendsto
      (fun n : ℕ ↦ (((k n - c_k : ℕ) : ℝ) -
        ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u)) / Real.sqrt (k n))
      atTop (𝓝 (-u)) := by
    have hdiff0 : Tendsto
        (fun n : ℕ ↦ |(((k n - c_k : ℕ) : ℝ) -
            ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u)) /
              Real.sqrt (k n) - (-u)|)
        atTop (𝓝 0) := by
      have hdom_d : Tendsto
          (fun n : ℕ ↦ windowRemRate n α (k n) * |u| + ((c_m : ℝ) + (c_k : ℝ)) / Real.sqrt (k n))
          atTop (𝓝 0) := by
        have hd1 : Tendsto (fun n : ℕ ↦ windowRemRate n α (k n) * |u|) atTop (𝓝 0) := by
          simpa [zero_mul] using hε_rem_zero.mul tendsto_const_nhds
        have hd2 : Tendsto (fun n : ℕ ↦ ((c_m : ℝ) + (c_k : ℝ)) / Real.sqrt (k n))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hk_top)
        simpa using hd1.add hd2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hdom_d
      filter_upwards [eventually_gt_atTop c_m, hk_nat.eventually (eventually_gt_atTop c_k),
        hk_div_n_small, hu_in, hrm_all] with n hn_cm hk_ck hk_dn hu hrm
      have hk_pos : 0 < k n := Nat.zero_le c_k |>.trans_lt hk_ck
      have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk_pos
      have hsqrt_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkR
      obtain ⟨hrem_u, hmp_lo, _, hp_le⟩ := hrm u hu
      have hm_pos : (0 : ℝ) < (n - c_m : ℕ) := Nat.cast_pos.mpr (by omega)
      have hp_nn : 0 ≤ successProb n α (windowPhi n α (k n) u) :=
        nonneg_of_mul_nonneg_right (by linarith) hm_pos
      have hp_le1 : successProb n α (windowPhi n α (k n) u) ≤ 1 := by linarith [hp_le, hk_dn]
      have hcast_m : ((n - c_m : ℕ) : ℝ) = (n : ℝ) - (c_m : ℝ) := Nat.cast_sub (by omega)
      have hcast_k : ((k n - c_k : ℕ) : ℝ) = (k n : ℝ) - (c_k : ℝ) := Nat.cast_sub hk_ck.le
      have hrew : (((k n - c_k : ℕ) : ℝ) -
            ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u)) /
              Real.sqrt (k n) - (-u) =
          (-((n : ℝ) * successProb n α (windowPhi n α (k n) u) -
              (k n : ℝ) - u * Real.sqrt (k n)) +
            ((c_m : ℝ) * successProb n α (windowPhi n α (k n) u) - (c_k : ℝ))) /
              Real.sqrt (k n) := by
        rw [hcast_m, hcast_k]
        field_simp [hsqrt_pos.ne']
        ring
      rw [hrew, abs_div, abs_of_pos hsqrt_pos]
      have hcmp_ck : |(c_m : ℝ) * successProb n α (windowPhi n α (k n) u) - (c_k : ℝ)| ≤
          (c_m : ℝ) + (c_k : ℝ) := by
        have : (c_m : ℝ) * successProb n α (windowPhi n α (k n) u) ≤ (c_m : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) hp_le1
        rw [abs_le]
        exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg c_m) hp_nn],
          by linarith [this, (Nat.cast_nonneg c_k : (0 : ℝ) ≤ c_k)]⟩
      have htri : |-((n : ℝ) * successProb n α (windowPhi n α (k n) u) -
            (k n : ℝ) - u * Real.sqrt (k n)) +
          ((c_m : ℝ) * successProb n α (windowPhi n α (k n) u) - (c_k : ℝ))| ≤
          windowRemRate n α (k n) * |u| * Real.sqrt (k n) + ((c_m : ℝ) + (c_k : ℝ)) := by
        calc _ ≤ |-((n : ℝ) * successProb n α (windowPhi n α (k n) u) -
                  (k n : ℝ) - u * Real.sqrt (k n))| +
              |(c_m : ℝ) * successProb n α (windowPhi n α (k n) u) - (c_k : ℝ)| := abs_add_le _ _
          _ = |(n : ℝ) * successProb n α (windowPhi n α (k n) u) -
                (k n : ℝ) - u * Real.sqrt (k n)| +
              |(c_m : ℝ) * successProb n α (windowPhi n α (k n) u) - (c_k : ℝ)| := by rw [abs_neg]
          _ ≤ _ := add_le_add hrem_u hcmp_ck
      calc _ ≤ (windowRemRate n α (k n) * |u| * Real.sqrt (k n) +
              ((c_m : ℝ) + (c_k : ℝ))) / Real.sqrt (k n) :=
            div_le_div_of_nonneg_right htri hsqrt_pos.le
        _ = windowRemRate n α (k n) * |u| + ((c_m : ℝ) + (c_k : ℝ)) / Real.sqrt (k n) := by
            rw [add_div, mul_div_cancel_right₀ _ hsqrt_pos.ne']
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff0)
  have hvar_div_k_lim : Tendsto
      (fun n : ℕ ↦ ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) *
        (1 - successProb n α (windowPhi n α (k n) u)) / (k n : ℝ))
      atTop (𝓝 1) := by
    have hmp_div_k : Tendsto
        (fun n : ℕ ↦ ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) / (k n : ℝ))
        atTop (𝓝 1) := by
      have h1 : Tendsto
          (fun n : ℕ ↦ 1 - (c_k : ℝ) / (k n : ℝ) -
            ((((k n - c_k : ℕ) : ℝ) -
              ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u)) / Real.sqrt (k n)) *
              (1 / Real.sqrt (k n)))
          atTop (𝓝 (1 - 0 - (-u) * 0)) := by
        have hck : Tendsto (fun n : ℕ ↦ (c_k : ℝ) / (k n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hk_top
        have hinv_s : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (k n)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hk_top)
        exact (tendsto_const_nhds.sub hck).sub (hdev_div_sqrt_lim.mul hinv_s)
      simp only [sub_zero, mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hk_nat.eventually (eventually_gt_atTop c_k)] with n hk_ck
      have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr (Nat.zero_le c_k |>.trans_lt hk_ck)
      have hsqrt_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkR
      have hcast_k : ((k n - c_k : ℕ) : ℝ) = (k n : ℝ) - (c_k : ℝ) := Nat.cast_sub hk_ck.le
      have hsqk : Real.sqrt (k n) * Real.sqrt (k n) = (k n : ℝ) := Real.mul_self_sqrt hkR.le
      rw [hcast_k]
      field_simp [hkR.ne', hsqrt_pos.ne']
      rw [sq, hsqk]
      ring
    have h1_sub_p : Tendsto
        (fun n : ℕ ↦ 1 - successProb n α (windowPhi n α (k n) u)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hp_lim
    have hprod := hmp_div_k.mul h1_sub_p
    rw [mul_one] at hprod
    refine hprod.congr' (Eventually.of_forall fun n ↦ ?_)
    ring
  have hfac2_lim : Tendsto
      (fun n : ℕ ↦ Real.sqrt (k n) *
        (2 * π * ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) *
          (1 - successProb n α (windowPhi n α (k n) u))) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 ((2 * π) ^ (-(1 / 2 : ℝ)))) := by
    have hbase : Tendsto
        (fun n : ℕ ↦ 2 * π *
          (((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) *
            (1 - successProb n α (windowPhi n α (k n) u)) / (k n : ℝ)))
        atTop (𝓝 (2 * π * 1)) :=
      tendsto_const_nhds.mul hvar_div_k_lim
    rw [mul_one] at hbase
    have hrpow := (Real.continuousAt_rpow_const (2 * π) (-(1 / 2 : ℝ))
      (Or.inl (by positivity))).tendsto.comp hbase
    refine hrpow.congr' ?_
    filter_upwards [hk_nat.eventually (eventually_gt_atTop 0),
      (tendsto_order.mp hvar_div_k_lim).1 (1 / 2) (by norm_num)] with n hk0 hvar_pos
    dsimp only [Function.comp_def]
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk0
    have hvar_nn : 0 ≤ ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) *
        (1 - successProb n α (windowPhi n α (k n) u)) := by
      have := (lt_div_iff₀ hkR).mp hvar_pos
      linarith
    have hrew : 2 * π * ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) *
          (1 - successProb n α (windowPhi n α (k n) u)) =
        (k n : ℝ) * (2 * π * (((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) *
          (1 - successProb n α (windowPhi n α (k n) u)) / (k n : ℝ))) := by
      field_simp [hkR.ne']
    rw [hrew, mul_rpow hkR.le (by positivity), ← mul_assoc]
    have hcan : Real.sqrt (k n) * (k n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← rpow_add hkR]
      norm_num
    rw [hcan, one_mul]
  have hexp_lim : Tendsto
      (fun n : ℕ ↦ Real.exp (-(((k n - c_k : ℕ) : ℝ) -
          ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u)) ^ 2 /
        (2 * ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) *
          (1 - successProb n α (windowPhi n α (k n) u)))))
      atTop (𝓝 (Real.exp (-(u ^ 2 / 2)))) := by
    have harg : Tendsto
        (fun n : ℕ ↦ -((((k n - c_k : ℕ) : ℝ) -
            ((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u)) / Real.sqrt (k n)) ^ 2 /
          (2 * (((n - c_m : ℕ) : ℝ) * successProb n α (windowPhi n α (k n) u) *
            (1 - successProb n α (windowPhi n α (k n) u)) / (k n : ℝ))))
        atTop (𝓝 (-((-u) ^ 2) / (2 * 1))) :=
      ((hdev_div_sqrt_lim.pow 2).neg).div (tendsto_const_nhds.mul hvar_div_k_lim) (by norm_num)
    have htarget : -((-u) ^ 2) / (2 * 1) = -(u ^ 2 / 2) := by ring
    rw [htarget] at harg
    refine (Real.continuous_exp.tendsto _ |>.comp harg).congr' ?_
    filter_upwards [hk_nat.eventually (eventually_gt_atTop 0)] with n hk0
    dsimp only [Function.comp_def]
    congr 1
    have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk0
    have hsqrt_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hkR
    rw [div_pow, Real.sq_sqrt hkR.le]
    field_simp [hkR.ne']
  have hG_seq_lim : Tendsto (fun n : ℕ ↦ windowGaussApprox n α (k n) c_m c_k u) atTop
      (𝓝 (Real.Gamma (1 - α) * ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 2))))) := by
    have h := (hfac1_lim.mul hfac2_lim).mul hexp_lim
    simp only [windowGaussApprox_apply]
    simpa [mul_assoc] using h
  have hexp_neg_err : Tendsto (fun n : ℕ ↦ Real.exp (-windowErrMax (k n))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -windowErrMax (k n)) atTop (𝓝 0) := by
      simpa using herr_max_zero.neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  have hexp_pos_err : Tendsto (fun n : ℕ ↦ Real.exp (windowErrMax (k n))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp herr_max_zero
  have hlo_lim : Tendsto
      (fun n : ℕ ↦ Real.exp (-windowErrMax (k n)) * windowGaussApprox n α (k n) c_m c_k u)
      atTop (𝓝 (Real.Gamma (1 - α) * ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 2))))) := by
    simpa [one_mul] using hexp_neg_err.mul hG_seq_lim
  have hhi_lim : Tendsto
      (fun n : ℕ ↦ Real.exp (windowErrMax (k n)) * windowGaussApprox n α (k n) c_m c_k u)
      atTop (𝓝 (Real.Gamma (1 - α) * ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 2))))) := by
    simpa [one_mul] using hexp_pos_err.mul hG_seq_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hu_in, hsand_all] with n hu hsand
    exact (hsand u hu).1
  · filter_upwards [hu_in, hsand_all] with n hu hsand
    exact (hsand u hu).2

/-- Gaussian saddle-point evaluation of the central Pareto weight window
`(w_-(n, k_n), w_+(n, k_n))` for shifted binomial parameters `(n - c_m, k_n - c_k)`
(equations (S25)–(S29)). -/
theorem tendsto_binomial_pareto_window {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (c_m c_k : ℕ) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ 2 *
      ∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
        ((Nat.choose (n - c_m) (k n - c_k) : ℝ) * successProb n α w ^ (k n - c_k) *
          (1 - successProb n α w) ^ ((n - c_m) - (k n - c_k))) *
        paretoPDFReal 1 α w)
      atTop (𝓝 (Real.Gamma (1 - α))) := by
  have hcov_all := tendsto_window_cov_and_jac hα0 hα1 ha hk c_m c_k
  have hdom_all := tendsto_window_gaussian_dom hα0 hα1 ha hk c_m c_k
  have hdom_int : Integrable (fun u : ℝ ↦ 8 * Real.Gamma (1 - α) * Real.exp (-(u ^ 2 / 16))) := by
    have heq : (fun u : ℝ ↦ 8 * Real.Gamma (1 - α) * Real.exp (-(u ^ 2 / 16))) =
        fun u : ℝ ↦ 8 * Real.Gamma (1 - α) * Real.exp (-(1 / 16 : ℝ) * u ^ 2) := by
      ext u; congr 2; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have hdct : Tendsto (fun n : ℕ ↦ ∫ u : ℝ, windowIntegrand n α (k n) c_m c_k u) atTop
      (𝓝 (∫ u : ℝ, Real.Gamma (1 - α) *
        ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 2))))) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ 8 * Real.Gamma (1 - α) * Real.exp (-(u ^ 2 / 16)))
      (hcov_all.mono fun _ h ↦ h.2.1)
      (hdom_all.mono fun _ h ↦ ae_of_all _ h)
      hdom_int
      (ae_of_all _ fun u ↦ tendsto_window_pointwise_lim hα0 hα1 ha hk c_m c_k u)
  have hlim_eval : (∫ u : ℝ, Real.Gamma (1 - α) *
      ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / 2)))) = Real.Gamma (1 - α) := by
    rw [integral_const_mul, integral_const_mul, integral_std_gaussian,
      Real.sqrt_eq_rpow, ← rpow_add (by positivity : 0 < 2 * π)]
    norm_num
  rw [hlim_eval] at hdct
  exact hdct.congr' (hcov_all.mono fun _ h ↦ h.1.symm)

/-- Scaling limit of the expected degree count (equation (S29)): for `0 < α < 1`, `a > 0`, and
`k_n / √n → a`, `((k_n^2 / n) * annealedDegreeCount n α (k_n)) → Γ(1 - α)`.

Note (`README.md#formalization-notes`): `draft_short.tex` equation (S29) retains an extraneous
factor of `α` when
substituting `dw = z^{(1 - α)/α} Γ(1 - α)^{-1/α} dz` into `α w^{-(α + 1)} dw = Γ(1 - α) z^{-2} dz`;
the factor cancels in the ratio `barC_n(k_n)` of Theorem 1. -/
theorem tendsto_annealedDegreeCount_scaled {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ 2 / (n : ℝ)) * annealedDegreeCount n α (k n))
      atTop (𝓝 (Real.Gamma (1 - α))) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hk_nat := tendsto_nat_of_div_sqrt_tendsto ha hk
  have htail := tendsto_binomial_pareto_tail_zero hα0 hα1 ha hk 1 0 2
  have hwin := tendsto_binomial_pareto_window hα0 hα1 ha hk 1 0
  simp only [Nat.sub_zero, rpow_two] at htail hwin
  have hsum : Tendsto (fun n : ℕ ↦
      (k n : ℝ) ^ 2 *
        ((∫ w in Ioc (1 : ℝ) (windowLower n α (k n)),
            ((Nat.choose (n - 1) (k n) : ℝ) * successProb n α w ^ k n *
              (1 - successProb n α w) ^ (n - 1 - k n)) * paretoPDFReal 1 α w) +
          (∫ w in Ici (windowUpper n α (k n)),
            ((Nat.choose (n - 1) (k n) : ℝ) * successProb n α w ^ k n *
              (1 - successProb n α w) ^ (n - 1 - k n)) * paretoPDFReal 1 α w)) +
      (k n : ℝ) ^ 2 *
        (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)),
          ((Nat.choose (n - 1) (k n) : ℝ) * successProb n α w ^ k n *
            (1 - successProb n α w) ^ (n - 1 - k n)) * paretoPDFReal 1 α w))
      atTop (𝓝 (0 + Real.Gamma (1 - α))) :=
    htail.add hwin
  rw [zero_add] at hsum
  have hwl_gt_one : ∀ᶠ n : ℕ in atTop, 1 < windowLower n α (k n) := by
    have hwl_lim := tendsto_windowLower_rescaled hα0 hα1 ha hk
    have hc_pos : 0 < a ^ (1 / α) * tauConst α :=
      mul_pos (rpow_pos_of_pos ha _) (tauConst_pos hα1)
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
  have hk_lt_n : ∀ᶠ n : ℕ in atTop, k n + 1 < n := by
    have hratio : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 := tendsto_div_n_zero_of_div_sqrt_tendsto hk
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [add_div] using h1.add h2
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_order.mp hratio).2 1 zero_lt_one] with n hn hlt
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact_mod_cast (div_lt_one hnR).mp hlt
  have hk_sub_lt : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ^ windowExp < (k n : ℝ) / 2 := by
    have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hk_nat
    have hneg : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 - windowExp))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by rw [windowExp_def]; norm_num)).comp hk_top
    filter_upwards [(tendsto_order.mp hneg).2 (1 / 2) (by norm_num),
      hk_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hlt hk0
    have hmul := mul_lt_mul_of_pos_left hlt hk0
    have hpow : (k n : ℝ) * (k n : ℝ) ^ (-(1 - windowExp)) = (k n : ℝ) ^ windowExp := by
      nth_rw 1 [← rpow_one (k n : ℝ)]
      rw [← rpow_add hk0]
      congr 1; ring
    rw [hpow] at hmul
    linarith
  have hz_lim := tendsto_windowCenterZ_div_k hα0 hα1 ha hk
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1, hk_nat.eventually (eventually_gt_atTop 0),
    hwl_gt_one, hk_lt_n, hk_sub_lt,
    (tendsto_order.mp hz_lim).1 (3 / 4) (by norm_num)] with n hn1 hk0 hwl1 hkn hk_th hz_gt
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans hn1)
  have hkR : (0 : ℝ) < k n := Nat.cast_pos.mpr hk0
  have hkm_le : k n ≤ n - 1 := by omega
  have hz_ge : 3 * (k n : ℝ) / 4 < windowCenterZ n α (k n) := by
    have := (lt_div_iff₀ hkR).mp hz_gt; linarith
  have hwl_le_wu : windowLower n α (k n) ≤ windowUpper n α (k n) := by
    rw [windowLower_def, windowUpper_def]
    exact rpow_le_rpow (div_nonneg (by linarith) hG.le)
      (div_le_div_of_nonneg_right (by linarith [rpow_nonneg hkR.le windowExp]) hG.le)
      (by positivity)
  have hint_all := integrableOn_binomial_pareto_Ioi (m := n) (n := n - 1) (k := k n) hα0 hkm_le
  set f := fun w : ℝ ↦
    ((Nat.choose (n - 1) (k n) : ℝ) * successProb n α w ^ k n *
      (1 - successProb n α w) ^ (n - 1 - k n)) * paretoPDFReal 1 α w
  have hpart : (∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), f w) +
      (∫ w in Ici (windowUpper n α (k n)), f w) +
      (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), f w) =
      ∫ w in Ioi (1 : ℝ), f w := by
    have h_ioi_split : Ioc (1 : ℝ) (windowLower n α (k n)) ∪ Ioi (windowLower n α (k n)) =
        Ioi (1 : ℝ) := Ioc_union_Ioi_eq_Ioi hwl1.le
    have h_disj_a : Disjoint (Ioc (1 : ℝ) (windowLower n α (k n)))
        (Ioi (windowLower n α (k n))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.out.not_ge h1.2
    have hint_a : ∫ w in Ioi (1 : ℝ), f w =
        (∫ w in Ioc (1 : ℝ) (windowLower n α (k n)), f w) +
          ∫ w in Ioi (windowLower n α (k n)), f w := by
      rw [← h_ioi_split, setIntegral_union h_disj_a measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioi_subset_Ioi hwl1.le))]
    have hint_b : ∫ w in Ioi (windowLower n α (k n)), f w =
        (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), f w) +
          ∫ w in Ici (windowUpper n α (k n)), f w := by
      rcases hwl_le_wu.eq_or_lt with heq | hlt
      · rw [heq, Ioo_self, setIntegral_empty, zero_add, integral_Ici_eq_integral_Ioi]
      · have hu_eq : Ioo (windowLower n α (k n)) (windowUpper n α (k n)) ∪
            Ici (windowUpper n α (k n)) = Ioi (windowLower n α (k n)) :=
          Ioo_union_Ici_eq_Ioi hlt
        have hdisj_b : Disjoint (Ioo (windowLower n α (k n)) (windowUpper n α (k n)))
            (Ici (windowUpper n α (k n))) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2
        have hwu_ge1 : 1 ≤ windowUpper n α (k n) := hwl1.le.trans hwl_le_wu
        have hint_ici : IntegrableOn f (Ici (windowUpper n α (k n))) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          exact hint_all.mono_set (Ioi_subset_Ioi hwu_ge1)
        rw [← hu_eq, setIntegral_union hdisj_b measurableSet_Ici
          (hint_all.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hwl1.le)))
          hint_ici]
    rw [hint_a, hint_b]
    ring
  rw [annealedDegreeCount_def]
  change (k n : ℝ) ^ 2 * ((∫ w in Ioc 1 (windowLower n α (k n)), f w) +
      (∫ w in Ici (windowUpper n α (k n)), f w)) +
      (k n : ℝ) ^ 2 * (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), f w) =
      ((k n : ℝ) ^ 2 / (n : ℝ)) * ((n : ℝ) * ∫ w in Ioi 1, f w)
  calc (k n : ℝ) ^ 2 * ((∫ w in Ioc 1 (windowLower n α (k n)), f w) +
        (∫ w in Ici (windowUpper n α (k n)), f w)) +
        (k n : ℝ) ^ 2 * (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), f w)
      = (k n : ℝ) ^ 2 * ((∫ w in Ioc 1 (windowLower n α (k n)), f w) +
          (∫ w in Ici (windowUpper n α (k n)), f w) +
          (∫ w in Ioo (windowLower n α (k n)) (windowUpper n α (k n)), f w)) := by ring
    _ = (k n : ℝ) ^ 2 * ∫ w in Ioi 1, f w := by rw [hpart]
    _ = ((k n : ℝ) ^ 2 / (n : ℝ)) * ((n : ℝ) * ∫ w in Ioi 1, f w) := by
        field_simp [hnR.ne']

end Papers.arxiv_2603_13159

