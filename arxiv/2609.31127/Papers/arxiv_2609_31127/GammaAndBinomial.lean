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

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2609_31127.Defs

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import PaperLib.Probability.Concentration.ChernoffKL
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Gamma Cramér Bounds, Conditioning, Intermediate Order Statistics, and Binomial Lower Bound

Analytic rate-function API and Gamma, binomial, intermediate order-statistic, and conditioning
lemmas from Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart, *Large and Moderate Deviations
for Conservative Tail-Index Estimation* (`arXiv:2609.31127`).

## Main declarations

* `continuousOn_rateFun`, `hasDerivAt_rateFun`, `rateFun_strictMonoOn_Ico`,
  `rateFun_strictAntiOn_Iic`, `rateFun_neg_strictMonoOn_Ici`, `rateFun_neg_le_self`,
  `rateFun_sq_div_two_le`, `rateFun_neg_ge_div_of_nonneg`, `abs_rateFun_sub_sq_div_two_le`,
  `tendsto_rateFun_div_sq`, `tendsto_rateFun_neg_div_sq`, `tendsto_rateFun_div_of_tendsto`,
  `tendsto_rateFun_neg_div_of_tendsto`.
* `gammaMeasure_real_ge_le`, `gammaMeasure_real_gt_le`, `gammaMeasure_real_le_le`,
  `gammaMeasure_real_lt_le`, `measureReal_sum_pi_expMeasure_ge_le`,
  `measureReal_sum_pi_expMeasure_gt_le`, `measureReal_sum_pi_expMeasure_le_le`,
  `measureReal_sum_pi_expMeasure_lt_le`, `tendsto_inv_mul_log_gammaMeasure_ge`,
  `tendsto_inv_mul_log_gammaMeasure_gt`, `tendsto_inv_mul_log_gammaMeasure_le`,
  `tendsto_inv_mul_log_gammaMeasure_lt` (`\label{lem:gamma-cramer}`).
* `tendsto_inv_mul_sq_log_gammaMeasure_ge`, `tendsto_inv_mul_sq_log_gammaMeasure_gt`,
  `tendsto_inv_mul_sq_log_gammaMeasure_le`, `tendsto_inv_mul_sq_log_gammaMeasure_lt`
  (`\label{cor:gamma-cramer-md}`).
* `measureReal_decOrderStatFin_lt_le_exp_neg_mul_binaryKLDiv`,
  `tendsto_mul_binaryKLDiv_intermediate`, `intermediate_exp_orderStat_ld_of_eventually_le`,
  `intermediate_exp_orderStat_ld`, `intermediate_exp_orderStat_ld_real`,
  `exists_eta_intermediate_exp_orderStat_ld`, `intermediate_exp_orderStat_ld_of_littleO`
  (`\label{lem:intermediate-ld}`).
* `tendsto_measure_one_of_compl_ld`, `limsup_log_div_le_neg_one_of_cond`,
  `liminf_log_div_ge_neg_one_of_cond`, `liminf_neg_log_div_ge_one_of_cond`,
  `limsup_neg_log_div_le_one_of_cond`, `tendsto_neg_log_div_of_cond` (`\label{cor:conditioning}`).
* `binomial_real_singleton_ge_exp_neg_binaryKLDiv` (`\label{lem:bin-lower}`).

## Source correspondence

`body.tex` (`\label{lem:intermediate-ld}`,
`\label{cor:conditioning}`, `\label{lem:gamma-cramer}`, `\label{cor:gamma-cramer-md}`) and
`appendix.tex` (`\label{lem:bin-lower}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2609_31127

/-! ### 1. Calculus and Asymptotic API for `rateFun` -/

lemma continuousOn_rateFun : ContinuousOn rateFun (Set.Iio 1) := by
  rw [show rateFun = fun θ : ℝ ↦ -θ - Real.log (1 - θ) from funext rateFun_def]
  exact continuous_neg.continuousOn.sub
    ((continuous_const.sub continuous_id).continuousOn.log fun _ hθ ↦ (sub_pos.mpr hθ).ne')

lemma hasDerivAt_rateFun {θ : ℝ} (hθ : θ < 1) : HasDerivAt rateFun (θ / (1 - θ)) θ := by
  rw [show rateFun = fun t : ℝ ↦ -t - Real.log (1 - t) from funext rateFun_def]
  have h1 : (1 - θ : ℝ) ≠ 0 := (sub_pos.mpr hθ).ne'
  have hm : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := by
    simpa using (hasDerivAt_id θ).const_sub 1
  have hsub := (hasDerivAt_id θ).neg.sub (hm.log h1)
  have hid : -1 - -1 / (1 - θ) = θ / (1 - θ) := by field_simp [h1]; ring
  rwa [hid] at hsub

lemma rateFun_strictMonoOn_Ico : StrictMonoOn rateFun (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    (continuousOn_rateFun.mono Set.Ico_subset_Iio_self) fun θ hθ ↦ ?_
  rw [interior_Ico] at hθ; rw [(hasDerivAt_rateFun hθ.2).deriv]
  exact div_pos hθ.1 (sub_pos.mpr hθ.2)

lemma rateFun_strictAntiOn_Iic : StrictAntiOn rateFun (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0)
    (continuousOn_rateFun.mono (Set.Iic_subset_Iio.mpr zero_lt_one)) fun θ hθ ↦ ?_
  rw [interior_Iic] at hθ; have hθ1 : θ < 1 := lt_trans hθ zero_lt_one
  rw [(hasDerivAt_rateFun hθ1).deriv]; exact div_neg_of_neg_of_pos hθ (sub_pos.mpr hθ1)

lemma rateFun_neg_strictMonoOn_Ici : StrictMonoOn (fun θ ↦ rateFun (-θ)) (Set.Ici 0) :=
  fun _ ha _ hb hab ↦ rateFun_strictAntiOn_Iic (neg_nonpos.mpr hb) (neg_nonpos.mpr ha)
    (neg_lt_neg hab)

private lemma nonneg_on_Icc_of_deriv_nonneg {g g' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hg0 : g 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 b, HasDerivWithinAt g (g' t) (Set.Icc 0 b) t)
    (hg' : ∀ t ∈ Set.Ioo 0 b, 0 ≤ g' t) : 0 ≤ g b := by
  have hm : MonotoneOn g (Set.Icc 0 b) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ by rw [interior_Icc] at ht; exact hg' t ht
  simpa [hg0] using hm ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb

lemma rateFun_neg_le_self {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    rateFun (-θ) ≤ rateFun θ := by
  have h := nonneg_on_Icc_of_deriv_nonneg (g := fun t ↦ rateFun t - rateFun (-t))
    (g' := fun t ↦ 2 * t ^ 2 / ((1 - t) * (1 + t))) hθ0 (by simp)
    (fun t ht ↦ by
      have ht1 : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hθ1)
      have ht2 : 0 < 1 + t := by linarith [ht.1]
      have hneg := ((hasDerivAt_rateFun (θ := -t) (by linarith [ht.1])).comp t
        (hasDerivAt_id t).neg).congr_deriv (by ring : -t / (1 - -t) * -1 = t / (1 + t))
      have hid : t / (1 - t) - t / (1 + t) = 2 * t ^ 2 / ((1 - t) * (1 + t)) := by
        field_simp [ht1.ne', ht2.ne']; ring
      exact (((hasDerivAt_rateFun (ht.2.trans_lt hθ1)).sub hneg).congr_deriv hid).hasDerivWithinAt)
    fun t ht ↦ by
      have ht1 : 0 < 1 - t := sub_pos.mpr (lt_trans ht.2 hθ1)
      have ht2 : 0 < 1 + t := by linarith [ht.1]
      positivity
  linarith

lemma rateFun_sq_div_two_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : θ ^ 2 / 2 ≤ rateFun θ := by
  have h := nonneg_on_Icc_of_deriv_nonneg (g := fun t ↦ rateFun t - t ^ 2 / 2)
    (g' := fun t ↦ t ^ 2 / (1 - t)) hθ0 (by simp)
    (fun t ht ↦ by
      have ht1 : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hθ1)
      have hid : t / (1 - t) - t = t ^ 2 / (1 - t) := by field_simp [ht1.ne']; ring
      exact (((hasDerivAt_rateFun (ht.2.trans_lt hθ1)).sub
        (by simpa using (hasDerivAt_pow 2 t).div_const 2)).congr_deriv hid).hasDerivWithinAt)
    fun t ht ↦ by have ht1 : 0 < 1 - t := sub_pos.mpr (lt_trans ht.2 hθ1); positivity
  linarith

lemma rateFun_neg_ge_div_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    θ ^ 2 / (2 * (1 + θ)) ≤ rateFun (-θ) := by
  have h := nonneg_on_Icc_of_deriv_nonneg (g := fun t ↦ rateFun (-t) - t ^ 2 / (2 * (1 + t)))
    (g' := fun t ↦ t ^ 2 / (2 * (1 + t) ^ 2)) hθ (by simp)
    (fun t ht ↦ by
      have ht2 : 0 < 1 + t := by linarith [ht.1]
      have hneg := ((hasDerivAt_rateFun (θ := -t) (by linarith [ht.1])).comp t
        (hasDerivAt_id t).neg).congr_deriv (by ring : -t / (1 - -t) * -1 = t / (1 + t))
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hquo := hsq.div (by simpa using ((hasDerivAt_id t).const_add 1).const_mul 2)
        (by positivity)
      have hid : t / (1 + t) - (2 * t * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2 =
          t ^ 2 / (2 * (1 + t) ^ 2) := by field_simp [ht2.ne']; ring
      exact ((hneg.sub hquo).congr_deriv hid).hasDerivWithinAt)
    fun _ _ ↦ by positivity
  linarith

lemma abs_rateFun_sub_sq_div_two_le {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    |rateFun θ - θ ^ 2 / 2| ≤ 2 * |θ| ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ rateFun t - t ^ 2 / 2
  let s : Set ℝ := Set.Icc (-|θ|) |θ|
  have hderiv : ∀ t ∈ s, HasDerivWithinAt g (t ^ 2 / (1 - t)) s t := fun t ht ↦ by
    have ht1 : t < 1 := by linarith [(abs_le.mp ((abs_le.mpr ⟨ht.1, ht.2⟩).trans hθ)).2]
    have hid : t / (1 - t) - t = t ^ 2 / (1 - t) := by
      field_simp [(sub_pos.mpr ht1).ne']; ring
    exact (((hasDerivAt_rateFun ht1).sub
      (by simpa using (hasDerivAt_pow 2 t).div_const 2)).congr_deriv hid).hasDerivWithinAt
  have hbound : ∀ t ∈ s, ‖t ^ 2 / (1 - t)‖ ≤ 2 * |θ| ^ 2 := fun t ht ↦ by
    have ht_abs : |t| ≤ |θ| := abs_le.mpr ⟨ht.1, ht.2⟩
    have hden : 1 / 2 ≤ 1 - t := by linarith [(abs_le.mp (ht_abs.trans hθ)).2]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc t ^ 2 / (1 - t) ≤ t ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) hden
      _ = 2 * |t| ^ 2 := by rw [sq_abs]; ring
      _ ≤ 2 * |θ| ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_abs 2)
        (by norm_num)
  have hmvt := (convex_Icc (-|θ|) |θ|).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (⟨neg_nonpos.mpr (abs_nonneg θ), abs_nonneg θ⟩ : (0 : ℝ) ∈ s) (abs_le.mp le_rfl)
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |rateFun θ - θ ^ 2 / 2| ≤ (2 * |θ| ^ 2) * |θ| := hmvt
    _ = 2 * |θ| ^ 3 := by ring

lemma tendsto_rateFun_div_sq :
    Tendsto (fun θ : ℝ ↦ rateFun θ / (θ ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 4), lt_min (by norm_num) (div_pos hε (by norm_num)),
    fun θ hθ0 hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist
  have hsq_pos : 0 < θ ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hθ0) two_pos
  rw [Real.dist_eq, div_sub_one hsq_pos.ne', abs_div, abs_of_pos hsq_pos]
  calc |rateFun θ - θ ^ 2 / 2| / (θ ^ 2 / 2)
      ≤ (2 * |θ| ^ 3) / (θ ^ 2 / 2) := div_le_div_of_nonneg_right
        (abs_rateFun_sub_sq_div_two_le (hdist.trans_le (min_le_left _ _)).le) hsq_pos.le
    _ = 4 * |θ| := by rw [← sq_abs θ]; field_simp [abs_ne_zero.mpr hθ0]; ring
    _ < ε := by linarith [hdist.trans_le (min_le_right _ _)]

lemma tendsto_rateFun_neg_div_sq :
    Tendsto (fun θ : ℝ ↦ rateFun (-θ) / (θ ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : Tendsto (fun θ : ℝ ↦ -θ) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun θ : ℝ ↦ -θ) (𝓝 (0 : ℝ)) (𝓝 (-0)) := continuous_neg.tendsto 0
    rw [neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun θ : ℝ ↦ -θ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (eventually_nhdsWithin_of_forall fun _ hx ↦
        Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr hx))
  exact (tendsto_rateFun_div_sq.comp hmap).congr fun θ ↦ by simp

private lemma tendsto_rateFun_signed_div {α : Type*} {l : Filter α} {θ θ' : α → ℝ} {θs s : ℝ}
    (hs : s = 1 ∨ s = -1) (hθs0 : 0 ≤ θs) (hθs1 : s * θs < 1) (hθ : Tendsto θ l (𝓝 θs))
    (hpos : ∀ᶠ a in l, 0 < θ a) (hratio : Tendsto (fun a ↦ θ' a / θ a) l (𝓝 1)) :
    Tendsto (fun a ↦ rateFun (s * θ' a) / rateFun (s * θ a)) l (𝓝 1) := by
  have hmul : Tendsto (fun a ↦ θ' a / θ a * θ a) l (𝓝 θs) := by simpa using hratio.mul hθ
  have hθ' : Tendsto θ' l (𝓝 θs) := hmul.congr' (hpos.mono fun _ ha ↦ div_mul_cancel₀ _ ha.ne')
  have hpos' : ∀ᶠ a in l, 0 < θ' a := by
    filter_upwards [hpos, hratio.eventually (Ioi_mem_nhds zero_lt_one)] with a ha hr
    have h := mul_pos hr ha; rwa [div_mul_cancel₀ _ ha.ne'] at h
  rcases hθs0.eq_or_lt with rfl | hθs_pos
  · have hlim : Tendsto (fun x : ℝ ↦ rateFun (s * x) / (x ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1) := by
      rcases hs with rfl | rfl
      · simpa using tendsto_rateFun_div_sq
      · simpa using tendsto_rateFun_neg_div_sq
    have hmap := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ
      (hpos.mono fun _ ha ↦ Set.mem_compl_singleton_iff.mpr ha.ne')
    have hmap' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ'
      (hpos'.mono fun _ ha ↦ Set.mem_compl_singleton_iff.mpr ha.ne')
    have hcomb := ((hlim.comp hmap').mul (hratio.pow 2)).div (hlim.comp hmap) one_ne_zero
    norm_num only [one_pow, mul_one, div_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hpos, hpos', hθ.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with
      a ha ha' hlt1
    have hsa : s * θ a < 1 := by rcases hs with rfl | rfl <;> linarith
    have hr1 : 0 < rateFun (s * θ a) :=
      rateFun_pos_of_ne_zero hsa (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) ha.ne')
    dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [ha.ne', ha'.ne', hr1.ne']
  · have hcont : ContinuousAt (fun x : ℝ ↦ rateFun (s * x)) θs :=
      (continuousOn_rateFun.continuousAt (Iio_mem_nhds hθs1)).comp
        (continuous_const.mul continuous_id).continuousAt
    have hr_pos : 0 < rateFun (s * θs) :=
      rateFun_pos_of_ne_zero hθs1
        (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hθs_pos.ne')
    rw [← div_self hr_pos.ne']
    exact (hcont.tendsto.comp hθ').div (hcont.tendsto.comp hθ) hr_pos.ne'

lemma tendsto_rateFun_neg_div_of_tendsto {α : Type*} {l : Filter α} {θ θ' : α → ℝ} {θs : ℝ}
    (hθs : 0 ≤ θs) (hθ : Tendsto θ l (𝓝 θs)) (hpos : ∀ᶠ a in l, 0 < θ a)
    (hratio : Tendsto (fun a ↦ θ' a / θ a) l (𝓝 1)) :
    Tendsto (fun a ↦ rateFun (-θ' a) / rateFun (-θ a)) l (𝓝 1) := by
  simpa using tendsto_rateFun_signed_div (Or.inr rfl) hθs (by linarith) hθ hpos hratio

lemma tendsto_rateFun_div_of_tendsto {α : Type*} {l : Filter α} {θ θ' : α → ℝ} {θs : ℝ}
    (hθs0 : 0 ≤ θs) (hθs1 : θs < 1) (hθ : Tendsto θ l (𝓝 θs)) (hpos : ∀ᶠ a in l, 0 < θ a)
    (hratio : Tendsto (fun a ↦ θ' a / θ a) l (𝓝 1)) :
    Tendsto (fun a ↦ rateFun (θ' a) / rateFun (θ a)) l (𝓝 1) := by
  simpa using tendsto_rateFun_signed_div (Or.inl rfl) hθs0 (by linarith) hθ hpos hratio

/-! ### 2. `lem:gamma-cramer`: Chernoff Bounds and Tightness for `gammaMeasure` -/

lemma gammaMeasure_real_ge_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    (gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ) ≤ x} ≤
      Real.exp (-(m : ℝ) * rateFun (-θ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  have h1θ : 0 < 1 + θ := by linarith
  have ht1 : θ / (1 + θ) < 1 := (div_lt_one h1θ).mpr (by linarith)
  have hch := measure_ge_le_exp_mul_mgf ((m : ℝ) * (1 + θ)) (div_nonneg hθ h1θ.le)
    (integrable_exp_mul_id_gammaMeasure hm_pos one_pos ht1) (X := id)
  rw [mgf_id_gammaMeasure hm_pos one_pos ht1, div_one,
    show 1 - θ / (1 + θ) = (1 + θ)⁻¹ by field_simp [h1θ.ne']; ring,
    Real.rpow_neg (inv_nonneg.mpr h1θ.le), Real.inv_rpow h1θ.le, inv_inv,
    Real.rpow_def_of_pos h1θ, mul_comm (Real.log (1 + θ)),
    show -(θ / (1 + θ)) * ((m : ℝ) * (1 + θ)) = -(m : ℝ) * θ by field_simp [h1θ.ne']] at hch
  refine hch.trans_eq ?_
  rw [← Real.exp_add, rateFun_def, show 1 - -θ = 1 + θ by ring]; congr 1; ring

lemma gammaMeasure_real_gt_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    (gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ) < x} ≤
      Real.exp (-(m : ℝ) * rateFun (-θ)) := by
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm) one_pos
  exact (measureReal_mono Set.Ioi_subset_Ici_self).trans (gammaMeasure_real_ge_le hm hθ)

lemma gammaMeasure_real_le_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (gammaMeasure (m : ℝ) 1).real {x | x ≤ (m : ℝ) * (1 - θ)} ≤
      Real.exp (-(m : ℝ) * rateFun θ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have ht0 : -θ / (1 - θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ0) h1θ.le
  have ht1 : -θ / (1 - θ) < 1 := lt_of_le_of_lt ht0 one_pos
  have hch := measure_le_le_exp_mul_mgf ((m : ℝ) * (1 - θ)) ht0
    (integrable_exp_mul_id_gammaMeasure hm_pos one_pos ht1) (X := id)
  rw [mgf_id_gammaMeasure hm_pos one_pos ht1, div_one,
    show 1 - -θ / (1 - θ) = (1 - θ)⁻¹ by field_simp [h1θ.ne']; ring,
    Real.rpow_neg (inv_nonneg.mpr h1θ.le), Real.inv_rpow h1θ.le, inv_inv,
    Real.rpow_def_of_pos h1θ, mul_comm (Real.log (1 - θ)),
    show -(-θ / (1 - θ)) * ((m : ℝ) * (1 - θ)) = (m : ℝ) * θ by field_simp [h1θ.ne']] at hch
  refine hch.trans_eq ?_
  rw [← Real.exp_add, rateFun_def]; congr 1; ring

lemma gammaMeasure_real_lt_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (gammaMeasure (m : ℝ) 1).real {x | x < (m : ℝ) * (1 - θ)} ≤
      Real.exp (-(m : ℝ) * rateFun θ) := by
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm) one_pos
  exact (measureReal_mono Set.Iio_subset_Iic_self).trans (gammaMeasure_real_le_le hm hθ0 hθ1)

private lemma pi_expMeasure_sum_measureReal_eq {m : ℕ} (hm : 1 ≤ m) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin m ↦ expMeasure 1).real {z : Fin m → ℝ | (∑ j : Fin m, z j) ∈ S} =
      (gammaMeasure (m : ℝ) 1).real S := by
  rw [← map_sum_pi_expMeasure_eq_gammaMeasure hm one_pos,
    map_measureReal_apply (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j) hS]
  rfl

lemma measureReal_sum_pi_expMeasure_ge_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    (Measure.pi fun _ : Fin m ↦ expMeasure 1).real
        {z : Fin m → ℝ | (m : ℝ) * (1 + θ) ≤ ∑ j : Fin m, z j} ≤
      Real.exp (-(m : ℝ) * rateFun (-θ)) := by
  rw [show {z : Fin m → ℝ | (m : ℝ) * (1 + θ) ≤ ∑ j : Fin m, z j} =
      {z | (∑ j : Fin m, z j) ∈ Set.Ici ((m : ℝ) * (1 + θ))} from rfl,
    pi_expMeasure_sum_measureReal_eq hm measurableSet_Ici]
  exact gammaMeasure_real_ge_le hm hθ

lemma measureReal_sum_pi_expMeasure_gt_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    (Measure.pi fun _ : Fin m ↦ expMeasure 1).real
        {z : Fin m → ℝ | (m : ℝ) * (1 + θ) < ∑ j : Fin m, z j} ≤
      Real.exp (-(m : ℝ) * rateFun (-θ)) := by
  rw [show {z : Fin m → ℝ | (m : ℝ) * (1 + θ) < ∑ j : Fin m, z j} =
      {z | (∑ j : Fin m, z j) ∈ Set.Ioi ((m : ℝ) * (1 + θ))} from rfl,
    pi_expMeasure_sum_measureReal_eq hm measurableSet_Ioi]
  exact gammaMeasure_real_gt_le hm hθ

lemma measureReal_sum_pi_expMeasure_le_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    (Measure.pi fun _ : Fin m ↦ expMeasure 1).real
        {z : Fin m → ℝ | ∑ j : Fin m, z j ≤ (m : ℝ) * (1 - θ)} ≤
      Real.exp (-(m : ℝ) * rateFun θ) := by
  rw [show {z : Fin m → ℝ | ∑ j : Fin m, z j ≤ (m : ℝ) * (1 - θ)} =
      {z | (∑ j : Fin m, z j) ∈ Set.Iic ((m : ℝ) * (1 - θ))} from rfl,
    pi_expMeasure_sum_measureReal_eq hm measurableSet_Iic]
  exact gammaMeasure_real_le_le hm hθ0 hθ1

lemma measureReal_sum_pi_expMeasure_lt_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    (Measure.pi fun _ : Fin m ↦ expMeasure 1).real
        {z : Fin m → ℝ | ∑ j : Fin m, z j < (m : ℝ) * (1 - θ)} ≤
      Real.exp (-(m : ℝ) * rateFun θ) := by
  rw [show {z : Fin m → ℝ | ∑ j : Fin m, z j < (m : ℝ) * (1 - θ)} =
      {z | (∑ j : Fin m, z j) ∈ Set.Iio ((m : ℝ) * (1 - θ))} from rfl,
    pi_expMeasure_sum_measureReal_eq hm measurableSet_Iio]
  exact gammaMeasure_real_lt_le hm hθ0 hθ1

private lemma gammaMeasure_real_eq_of_subset_singleton {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {s t : Set ℝ} {c : ℝ} (hst : s ⊆ t) (hts : t ⊆ ({c} : Set ℝ) ∪ s) :
    (gammaMeasure a r).real s = (gammaMeasure a r).real t := by
  let _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  refine le_antisymm (measureReal_mono hst) ?_
  have h0 : (gammaMeasure a r).real {c} = 0 := by
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  linarith [measureReal_mono (μ := gammaMeasure a r) hts,
    measureReal_union_le (μ := gammaMeasure a r) {c} s]

private lemma gammaMeasure_real_Ioi_eq_Ici {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (c : ℝ) :
    (gammaMeasure a r).real {x | c < x} = (gammaMeasure a r).real {x | c ≤ x} :=
  gammaMeasure_real_eq_of_subset_singleton ha hr Set.Ioi_subset_Ici_self
    fun _ (hx : c ≤ _) ↦ hx.eq_or_lt.elim (fun h ↦ Or.inl h.symm) Or.inr

private lemma gammaMeasure_real_Iio_eq_Iic {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (c : ℝ) :
    (gammaMeasure a r).real {x | x < c} = (gammaMeasure a r).real {x | x ≤ c} :=
  gammaMeasure_real_eq_of_subset_singleton ha hr Set.Iio_subset_Iic_self
    fun _ (hx : _ ≤ c) ↦ hx.eq_or_lt.elim Or.inl Or.inr

private lemma gammaMeasure_real_lower_of_tilted_interval {a β c : ℝ} {s : Set ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hc : 0 < c) (hL : 0 < a * β - c)
    (hs : Set.Ioo (a * β - c) (a * β + c) ⊆ s) :
    β ^ a * Real.exp (min ((β⁻¹ - 1) * (a * β - c)) ((β⁻¹ - 1) * (a * β + c))) *
        (1 - a * β ^ 2 / c ^ 2) ≤
      (gammaMeasure a 1).real s := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  let _ : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  let _ : IsProbabilityMeasure (gammaMeasure a β⁻¹) := isProbabilityMeasure_gammaMeasure ha hr
  let L : ℝ := a * β - c
  let U : ℝ := a * β + c
  let M : ℝ := min ((β⁻¹ - 1) * L) ((β⁻¹ - 1) * U)
  have hpdf_ratio : ∀ x ∈ Set.Ioo L U,
      ENNReal.ofReal (β ^ a * Real.exp M) * gammaPDF a β⁻¹ x ≤ gammaPDF a 1 x := fun x hx ↦ by
    have hx_pos : 0 < x := hL.trans hx.1
    rw [gammaPDF_of_nonneg hx_pos.le, gammaPDF_of_nonneg hx_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM_le : M ≤ (β⁻¹ - 1) * x := by
      rcases le_total 0 (β⁻¹ - 1) with h1 | h1
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1.le h1)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2.le h1)
    have hβa : β ^ a ≠ 0 := (Real.rpow_pos_of_pos hβ a).ne'
    have heq_id :
        β ^ a * Real.exp ((β⁻¹ - 1) * x) *
            ((β⁻¹) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(β⁻¹ * x))) =
          1 ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x)) := by
      rw [Real.inv_rpow hβ.le, one_rpow, one_mul]
      calc β ^ a * Real.exp ((β⁻¹ - 1) * x) *
            ((β ^ a)⁻¹ / Real.Gamma a * x ^ (a - 1) * Real.exp (-(β⁻¹ * x)))
          = (β ^ a * (β ^ a)⁻¹) / Real.Gamma a * x ^ (a - 1) *
              (Real.exp (-(β⁻¹ * x)) * Real.exp ((β⁻¹ - 1) * x)) := by ring
        _ = 1 / Real.Gamma a * x ^ (a - 1) * Real.exp (-x) := by
          rw [mul_inv_cancel₀ hβa, ← Real.exp_add, show -(β⁻¹ * x) + (β⁻¹ - 1) * x = -x by ring]
    rw [← heq_id]
    have hcoef : 0 ≤ (β⁻¹) ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(β⁻¹ * x)) := by positivity
    gcongr
  have hmeas_Ioo :
      ENNReal.ofReal (β ^ a * Real.exp M) * gammaMeasure a β⁻¹ (Set.Ioo L U) ≤
        gammaMeasure a 1 (Set.Ioo L U) := by
    have hm_pdf : Measurable (gammaPDF a β⁻¹) := (measurable_gammaPDFReal a β⁻¹).ennreal_ofReal
    rw [gammaMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioo,
      withDensity_apply _ measurableSet_Ioo, ← lintegral_const_mul _ hm_pdf]
    exact setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpdf_ratio)
  have hcheb : 1 - a * β ^ 2 / c ^ 2 ≤ (gammaMeasure a β⁻¹).real (Set.Ioo L U) := by
    have hcompl : {x : ℝ | c ≤ |x - a * β|}ᶜ = Set.Ioo L U := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_Ioo, abs_sub_lt_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hbd := meas_ge_le_variance_div_sq (memLp_id_gammaMeasure ha hr) hc
    simp only [id_eq, integral_id_gammaMeasure ha hr, variance_id_gammaMeasure ha hr,
      div_inv_eq_mul, inv_pow] at hbd
    have hbd_real : (gammaMeasure a β⁻¹).real {x : ℝ | c ≤ |x - a * β|} ≤ a * β ^ 2 / c ^ 2 := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd
    have hm_set : MeasurableSet {x : ℝ | c ≤ |x - a * β|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
    rw [← hcompl, measureReal_compl hm_set, probReal_univ]; linarith
  have hreal_Ioo := ENNReal.toReal_mono (measure_ne_top (gammaMeasure a 1) _) hmeas_Ioo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
    ← measureReal_def] at hreal_Ioo
  calc β ^ a * Real.exp M * (1 - a * β ^ 2 / c ^ 2)
      ≤ β ^ a * Real.exp M * (gammaMeasure a β⁻¹).real (Set.Ioo L U) := by gcongr
    _ ≤ (gammaMeasure a 1).real (Set.Ioo L U) := hreal_Ioo
    _ ≤ (gammaMeasure a 1).real s := measureReal_mono hs

private lemma inv_mul_log_gammaMeasure_lower_of_Ioo {m : ℕ} (hm : 1 ≤ m) {β δ : ℝ}
    {s : Set ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hL : 0 < β - δ)
    (hs : Set.Ioo ((m : ℝ) * β - (m : ℝ) * δ) ((m : ℝ) * β + (m : ℝ) * δ) ⊆ s)
    (hcheb : β ^ 2 / ((m : ℝ) * δ ^ 2) ≤ 1 / 2) :
    Real.log β + min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) +
        (m : ℝ)⁻¹ * Real.log (1 / 2) ≤
      (m : ℝ)⁻¹ * Real.log ((gammaMeasure (m : ℝ) 1).real s) ∧
      0 < (gammaMeasure (m : ℝ) 1).real s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hraw := gammaMeasure_real_lower_of_tilted_interval hm_pos hβ (mul_pos hm_pos hδ)
    (by rw [← mul_sub]; exact mul_pos hm_pos hL) hs
  have hmin : min ((β⁻¹ - 1) * ((m : ℝ) * β - (m : ℝ) * δ))
      ((β⁻¹ - 1) * ((m : ℝ) * β + (m : ℝ) * δ)) =
      (m : ℝ) * min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) := by
    rw [show (β⁻¹ - 1) * ((m : ℝ) * β - (m : ℝ) * δ) = (m : ℝ) * ((β⁻¹ - 1) * (β - δ)) by ring,
      show (β⁻¹ - 1) * ((m : ℝ) * β + (m : ℝ) * δ) = (m : ℝ) * ((β⁻¹ - 1) * (β + δ)) by ring,
      ← mul_min_of_nonneg _ _ hm_pos.le]
  rw [hmin, show (m : ℝ) * β ^ 2 / ((m : ℝ) * δ) ^ 2 = β ^ 2 / ((m : ℝ) * δ ^ 2) by
    field_simp [hm_pos.ne']] at hraw
  have hlow : β ^ (m : ℝ) *
      Real.exp ((m : ℝ) * min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ))) * (1 / 2) ≤
      (gammaMeasure (m : ℝ) 1).real s :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hraw
  have hp_pos : 0 < (gammaMeasure (m : ℝ) 1).real s := lt_of_lt_of_le (by positivity) hlow
  have hlog := Real.log_le_log (by positivity) hlow
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow hβ, Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm_pos.le)
  have hid : (m : ℝ)⁻¹ * ((m : ℝ) * Real.log β +
      (m : ℝ) * min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) + Real.log (1 / 2)) =
      Real.log β + min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) +
        (m : ℝ)⁻¹ * Real.log (1 / 2) := by field_simp [hm_pos.ne']
  exact ⟨by linarith, hp_pos⟩

private lemma inv_mul_log_gammaMeasure_ge_lower {m : ℕ} (hm : 1 ≤ m) {θ δ : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (hcheb : (1 + θ + δ) ^ 2 / ((m : ℝ) * δ ^ 2) ≤ 1 / 2) :
    -rateFun (-(θ + δ)) - (θ + δ) * δ / (1 + θ + δ) + (m : ℝ)⁻¹ * Real.log (1 / 2) ≤
        (m : ℝ)⁻¹ * Real.log ((gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ) ≤ x}) ∧
      0 < (gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ) ≤ x} := by
  let β : ℝ := 1 + θ + δ
  have hβ_gt1 : 1 < β := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  obtain ⟨hlow, hp⟩ := inv_mul_log_gammaMeasure_lower_of_Ioo hm
    (s := {x | (m : ℝ) * (1 + θ) ≤ x}) hβ_pos hδ
    (by dsimp only [β]; linarith) (fun x hx ↦
      (show (m : ℝ) * (1 + θ) ≤ x by
        have hbd : (m : ℝ) * β - (m : ℝ) * δ = (m : ℝ) * (1 + θ) := by dsimp only [β]; ring
        linarith [hx.1]))
    hcheb
  have hmin : min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) = (β⁻¹ - 1) * (β + δ) :=
    min_eq_right (mul_le_mul_of_nonpos_left (by linarith)
      (sub_neg.mpr (inv_lt_one_of_one_lt₀ hβ_gt1)).le)
  have hid : Real.log β + (β⁻¹ - 1) * (β + δ) = -rateFun (-(θ + δ)) - (θ + δ) * δ / β := by
    rw [rateFun_def, show 1 - -(θ + δ) = β by dsimp only [β]; ring,
      show θ + δ = β - 1 by dsimp only [β]; ring]
    field_simp [hβ_pos.ne']; ring
  rw [hmin, hid] at hlow; exact ⟨hlow, hp⟩

private lemma inv_mul_log_gammaMeasure_le_lower {m : ℕ} (hm : 1 ≤ m) {θ δ : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (hlt : θ + 2 * δ < 1)
    (hcheb : (1 - θ - δ) ^ 2 / ((m : ℝ) * δ ^ 2) ≤ 1 / 2) :
    -rateFun (θ + δ) - (θ + δ) * δ / (1 - θ - δ) + (m : ℝ)⁻¹ * Real.log (1 / 2) ≤
        (m : ℝ)⁻¹ * Real.log ((gammaMeasure (m : ℝ) 1).real {x | x ≤ (m : ℝ) * (1 - θ)}) ∧
      0 < (gammaMeasure (m : ℝ) 1).real {x | x ≤ (m : ℝ) * (1 - θ)} := by
  let β : ℝ := 1 - θ - δ
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  obtain ⟨hlow, hp⟩ := inv_mul_log_gammaMeasure_lower_of_Ioo hm
    (s := {x | x ≤ (m : ℝ) * (1 - θ)}) hβ_pos hδ
    (by dsimp only [β]; linarith) (fun x hx ↦
      (show x ≤ (m : ℝ) * (1 - θ) by
        have hbd : (m : ℝ) * β + (m : ℝ) * δ = (m : ℝ) * (1 - θ) := by dsimp only [β]; ring
        linarith [hx.2]))
    hcheb
  have hmin : min ((β⁻¹ - 1) * (β - δ)) ((β⁻¹ - 1) * (β + δ)) = (β⁻¹ - 1) * (β - δ) :=
    min_eq_left (mul_le_mul_of_nonneg_left (by linarith)
      (sub_pos.mpr ((one_lt_inv₀ hβ_pos).mpr hβ_lt1)).le)
  have hid : Real.log β + (β⁻¹ - 1) * (β - δ) = -rateFun (θ + δ) - (θ + δ) * δ / β := by
    rw [rateFun_def, show 1 - (θ + δ) = β by dsimp only [β]; ring,
      show θ + δ = 1 - β by dsimp only [β]; ring]
    field_simp [hβ_pos.ne']; ring
  rw [hmin, hid] at hlow; exact ⟨hlow, hp⟩

private lemma tendsto_inv_mul_log_of_tilted {p : ℕ → ℝ} {L : ℝ} {φ : ℝ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hφ_cont : ContinuousAt φ 0) (hφ0 : φ 0 = L)
    (hup : ∀ᶠ m : ℕ in atTop, (m : ℝ)⁻¹ * Real.log (p m) ≤ L)
    (hlow : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ᶠ m : ℕ in atTop, φ δ + (m : ℝ)⁻¹ * Real.log (1 / 2) ≤ (m : ℝ)⁻¹ * Real.log (p m)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log (p m)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  let δ : ℝ := min (r / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hδ₀)
  have hδ_close : L - ε / 2 < φ δ := by
    have hdist := hr_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
    rw [hφ0, Real.dist_eq, abs_lt] at hdist; linarith
  have hlog2_lim : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log (1 / 2)) atTop (𝓝 0) := by
    simpa using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log (1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hup.and ((hlow δ hδ_pos
    ((min_le_right _ _).trans_lt (half_lt_self hδ₀))).and
      (hlog2_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))))
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨hu, hl, hlog2_bd⟩ := hN m hm
  rw [Real.dist_eq, sub_zero, abs_lt] at hlog2_bd; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_inv_mul_log_gammaMeasure_ge {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ *
        Real.log ((gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ) ≤ x}))
      atTop (𝓝 (-rateFun (-θ))) := by
  let φ : ℝ → ℝ := fun δ ↦ -rateFun (-(θ + δ)) - (θ + δ) * δ / (1 + θ + δ)
  have hφ_cont : ContinuousAt φ 0 := by
    have hr : ContinuousAt (fun δ : ℝ ↦ rateFun (-(θ + δ))) 0 :=
      (continuousOn_rateFun.continuousAt (Iio_mem_nhds (by linarith))).comp
        (continuousAt_const.add continuousAt_id).neg
    exact hr.neg.sub (((continuousAt_const.add continuousAt_id).mul continuousAt_id).div
      (by fun_prop : ContinuousAt (fun δ : ℝ ↦ 1 + θ + δ) 0) (by linarith))
  have hcheb_lim : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun m : ℕ ↦ (1 + θ + δ) ^ 2 / ((m : ℝ) * δ ^ 2)) atTop (𝓝 0) := fun {δ} _ ↦ by
    have h := (tendsto_const_nhds (x := (1 + θ + δ) ^ 2 / δ ^ 2)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    exact h.congr fun _ ↦ by simp only [Function.comp_apply]; ring
  refine tendsto_inv_mul_log_of_tilted one_pos hφ_cont (by simp [φ]) ?_ fun δ hδ0 _ ↦ ?_
  · filter_upwards [eventually_ge_atTop 1,
      (hcheb_lim one_pos).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm1 hcb
    obtain ⟨_, hp_pos⟩ := inv_mul_log_gammaMeasure_ge_lower hm1 hθ one_pos hcb
    have hlog := Real.log_le_log hp_pos (gammaMeasure_real_ge_le hm1 hθ)
    rw [Real.log_exp] at hlog
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    calc (m : ℝ)⁻¹ * Real.log ((gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ) ≤ x})
        ≤ (m : ℝ)⁻¹ * (-(m : ℝ) * rateFun (-θ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = -rateFun (-θ) := by field_simp [hm_pos.ne']
  · filter_upwards [eventually_ge_atTop 1,
      (hcheb_lim hδ0).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm1 hcb
    exact (inv_mul_log_gammaMeasure_ge_lower hm1 hθ hδ0 hcb).1

lemma tendsto_inv_mul_log_gammaMeasure_gt {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ *
        Real.log ((gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ) < x}))
      atTop (𝓝 (-rateFun (-θ))) := by
  refine (tendsto_inv_mul_log_gammaMeasure_ge hθ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  rw [gammaMeasure_real_Ioi_eq_Ici (Nat.cast_pos.mpr hm1) one_pos]

lemma tendsto_inv_mul_log_gammaMeasure_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ *
        Real.log ((gammaMeasure (m : ℝ) 1).real {x | x ≤ (m : ℝ) * (1 - θ)}))
      atTop (𝓝 (-rateFun θ)) := by
  let φ : ℝ → ℝ := fun δ ↦ -rateFun (θ + δ) - (θ + δ) * δ / (1 - θ - δ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hφ_cont : ContinuousAt φ 0 := by
    have hr : ContinuousAt (fun δ : ℝ ↦ rateFun (θ + δ)) 0 :=
      (continuousOn_rateFun.continuousAt (Iio_mem_nhds (by linarith : θ + (0 : ℝ) < 1))).comp
        (continuousAt_const.add continuousAt_id)
    exact hr.neg.sub (((continuousAt_const.add continuousAt_id).mul continuousAt_id).div
      (by fun_prop : ContinuousAt (fun δ : ℝ ↦ 1 - θ - δ) 0) (by linarith))
  have hcheb_lim : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun m : ℕ ↦ (1 - θ - δ) ^ 2 / ((m : ℝ) * δ ^ 2)) atTop (𝓝 0) := fun {δ} _ ↦ by
    have h := (tendsto_const_nhds (x := (1 - θ - δ) ^ 2 / δ ^ 2)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    exact h.congr fun _ ↦ by simp only [Function.comp_apply]; ring
  refine tendsto_inv_mul_log_of_tilted (show 0 < (1 - θ) / 4 by linarith) hφ_cont
    (by simp [φ]) ?_ fun δ hδ0 hδ_lt ↦ ?_
  · let δ₁ : ℝ := (1 - θ) / 4
    have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; linarith
    filter_upwards [eventually_ge_atTop 1,
      (hcheb_lim hδ₁).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm1 hcb
    obtain ⟨_, hp_pos⟩ := inv_mul_log_gammaMeasure_le_lower hm1 hθ0 hδ₁
      (by dsimp only [δ₁]; linarith) hcb
    have hlog := Real.log_le_log hp_pos (gammaMeasure_real_le_le hm1 hθ0 hθ1)
    rw [Real.log_exp] at hlog
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    calc (m : ℝ)⁻¹ * Real.log ((gammaMeasure (m : ℝ) 1).real {x | x ≤ (m : ℝ) * (1 - θ)})
        ≤ (m : ℝ)⁻¹ * (-(m : ℝ) * rateFun θ) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = -rateFun θ := by field_simp [hm_pos.ne']
  · filter_upwards [eventually_ge_atTop 1,
      (hcheb_lim hδ0).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm1 hcb
    exact (inv_mul_log_gammaMeasure_le_lower hm1 hθ0 hδ0 (by linarith) hcb).1

lemma tendsto_inv_mul_log_gammaMeasure_lt {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ *
        Real.log ((gammaMeasure (m : ℝ) 1).real {x | x < (m : ℝ) * (1 - θ)}))
      atTop (𝓝 (-rateFun θ)) := by
  refine (tendsto_inv_mul_log_gammaMeasure_le hθ0 hθ1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  rw [gammaMeasure_real_Iio_eq_Iic (Nat.cast_pos.mpr hm1) one_pos]

/-! ### 3. `cor:gamma-cramer-md`: Moderate-Deviation Tightness for `gammaMeasure` -/

private lemma exists_delta_md_quad {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ (1 + δ) ^ 2 / 2 + (1 + δ) * δ < 1 / 2 + ε / 2 := by
  let g : ℝ → ℝ := fun d ↦ (1 + d) ^ 2 / 2 + (1 + d) * d
  have hg0 : g 0 = 1 / 2 := by norm_num [g]
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp (by fun_prop : ContinuousAt g 0) (ε / 2)
    (half_pos hε)
  let d : ℝ := min (r / 2) (1 / 4)
  have hd_pos : 0 < d := lt_min (half_pos hr0) (by norm_num)
  refine ⟨d, hd_pos, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have hdist := hr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr0))
  rw [hg0, Real.dist_eq, abs_lt] at hdist; dsimp only [g] at hdist; linarith [hdist.2]

private lemma tendsto_inv_mul_sq_log_gammaMeasure_signed {θ : ℕ → ℝ} {p : ℕ → ℝ} (s : ℝ)
    (hs : s = 1 ∨ s = -1) (hθ_pos : ∀ᶠ m in atTop, 0 < θ m) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hmθ : Tendsto (fun m : ℕ ↦ (m : ℝ) * (θ m) ^ 2) atTop atTop)
    (hup_p : ∀ᶠ m in atTop, ∀ (_ : 1 ≤ m), 0 < p m →
      p m ≤ Real.exp (-(m : ℝ) * rateFun (s * θ m)))
    (hlow_p : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ᶠ m in atTop,
      (1 - s * (1 + δ) * θ m) ^ 2 / ((m : ℝ) * (δ * θ m) ^ 2) ≤ 1 / 2 →
      -rateFun (s * ((1 + δ) * θ m)) - ((1 + δ) * θ m) * (δ * θ m) / (1 - s * (1 + δ) * θ m) +
          (m : ℝ)⁻¹ * Real.log (1 / 2) ≤
        (m : ℝ)⁻¹ * Real.log (p m) ∧ 0 < p m) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) * (θ m) ^ 2)⁻¹ * Real.log (p m)) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  let L : ℝ → ℕ → ℝ := fun δ m ↦
    -(rateFun (s * ((1 + δ) * θ m)) / (((1 + δ) * θ m) ^ 2 / 2)) * ((1 + δ) ^ 2 / 2) -
      (1 + δ) * δ / (1 - s * (1 + δ) * θ m)
  have hlim_sq : Tendsto (fun x : ℝ ↦ rateFun (s * x) / (x ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1) := by
    rcases hs with rfl | rfl
    · simpa using tendsto_rateFun_div_sq
    · simpa using tendsto_rateFun_neg_div_sq
  have hU_lim : Tendsto (fun m ↦ -rateFun (s * θ m) / (θ m) ^ 2) atTop (𝓝 (-(1 / 2 : ℝ))) := by
    rw [show (fun m ↦ -rateFun (s * θ m) / (θ m) ^ 2) =
      fun m ↦ -(1 / 2 : ℝ) * (rateFun (s * θ m) / (θ m ^ 2 / 2)) by funext m; ring]
    simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul
      (hlim_sq.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_zero
        (hθ_pos.mono fun _ hm ↦ Set.mem_compl_singleton_iff.mpr hm.ne')))
  have hL_lim : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      Tendsto (L δ) atTop (𝓝 (-((1 + δ) ^ 2 / 2 + (1 + δ) * δ))) := fun δ hδ0 _ ↦ by
    have hu_map : Tendsto (fun m ↦ (1 + δ) * θ m) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := 1 + δ)).mul hθ_zero)
        (hθ_pos.mono fun _ hm ↦ Set.mem_compl_singleton_iff.mpr (mul_ne_zero (by linarith) hm.ne'))
    have h1 := ((hlim_sq.comp hu_map).neg).mul (tendsto_const_nhds (x := (1 + δ) ^ 2 / 2))
    have hβ_lim : Tendsto (fun m ↦ 1 - s * (1 + δ) * θ m) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := s * (1 + δ))).mul hθ_zero)
    have h2 := (tendsto_const_nhds (x := (1 + δ) * δ)).div hβ_lim one_ne_zero
    have htarg : -(1 : ℝ) * ((1 + δ) ^ 2 / 2) - (1 + δ) * δ / 1 =
        -((1 + δ) ^ 2 / 2 + (1 + δ) * δ) := by ring
    rw [← htarg]; exact h1.sub h2
  have hcheb_ev : ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, (1 - s * (1 + δ) * θ m) ^ 2 / ((m : ℝ) * (δ * θ m) ^ 2) ≤ 1 / 2 :=
    fun {δ} hδ0 ↦ by
      have hβ_lim : Tendsto (fun m ↦ 1 - s * (1 + δ) * θ m) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := s * (1 + δ))).mul hθ_zero)
      have hlim : Tendsto (fun m ↦ (1 - s * (1 + δ) * θ m) ^ 2 / (δ ^ 2 * ((m : ℝ) * (θ m) ^ 2)))
          atTop (𝓝 0) := (hβ_lim.pow 2).div_atTop (hmθ.const_mul_atTop (sq_pos_of_pos hδ0))
      filter_upwards [eventually_ge_atTop 1, hθ_pos,
        hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm1 hθm hcb
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      rwa [show (1 - s * (1 + δ) * θ m) ^ 2 / ((m : ℝ) * (δ * θ m) ^ 2) =
          (1 - s * (1 + δ) * θ m) ^ 2 / (δ ^ 2 * ((m : ℝ) * (θ m) ^ 2)) by
        field_simp [hm_pos.ne', hδ0.ne', hθm.ne']]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ0, hδ_half, hδ_quad⟩ := exists_delta_md_quad hε
  have hlog2_lim :
      Tendsto (fun m : ℕ ↦ ((m : ℝ) * (θ m) ^ 2)⁻¹ * Real.log (1 / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hmθ).mul_const (Real.log (1 / 2))
  have h1 := hU_lim.eventually (Iio_mem_nhds (show -(1 / 2 : ℝ) < -(1 / 2 : ℝ) + ε by linarith))
  have h2 := (hL_lim δ hδ0 hδ_half).eventually
    (Ioi_mem_nhds (show -(1 / 2 : ℝ) - ε / 2 < -((1 + δ) ^ 2 / 2 + (1 + δ) * δ) by linarith))
  have h3 := hlog2_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 1 |>.and (hθ_pos.and
    (hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)) |>.and
      (hup_p.and ((hlow_p (1 / 4) (by norm_num) (by norm_num)).and
        ((hlow_p δ hδ0 hδ_half).and ((hcheb_ev (by norm_num : (0 : ℝ) < 1 / 4)).and
          ((hcheb_ev hδ0).and (h1.and (h2.and h3))))))))))
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨hm1, hθm, hθ_small, hupm, hlowq, hlowδ, hcbq, hcbδ, hU1, hL2, hlog2⟩ := hN m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hp_pos : 0 < p m := (hlowq hcbq).2
  have hlow_m := (hlowδ hcbδ).1
  have hlog_up : ((m : ℝ) * (θ m) ^ 2)⁻¹ * Real.log (p m) ≤ -rateFun (s * θ m) / (θ m) ^ 2 := by
    have hlog := Real.log_le_log hp_pos (hupm hm1 hp_pos)
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog
      (inv_nonneg.mpr (mul_pos hm_pos (sq_pos_of_pos hθm)).le)
    rwa [show ((m : ℝ) * (θ m) ^ 2)⁻¹ * (-(m : ℝ) * rateFun (s * θ m)) =
      -rateFun (s * θ m) / (θ m) ^ 2 by field_simp [hm_pos.ne', hθm.ne']] at hmul
  have h1u : 1 - s * (1 + δ) * θ m ≠ 0 := by
    rcases hs with rfl | rfl <;> nlinarith
  have hlog_low : L δ m + ((m : ℝ) * (θ m) ^ 2)⁻¹ * Real.log (1 / 2) ≤
      ((m : ℝ) * (θ m) ^ 2)⁻¹ * Real.log (p m) := by
    have hmul := mul_le_mul_of_nonneg_left hlow_m (inv_nonneg.mpr (sq_nonneg (θ m)))
    have hidL : (θ m ^ 2)⁻¹ * (-rateFun (s * ((1 + δ) * θ m)) -
        ((1 + δ) * θ m) * (δ * θ m) / (1 - s * (1 + δ) * θ m) + (m : ℝ)⁻¹ * Real.log (1 / 2)) =
        L δ m + ((m : ℝ) * (θ m) ^ 2)⁻¹ * Real.log (1 / 2) := by
      dsimp only [L]; field_simp [hm_pos.ne', hθm.ne', h1u, show (1 + δ : ℝ) ≠ 0 by linarith]
    have hidR : (θ m ^ 2)⁻¹ * ((m : ℝ)⁻¹ * Real.log (p m)) =
        ((m : ℝ) * (θ m) ^ 2)⁻¹ * Real.log (p m) := by field_simp [hm_pos.ne', hθm.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_lt] at hlog2; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_inv_mul_sq_log_gammaMeasure_ge {θ : ℕ → ℝ} (hθ_pos : ∀ᶠ m in atTop, 0 < θ m)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hmθ : Tendsto (fun m : ℕ ↦ (m : ℝ) * (θ m) ^ 2) atTop atTop) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) * (θ m) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ m) ≤ x}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  refine tendsto_inv_mul_sq_log_gammaMeasure_signed (-1) (Or.inr rfl) hθ_pos hθ_zero hmθ ?_ ?_
  · filter_upwards [hθ_pos] with m hθm hm1 _
    simpa using gammaMeasure_real_ge_le hm1 hθm.le
  · intro δ hδ0 _
    filter_upwards [eventually_ge_atTop 1, hθ_pos] with m hm1 hθm hcb
    have hcb' : (1 + θ m + δ * θ m) ^ 2 / ((m : ℝ) * (δ * θ m) ^ 2) ≤ 1 / 2 := by
      rwa [show 1 + θ m + δ * θ m = 1 - -1 * (1 + δ) * θ m by ring]
    obtain ⟨hlow, hp⟩ := inv_mul_log_gammaMeasure_ge_lower hm1 hθm.le (mul_pos hδ0 hθm) hcb'
    refine ⟨?_, hp⟩
    rwa [show -rateFun (-(θ m + δ * θ m)) - (θ m + δ * θ m) * (δ * θ m) / (1 + θ m + δ * θ m) =
      -rateFun (-1 * ((1 + δ) * θ m)) - ((1 + δ) * θ m) * (δ * θ m) /
        (1 - -1 * (1 + δ) * θ m) by
      rw [show θ m + δ * θ m = (1 + δ) * θ m by ring,
        show 1 + θ m + δ * θ m = 1 - -1 * (1 + δ) * θ m by ring,
        show -1 * ((1 + δ) * θ m) = -((1 + δ) * θ m) by ring]] at hlow

lemma tendsto_inv_mul_sq_log_gammaMeasure_gt {θ : ℕ → ℝ} (hθ_pos : ∀ᶠ m in atTop, 0 < θ m)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hmθ : Tendsto (fun m : ℕ ↦ (m : ℝ) * (θ m) ^ 2) atTop atTop) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) * (θ m) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m : ℝ) 1).real {x | (m : ℝ) * (1 + θ m) < x}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  refine (tendsto_inv_mul_sq_log_gammaMeasure_ge hθ_pos hθ_zero hmθ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  rw [gammaMeasure_real_Ioi_eq_Ici (Nat.cast_pos.mpr hm1) one_pos]

lemma tendsto_inv_mul_sq_log_gammaMeasure_le {θ : ℕ → ℝ} (hθ_pos : ∀ᶠ m in atTop, 0 < θ m)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hmθ : Tendsto (fun m : ℕ ↦ (m : ℝ) * (θ m) ^ 2) atTop atTop) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) * (θ m) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m : ℝ) 1).real {x | x ≤ (m : ℝ) * (1 - θ m)}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  refine tendsto_inv_mul_sq_log_gammaMeasure_signed 1 (Or.inl rfl) hθ_pos hθ_zero hmθ ?_ ?_
  · filter_upwards [hθ_pos, hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      m hθm hθ_half hm1 _
    simpa using gammaMeasure_real_le_le hm1 hθm.le (by linarith)
  · intro δ hδ0 hδ_half
    filter_upwards [eventually_ge_atTop 1, hθ_pos,
      hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm1 hθm hθ_half hcb
    have hcb' : (1 - θ m - δ * θ m) ^ 2 / ((m : ℝ) * (δ * θ m) ^ 2) ≤ 1 / 2 := by
      rwa [show 1 - θ m - δ * θ m = 1 - 1 * (1 + δ) * θ m by ring]
    obtain ⟨hlow, hp⟩ := inv_mul_log_gammaMeasure_le_lower hm1 hθm.le (mul_pos hδ0 hθm)
      (by nlinarith) hcb'
    refine ⟨?_, hp⟩
    rwa [show -rateFun (θ m + δ * θ m) - (θ m + δ * θ m) * (δ * θ m) / (1 - θ m - δ * θ m) =
      -rateFun (1 * ((1 + δ) * θ m)) - ((1 + δ) * θ m) * (δ * θ m) / (1 - 1 * (1 + δ) * θ m) by
      rw [show θ m + δ * θ m = (1 + δ) * θ m by ring,
        show 1 - θ m - δ * θ m = 1 - 1 * (1 + δ) * θ m by ring,
        show 1 * ((1 + δ) * θ m) = (1 + δ) * θ m by ring]] at hlow

lemma tendsto_inv_mul_sq_log_gammaMeasure_lt {θ : ℕ → ℝ} (hθ_pos : ∀ᶠ m in atTop, 0 < θ m)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hmθ : Tendsto (fun m : ℕ ↦ (m : ℝ) * (θ m) ^ 2) atTop atTop) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) * (θ m) ^ 2)⁻¹ *
        Real.log ((gammaMeasure (m : ℝ) 1).real {x | x < (m : ℝ) * (1 - θ m)}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  refine (tendsto_inv_mul_sq_log_gammaMeasure_le hθ_pos hθ_zero hmθ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  rw [gammaMeasure_real_Iio_eq_Iic (Nat.cast_pos.mpr hm1) one_pos]

/-! ### 4. `lem:intermediate-ld`: Intermediate Exponential Order-Statistic Deviations -/

private lemma ereal_coe_le_div_coe {a b : ℝ} {x : EReal} (hb : 0 < b) (hx : (a : EReal) ≤ x) :
    ((a / b : ℝ) : EReal) ≤ x / (b : EReal) := by
  cases x with
  | bot => exact absurd hx (by simp)
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; exact le_top
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp hx) hb.le)

private lemma ereal_coe_lt_div_coe {x : EReal} {a b : ℝ} (hb : 0 < b) :
    (a : EReal) < x / (b : EReal) → ((a * b : ℝ) : EReal) < x := by
  cases x with
  | bot => rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; simp
  | top => intro _; exact EReal.coe_lt_top _
  | coe y =>
    change (a : EReal) < ((y / b : ℝ) : EReal) → ((a * b : ℝ) : EReal) < (y : EReal)
    rw [EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, lt_div_iff₀ hb]; exact id

private lemma ereal_div_coe_lt_coe {x : EReal} {a b : ℝ} (hb : 0 < b) :
    x / (b : EReal) < (a : EReal) → x < ((a * b : ℝ) : EReal) := by
  cases x with
  | bot => intro _; exact EReal.bot_lt_coe _
  | top => rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; simp
  | coe y =>
    change ((y / b : ℝ) : EReal) < (a : EReal) → (y : EReal) < ((a * b : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, div_lt_iff₀ hb]; exact id

private lemma ereal_div_coe_le_coe {x : EReal} {a b : ℝ} (hb : 0 < b) (hx : x ≤ (a : EReal)) :
    x / (b : EReal) ≤ ((a / b : ℝ) : EReal) := by
  cases x with
  | bot =>
    rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)]; exact bot_le
  | top => exact absurd hx (by simp)
  | coe y =>
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp hx) hb.le)

private lemma ereal_neg_div_coe {x : EReal} {b : ℝ} (hb : 0 < b) :
    (-x) / (b : EReal) = -(x / (b : EReal)) := by
  cases x with
  | bot =>
    rw [EReal.neg_bot, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _),
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _), EReal.neg_bot]
  | top =>
    rw [EReal.neg_top, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _),
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _), EReal.neg_top]
  | coe y => change (((-y) / b : ℝ) : EReal) = ((-(y / b) : ℝ) : EReal); rw [neg_div]

lemma measureReal_decOrderStatFin_lt_le_exp_neg_mul_binaryKLDiv {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {b : ℝ} (hb : 0 < b) (hkb : (k : ℝ) / (n : ℝ) ≤ Real.exp (-b)) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {e : Fin n → ℝ | decOrderStatFin e k < b} ≤
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (Real.exp (-b))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j e ↦ if b ≤ e j then 1 else 0
  have hindep : iIndepFun X μ :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ expMeasure 1) (fun _ ↦ aemeasurable_id)).comp
      (fun _ x ↦ if b ≤ x then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X j) μ := fun j _ ↦
    ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
      (measurable_pi_apply j)).aemeasurable
  have hbdd : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ e ∂μ, X j e ∈ Set.Icc (0 : ℝ) 1 :=
    fun j _ ↦ ae_of_all _ fun e ↦ by dsimp only [X]; split_ifs <;> norm_num
  have hmean_j : ∀ j : Fin n, ∫ e, X j e ∂μ = Real.exp (-b) := fun j ↦ by
    have hev := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j
    have hpre : X j = ((fun e : Fin n → ℝ ↦ e j) ⁻¹' Set.Ici b).indicator 1 := by
      ext e; by_cases hbe : b ≤ e j <;> simp [X, hbe]
    rw [hpre, integral_indicator_one (measurableSet_Ici.preimage (measurable_pi_apply j)),
      hev.measureReal_preimage measurableSet_Ici.nullMeasurableSet]
    have hIci_eq : (expMeasure 1).real (Set.Ici b) = (expMeasure 1).real (Set.Ioi b) := by
      refine le_antisymm ?_ (measureReal_mono Set.Ioi_subset_Ici_self)
      have hsub : Set.Ici b ⊆ ({b} : Set ℝ) ∪ Set.Ioi b := fun x (hx : b ≤ x) ↦
        hx.eq_or_lt.elim (fun h ↦ Or.inl h.symm) Or.inr
      have h0 : (expMeasure 1).real {b} = 0 := by
        rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
      linarith [measureReal_mono (μ := expMeasure 1) hsub,
        measureReal_union_le (μ := expMeasure 1) {b} (Set.Ioi b)]
    rw [hIci_eq, measureReal_Ioi_expMeasure one_pos b,
      ite_eq_left_iff.mpr (fun h ↦ absurd hb.le h), one_mul]
  have hmean : ((Finset.univ : Finset (Fin n)).card : ℝ) * Real.exp (-b) ≤
      ∑ j ∈ (Finset.univ : Finset (Fin n)), ∫ e, X j e ∂μ := by
    simp [hmean_j]
  have hsub : {e : Fin n → ℝ | decOrderStatFin e k < b} ⊆
      {e : Fin n → ℝ | ∑ j ∈ (Finset.univ : Finset (Fin n)), X j e ≤
        ((k : ℝ) / (n : ℝ)) * (n : ℝ)} := fun e he ↦ by
    simp only [Set.mem_ofPred_eq] at he ⊢
    rw [decOrderStatFin_of_mem e hk1 hkn, TauCeti.orderStatistic_lt_iff] at he
    dsimp only at he
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ e j < b).card +
        (Finset.univ.filter fun j : Fin n ↦ b ≤ e j).card = n := by
      have h1 : ∀ j : Fin n, (if e j < b then 1 else 0) + (if b ≤ e j then 1 else 0) = 1 :=
        fun j ↦ by by_cases hjb : e j < b <;> simp [hjb, not_lt.mp]
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦ h1 j
      simpa [Finset.sum_add_distrib, Finset.sum_boole] using hsum
    have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ b ≤ e j).card < k := by omega
    have hsum_eq : ∑ j : Fin n, X j e =
        ((Finset.univ.filter fun j : Fin n ↦ b ≤ e j).card : ℝ) := by
      simp [X, Finset.sum_boole]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans hk1 hkn)
    rw [hsum_eq, div_mul_cancel₀ _ hn_pos.ne']
    exact (Nat.cast_lt.mpr hcard_lt).le
  have hch := hindep.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv hmeas hbdd (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)) hmean (by positivity) hkb
  simp only [Finset.card_univ, Fintype.card_fin] at hch
  exact (measureReal_mono (μ := μ) hsub).trans hch

lemma tendsto_mul_binaryKLDiv_intermediate {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {η : ℝ} (hη : 1 < η) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * InformationTheory.binaryKLDiv
        ((k n : ℝ) / (n : ℝ)) (η * (k n : ℝ) / (n : ℝ)) / (k n : ℝ))
      atTop (𝓝 (η - 1 - Real.log η)) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 - x) - Real.log (1 - η * x)
  have hf_deriv : HasDerivAt f (η - 1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - η * x)) (-η) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul η).const_sub 1).log (by norm_num)
    have hsub := h1.sub h2
    rwa [show -1 - -η = η - 1 by ring] at hsub
  have hslope : Tendsto (fun x : ℝ ↦ f x / x) (𝓝[≠] 0) (𝓝 (η - 1)) := by
    refine hf_deriv.tendsto_slope_zero.congr fun x ↦ ?_
    simp [f, smul_eq_mul, inv_mul_eq_div]
  have hcomb : Tendsto (fun x : ℝ ↦ -Real.log η + (1 - x) * (f x / x)) (𝓝[≠] 0)
      (𝓝 (η - 1 - Real.log η)) := by
    have h1x : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[≠] 0) (𝓝 1) := by
      have h : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 (0 : ℝ)) (𝓝 (1 - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hlim : -Real.log η + 1 * (η - 1) = η - 1 - Real.log η := by ring
    rw [← hlim]; exact tendsto_const_nhds.add (h1x.mul hslope)
  have hk2 := (isIntermediateSeq_iff.mp hk).2
  have hx_map : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk2
      (by filter_upwards [hk.eventually_le 1, eventually_gt_atTop 0] with n hk1 hn0
          exact Set.mem_compl_singleton_iff.mpr
            (div_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hn0)).ne')
  refine (hcomb.comp hx_map).congr' ?_
  filter_upwards [hk.eventually_le 1, eventually_gt_atTop 0,
    hk2.eventually (Iio_mem_nhds (inv_pos.mpr (zero_lt_one.trans hη)))] with n hk1 hn0 hx_lt
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  set x : ℝ := (k n : ℝ) / (n : ℝ)
  have hx_pos : 0 < x := div_pos hk_pos hn_pos
  have hηx_lt1 : η * x < 1 := by
    change x < η⁻¹ at hx_lt; rwa [← lt_div_iff₀' (zero_lt_one.trans hη), one_div]
  have hx_lt1 : x < 1 := lt_trans (lt_mul_of_one_lt_left hx_pos hη) hηx_lt1
  have hkl_eq : InformationTheory.binaryKLDiv x (η * k n / n) =
      x * (-Real.log η) + (1 - x) * f x := by
    rw [show η * (k n : ℝ) / (n : ℝ) = η * x by dsimp only [x]; ring,
      InformationTheory.binaryKLDiv_def,
      show x / (η * x) = η⁻¹ by field_simp [hx_pos.ne', (zero_lt_one.trans hη).ne'],
      Real.log_inv, Real.log_div (sub_pos.mpr hx_lt1).ne' (sub_pos.mpr hηx_lt1).ne']
  dsimp only [Function.comp_apply]; rw [hkl_eq]; dsimp only [x]; field_simp [hk_pos.ne', hn_pos.ne']

lemma intermediate_exp_orderStat_ld_of_eventually_le {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {lam : ℕ → ℝ} (hlam : ∀ᶠ n in atTop, 0 < lam n) {η r : ℝ} (hη : 1 < η)
    (hr : r < η - 1 - Real.log η) (hbd : ∀ᶠ n in atTop, lam n / (k n : ℝ) ≤ r) :
    (1 : EReal) < Filter.liminf (fun n : ℕ ↦
        (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
          {e : Fin n → ℝ | decOrderStatFin e (k n) <
            Real.log ((n : ℝ) / (k n : ℝ)) - Real.log η})) / ((lam n : ℝ) : EReal))
      atTop := by
  have hlim_pos : 0 < η - 1 - Real.log η := by
    linarith [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hη) hη.ne']
  let r₁ : ℝ := max r ((η - 1 - Real.log η) / 2)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (half_pos hlim_pos) (le_max_right _ _)
  have hr₁_lt : r₁ < η - 1 - Real.log η := max_lt hr (by linarith)
  let q₁ : ℝ := (r₁ + (η - 1 - Real.log η)) / 2
  have hq₁_gt : r₁ < q₁ := by dsimp only [q₁]; linarith
  have hq₁_lt : q₁ < η - 1 - Real.log η := by dsimp only [q₁]; linarith
  have hq₁_pos : 0 < q₁ := hr₁_pos.trans hq₁_gt
  have hk2 := (isIntermediateSeq_iff.mp hk).2
  have hkl_lim := tendsto_mul_binaryKLDiv_intermediate hk hη
  have hev : ∀ᶠ n : ℕ in atTop,
      ((q₁ / r₁ : ℝ) : EReal) ≤
        (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
          {e : Fin n → ℝ | decOrderStatFin e (k n) <
            Real.log ((n : ℝ) / (k n : ℝ)) - Real.log η})) / ((lam n : ℝ) : EReal) := by
    filter_upwards [hk.eventually_le 1, hk.eventually_lt, hlam,
      hk2.eventually (Iio_mem_nhds (inv_pos.mpr (zero_lt_one.trans hη))), hbd,
      hkl_lim.eventually (Ici_mem_nhds hq₁_lt)] with n hk1 hkn hlam_n hkn_η hbd_n hkl_n
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans hk1 hkn.le)
    have hη_pos : 0 < η := zero_lt_one.trans hη
    have hηkn : η * (k n : ℝ) < (n : ℝ) := by
      change (k n : ℝ) / (n : ℝ) < η⁻¹ at hkn_η
      have h1 : η * ((k n : ℝ) / (n : ℝ)) < 1 := by rwa [← lt_div_iff₀' hη_pos, one_div]
      rwa [mul_div_assoc', div_lt_one hn_pos] at h1
    set b : ℝ := Real.log ((n : ℝ) / (k n : ℝ)) - Real.log η
    have hb_eq : b = Real.log ((n : ℝ) / (η * (k n : ℝ))) := by
      dsimp only [b]
      rw [Real.log_div hn_pos.ne' hk_pos.ne', Real.log_div hn_pos.ne' (mul_pos hη_pos hk_pos).ne',
        Real.log_mul hη_pos.ne' hk_pos.ne']
      ring
    have hb_pos : 0 < b := by
      rw [hb_eq]; exact Real.log_pos ((one_lt_div (mul_pos hη_pos hk_pos)).mpr hηkn)
    have hexp_b : Real.exp (-b) = η * (k n : ℝ) / (n : ℝ) := by
      rw [hb_eq, Real.exp_neg, Real.exp_log (div_pos hn_pos (mul_pos hη_pos hk_pos)), inv_div]
    have hkb : (k n : ℝ) / (n : ℝ) ≤ Real.exp (-b) := by
      rw [hexp_b]; gcongr; exact le_mul_of_one_le_left hk_pos.le hη.le
    have hprob := measureReal_decOrderStatFin_lt_le_exp_neg_mul_binaryKLDiv hk1 hkn.le hb_pos hkb
    rw [hexp_b] at hprob
    set D : ℝ := InformationTheory.binaryKLDiv ((k n : ℝ) / (n : ℝ)) (η * (k n : ℝ) / (n : ℝ))
    have hprob_enn : μ {e : Fin n → ℝ | decOrderStatFin e (k n) < b} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * D)) := by
      rw [← ofReal_measureReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal hprob
    have hlog_enn : ENNReal.log (μ {e : Fin n → ℝ | decOrderStatFin e (k n) < b}) ≤
        ((-(n : ℝ) * D : ℝ) : EReal) := calc
      ENNReal.log (μ {e : Fin n → ℝ | decOrderStatFin e (k n) < b})
          ≤ ENNReal.log (ENNReal.ofReal (Real.exp (-(n : ℝ) * D))) := ENNReal.log_monotone hprob_enn
      _ = ((-(n : ℝ) * D : ℝ) : EReal) := by
          rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
    have hneg_enn : (((n : ℝ) * D : ℝ) : EReal) ≤
        -ENNReal.log (μ {e : Fin n → ℝ | decOrderStatFin e (k n) < b}) := by
      have h1 := EReal.neg_le_neg_iff.mpr hlog_enn
      rwa [← EReal.coe_neg, neg_mul, neg_neg] at h1
    have hdiv_enn := ereal_coe_le_div_coe hlam_n hneg_enn
    have hrate_ge : q₁ / r₁ ≤ (n : ℝ) * D / lam n := by
      have hlam_k : lam n / (k n : ℝ) ≤ r₁ := hbd_n.trans (le_max_left _ _)
      have hlam_k_pos : 0 < lam n / (k n : ℝ) := div_pos hlam_n hk_pos
      rw [show (n : ℝ) * D / lam n = ((n : ℝ) * D / (k n : ℝ)) / (lam n / (k n : ℝ)) by
        field_simp [hk_pos.ne', hlam_n.ne']]
      exact (div_le_div_of_nonneg_left hq₁_pos.le hlam_k_pos hlam_k).trans
        (div_le_div_of_nonneg_right hkl_n hlam_k_pos.le)
    exact (EReal.coe_le_coe_iff.mpr hrate_ge).trans hdiv_enn
  exact (EReal.coe_lt_coe_iff.mpr ((one_lt_div hr₁_pos).mpr hq₁_gt)).trans_le
    (Filter.le_liminf_of_le (by isBoundedDefault) hev)

lemma intermediate_exp_orderStat_ld {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {lam : ℕ → ℝ} (hlam : ∀ᶠ n in atTop, 0 < lam n) {η : ℝ} (hη : 1 < η)
    (hlim : Filter.limsup (fun n : ℕ ↦ ((lam n / (k n : ℝ) : ℝ) : EReal)) atTop <
      ((η - 1 - Real.log η : ℝ) : EReal)) :
    (1 : EReal) < Filter.liminf (fun n : ℕ ↦
        (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
          {e : Fin n → ℝ | decOrderStatFin e (k n) <
            Real.log ((n : ℝ) / (k n : ℝ)) - Real.log η})) / ((lam n : ℝ) : EReal))
      atTop := by
  let L : ℝ := η - 1 - Real.log η
  obtain ⟨r, hr_gt, hr_lt⟩ :
      ∃ r : ℝ, Filter.limsup (fun n : ℕ ↦ ((lam n / (k n : ℝ) : ℝ) : EReal)) atTop < (r : EReal) ∧
        r < L := by
    cases h : Filter.limsup (fun n : ℕ ↦ ((lam n / (k n : ℝ) : ℝ) : EReal)) atTop with
    | bot => exact ⟨L - 1, EReal.bot_lt_coe _, by linarith⟩
    | top => rw [h] at hlim; exact absurd hlim (not_lt_of_ge le_top)
    | coe c =>
      rw [h, EReal.coe_lt_coe_iff] at hlim
      exact ⟨(c + L) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
  have hbd : ∀ᶠ n in atTop, lam n / (k n : ℝ) ≤ r :=
    (Filter.eventually_lt_of_limsup_lt hr_gt).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
  exact intermediate_exp_orderStat_ld_of_eventually_le hk hlam hη hr_lt hbd

lemma intermediate_exp_orderStat_ld_real {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {lam : ℕ → ℝ} (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hO : ∃ C : ℝ, ∀ᶠ n in atTop, lam n ≤ C * (k n : ℝ)) {η : ℝ} (hη : 1 < η)
    (hlim : Filter.limsup (fun n : ℕ ↦ lam n / (k n : ℝ)) atTop < η - 1 - Real.log η) :
    (1 : EReal) < Filter.liminf (fun n : ℕ ↦
        (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
          {e : Fin n → ℝ | decOrderStatFin e (k n) <
            Real.log ((n : ℝ) / (k n : ℝ)) - Real.log η})) / ((lam n : ℝ) : EReal))
      atTop := by
  obtain ⟨C, hC⟩ := hO
  have hBdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ lam n / (k n : ℝ)) := by
    refine ⟨max C 0, eventually_map.mpr ?_⟩
    filter_upwards [hC, hk.eventually_le 1] with n hn hk1
    exact ((div_le_iff₀ (Nat.cast_pos.mpr hk1)).mpr hn).trans (le_max_left _ _)
  let r : ℝ := (Filter.limsup (fun n ↦ lam n / (k n : ℝ)) atTop + (η - 1 - Real.log η)) / 2
  have hbd : ∀ᶠ n in atTop, lam n / (k n : ℝ) ≤ r :=
    (Filter.eventually_lt_of_limsup_lt (by dsimp only [r]; linarith) hBdd).mono fun _ h ↦ h.le
  exact intermediate_exp_orderStat_ld_of_eventually_le hk hlam hη (by dsimp only [r]; linarith) hbd

lemma exists_eta_intermediate_exp_orderStat_ld {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {lam : ℕ → ℝ} (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (hO : ∃ C : ℝ, ∀ᶠ n in atTop, lam n ≤ C * (k n : ℝ)) :
    ∃ η : ℝ, 1 < η ∧
      (1 : EReal) < Filter.liminf (fun n : ℕ ↦
          (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
            {e : Fin n → ℝ | decOrderStatFin e (k n) <
              Real.log ((n : ℝ) / (k n : ℝ)) - Real.log η})) / ((lam n : ℝ) : EReal))
        atTop := by
  obtain ⟨C, hC⟩ := hO
  let C₀ : ℝ := max C 0
  let η : ℝ := 2 * (C₀ + Real.log 2 + 2)
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hη_gt1 : 1 < η := by dsimp only [η]; linarith
  have hlog_bd : Real.log η ≤ Real.log 2 + η / 2 - 1 := by
    have hη_pos : 0 < η / 2 := by dsimp only [η]; linarith
    have h1 := Real.log_le_sub_one_of_pos hη_pos
    rw [show η = 2 * (η / 2) by ring, Real.log_mul two_ne_zero hη_pos.ne']; linarith
  have hr_lt : C₀ < η - 1 - Real.log η := by
    have : η / 2 = C₀ + Real.log 2 + 2 := by dsimp only [η]; ring
    linarith
  have hbd : ∀ᶠ n in atTop, lam n / (k n : ℝ) ≤ C₀ := by
    filter_upwards [hC, hk.eventually_le 1] with n hn hk1
    exact ((div_le_iff₀ (Nat.cast_pos.mpr hk1)).mpr hn).trans (le_max_left _ _)
  exact ⟨η, hη_gt1, intermediate_exp_orderStat_ld_of_eventually_le hk hlam hη_gt1 hr_lt hbd⟩

lemma intermediate_exp_orderStat_ld_of_littleO {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {lam : ℕ → ℝ} (hlam : ∀ᶠ n in atTop, 0 < lam n)
    (ho : Tendsto (fun n ↦ lam n / (k n : ℝ)) atTop (𝓝 0)) {η : ℝ} (hη : 1 < η) :
    (1 : EReal) < Filter.liminf (fun n : ℕ ↦
        (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1)
          {e : Fin n → ℝ | decOrderStatFin e (k n) <
            Real.log ((n : ℝ) / (k n : ℝ)) - Real.log η})) / ((lam n : ℝ) : EReal))
      atTop := by
  have hlim_pos : 0 < η - 1 - Real.log η := by
    linarith [Real.log_lt_sub_one_of_pos (zero_lt_one.trans hη) hη.ne']
  have hbd : ∀ᶠ n in atTop, lam n / (k n : ℝ) ≤ (η - 1 - Real.log η) / 2 :=
    (ho.eventually (Iio_mem_nhds (half_pos hlim_pos))).mono fun _ h ↦ h.le
  exact intermediate_exp_orderStat_ld_of_eventually_le hk hlam hη (by linarith) hbd

/-! ### 5. `cor:conditioning`: General Asymptotic Conditioning Lemma -/

private lemma ereal_limsup_neg (f : ℕ → EReal) :
    Filter.limsup (fun n ↦ -f n) atTop = -Filter.liminf f atTop := by
  refine le_antisymm ?_ (EReal.neg_le_neg_iff.mp ?_)
  · rw [Filter.limsup_le_iff]; intro y hy
    have hy' : -y < Filter.liminf f atTop := by
      have h := EReal.neg_lt_neg_iff.mpr hy; rwa [neg_neg] at h
    exact (Filter.eventually_lt_of_lt_liminf hy').mono fun _ hn ↦ by
      have h := EReal.neg_lt_neg_iff.mpr hn; rwa [neg_neg] at h
  · rw [neg_neg, Filter.le_liminf_iff]; intro y hy
    have hy' : Filter.limsup (fun n ↦ -f n) atTop < -y := by
      have h := EReal.neg_lt_neg_iff.mpr hy; rwa [neg_neg] at h
    exact (Filter.eventually_lt_of_limsup_lt hy').mono fun _ hn ↦ by
      have h := EReal.neg_lt_neg_iff.mpr hn; rwa [neg_neg, neg_neg] at h

private lemma ereal_liminf_neg (f : ℕ → EReal) :
    Filter.liminf (fun n ↦ -f n) atTop = -Filter.limsup f atTop := by
  have h := ereal_limsup_neg (fun n ↦ -f n)
  simp only [neg_neg] at h; rw [h, neg_neg]

lemma tendsto_measure_one_of_compl_ld {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : (n : ℕ) → Set (Ω n)} (hG : ∀ n, MeasurableSet (G n))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    (hGc : (1 : EReal) < Filter.liminf (fun n ↦ (-ENNReal.log (P n (G n)ᶜ)) / ((lam n : ℝ) : EReal))
      atTop) :
    Tendsto (fun n ↦ P n (G n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (P n).real (G n)) atTop (𝓝 1) := by
  have hcompl_le : ∀ᶠ n in atTop, P n (G n)ᶜ ≤ ENNReal.ofReal (Real.exp (-lam n)) := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hGc, hlam.eventually_gt_atTop 0] with
      n hlt hlam_n
    have h1 := ereal_coe_lt_div_coe hlam_n hlt; rw [one_mul] at h1
    have h2 : ENNReal.log (P n (G n)ᶜ) < ((-lam n : ℝ) : EReal) := by
      have hneg := EReal.neg_lt_neg_iff.mpr h1; rwa [neg_neg, ← EReal.coe_neg] at hneg
    rw [← Real.log_exp (-lam n), ← ENNReal.log_ofReal_of_pos (Real.exp_pos _),
      ENNReal.log_lt_log_iff] at h2
    exact h2.le
  have hexp_zero : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-lam n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlam))
  have hcompl_enn_zero : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ zero_le) hcompl_le
  have hcompl_real_zero : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0) :=
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hcompl_enn_zero).congr
      fun n ↦ (measureReal_def _ _).symm
  have hG_real_one : Tendsto (fun n ↦ (P n).real (G n)) atTop (𝓝 1) := by
    have heq : (fun n ↦ (P n).real (G n)) = fun n ↦ 1 - (P n).real (G n)ᶜ := funext fun n ↦ by
      rw [measureReal_compl (hG n), probReal_univ]; ring
    rw [heq]; simpa using tendsto_const_nhds.sub hcompl_real_zero
  have hG_one : Tendsto (fun n ↦ P n (G n)) atTop (𝓝 1) := by
    have hof := ENNReal.tendsto_ofReal hG_real_one
    rw [ENNReal.ofReal_one] at hof
    exact hof.congr fun n ↦ ofReal_measureReal (measure_ne_top _ _)
  exact ⟨hG_one, hG_real_one⟩

lemma limsup_log_div_le_neg_one_of_cond {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A G : (n : ℕ) → Set (Ω n)} (hG : ∀ n, MeasurableSet (G n))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    (hGc : (1 : EReal) < Filter.liminf (fun n ↦ (-ENNReal.log (P n (G n)ᶜ)) / ((lam n : ℝ) : EReal))
      atTop)
    (hcond : Filter.limsup (fun n ↦ ENNReal.log (cond (P n) (G n) (A n)) / ((lam n : ℝ) : EReal))
      atTop ≤ -1) :
    Filter.limsup (fun n ↦ ENNReal.log (P n (A n)) / ((lam n : ℝ) : EReal)) atTop ≤ -1 := by
  have hreal : ∀ x : ℝ, -1 < x → ∀ᶠ n in atTop,
      ENNReal.log (P n (A n)) / ((lam n : ℝ) : EReal) < (x : EReal) := by
    intro x hx
    let r₀ : ℝ := (-1 + x) / 2
    let r₁ : ℝ := min r₀ 0
    let s₀ : ℝ := (-1 + r₁) / 2
    have hr₀_lt : r₀ < x := by dsimp only [r₀]; linarith
    have hr₁_gt : -1 < r₁ := lt_min (by dsimp only [r₀]; linarith) (by norm_num)
    have hs₀_gt : -1 < s₀ := by dsimp only [s₀]; linarith
    have hs₀_lt_r₀ : s₀ < r₀ := (by dsimp only [s₀]; linarith : s₀ < r₁).trans_le (min_le_left _ _)
    have hlog2_lim : Tendsto (fun n ↦ Real.log 2 / lam n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := Real.log 2)).div_atTop hlam
    filter_upwards [Filter.eventually_lt_of_lt_liminf hGc,
      Filter.eventually_lt_of_limsup_lt
        (hcond.trans_lt (EReal.coe_lt_coe_iff.mpr hs₀_gt : ((-1 : ℝ) : EReal) < (s₀ : EReal))),
      hlam.eventually_gt_atTop 0,
      hlog2_lim.eventually (Iic_mem_nhds (sub_pos.mpr hs₀_lt_r₀))] with
      n hGc_n hcond_n hlam_n hlog2_n
    have hcompl_le : P n (G n)ᶜ ≤ ENNReal.ofReal (Real.exp (s₀ * lam n)) := by
      have h1 := ereal_coe_lt_div_coe hlam_n hGc_n; rw [one_mul] at h1
      have h2 : ENNReal.log (P n (G n)ᶜ) < ((-lam n : ℝ) : EReal) := by
        have hneg := EReal.neg_lt_neg_iff.mpr h1; rwa [neg_neg, ← EReal.coe_neg] at hneg
      rw [← Real.log_exp (-lam n), ← ENNReal.log_ofReal_of_pos (Real.exp_pos _),
        ENNReal.log_lt_log_iff] at h2
      exact h2.le.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith)))
    have hcond_le : cond (P n) (G n) (A n) ≤ ENNReal.ofReal (Real.exp (s₀ * lam n)) := by
      have h1 := ereal_div_coe_lt_coe hlam_n hcond_n
      rw [← Real.log_exp (s₀ * lam n), ← ENNReal.log_ofReal_of_pos (Real.exp_pos _),
        ENNReal.log_lt_log_iff] at h1
      exact h1.le
    have hPA_le : P n (A n) ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (s₀ * lam n)) := by
      have hGA : P n (G n ∩ A n) ≤ cond (P n) (G n) (A n) := by
        rw [← cond_mul_eq_inter (hG n) (A n) (P n)]
        exact mul_le_of_le_one_right zero_le prob_le_one
      calc P n (A n) ≤ P n ((G n ∩ A n) ∪ (G n)ᶜ) := measure_mono fun _ hω ↦
            (em (_ ∈ G n)).elim (fun h ↦ Or.inl ⟨h, hω⟩) Or.inr
        _ ≤ P n (G n ∩ A n) + P n (G n)ᶜ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (Real.exp (s₀ * lam n)) + ENNReal.ofReal (Real.exp (s₀ * lam n)) :=
            add_le_add (hGA.trans hcond_le) hcompl_le
        _ = (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (s₀ * lam n)) := (two_mul _).symm
    have hlog_PA : ENNReal.log (P n (A n)) ≤ ((Real.log 2 + s₀ * lam n : ℝ) : EReal) := calc
      ENNReal.log (P n (A n)) ≤ ENNReal.log ((2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (s₀ * lam n))) :=
        ENNReal.log_monotone hPA_le
      _ = ENNReal.log (2 : ℝ≥0∞) + ENNReal.log (ENNReal.ofReal (Real.exp (s₀ * lam n))) :=
        ENNReal.log_mul_add
      _ = ((Real.log 2 + s₀ * lam n : ℝ) : EReal) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ENNReal.log_ofReal_of_pos two_pos, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
          Real.log_exp]; rfl
    have hdiv := ereal_div_coe_le_coe hlam_n hlog_PA
    rw [show (Real.log 2 + s₀ * lam n) / lam n = Real.log 2 / lam n + s₀ by
      field_simp [hlam_n.ne']] at hdiv
    exact hdiv.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith [hlog2_n]))
  rw [Filter.limsup_le_iff]; intro b hb
  cases b with
  | bot => exact absurd hb (by simp)
  | top => exact (hreal 0 (by norm_num)).mono fun _ h ↦ h.trans (EReal.coe_lt_top _)
  | coe x => exact hreal x (EReal.coe_lt_coe_iff.mp hb)

lemma liminf_log_div_ge_neg_one_of_cond {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A G : (n : ℕ) → Set (Ω n)} (hG : ∀ n, MeasurableSet (G n))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    (hGc : (1 : EReal) < Filter.liminf (fun n ↦ (-ENNReal.log (P n (G n)ᶜ)) / ((lam n : ℝ) : EReal))
      atTop)
    (hcond : (-1 : EReal) ≤ Filter.liminf
      (fun n ↦ ENNReal.log (cond (P n) (G n) (A n)) / ((lam n : ℝ) : EReal)) atTop) :
    (-1 : EReal) ≤ Filter.liminf (fun n ↦ ENNReal.log (P n (A n)) / ((lam n : ℝ) : EReal))
      atTop := by
  have hreal : ∀ x : ℝ, x < -1 → ∀ᶠ n in atTop,
      (x : EReal) < ENNReal.log (P n (A n)) / ((lam n : ℝ) : EReal) := by
    intro x hx
    let r₀ : ℝ := (x + (-1)) / 2
    let s₀ : ℝ := (r₀ + (-1)) / 2
    have hr₀_gt : x < r₀ := by dsimp only [r₀]; linarith
    have hs₀_gt : r₀ < s₀ := by dsimp only [s₀, r₀]; linarith
    have hs₀_lt : s₀ < -1 := by dsimp only [s₀, r₀]; linarith
    have hG_one := (tendsto_measure_one_of_compl_ld hG hlam hGc).1
    have hloghalf_lim : Tendsto (fun n ↦ Real.log (1 / 2) / lam n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := Real.log (1 / 2))).div_atTop hlam
    filter_upwards [Filter.eventually_lt_of_lt_liminf
        ((EReal.coe_lt_coe_iff.mpr hs₀_lt : (s₀ : EReal) < ((-1 : ℝ) : EReal)).trans_le hcond),
      hlam.eventually_gt_atTop 0,
      hG_one.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1)),
      hloghalf_lim.eventually (Ici_mem_nhds (sub_neg.mpr hs₀_gt))] with
      n hcond_n hlam_n hGn_half hlog_n
    have hcond_ge : ENNReal.ofReal (Real.exp (s₀ * lam n)) ≤ cond (P n) (G n) (A n) := by
      have h1 := ereal_coe_lt_div_coe hlam_n hcond_n
      rw [← Real.log_exp (s₀ * lam n), ← ENNReal.log_ofReal_of_pos (Real.exp_pos _),
        ENNReal.log_lt_log_iff] at h1
      exact h1.le
    have hPA_ge : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (s₀ * lam n)) ≤ P n (A n) := by
      have h12 : ENNReal.ofReal (1 / 2) ≤ P n (G n) := by
        rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]
        simpa using hGn_half.le
      calc ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (s₀ * lam n))
          ≤ P n (G n) * cond (P n) (G n) (A n) := mul_le_mul' h12 hcond_ge
        _ = cond (P n) (G n) (A n) * P n (G n) := mul_comm _ _
        _ = P n (G n ∩ A n) := cond_mul_eq_inter (hG n) (A n) (P n)
        _ ≤ P n (A n) := measure_mono Set.inter_subset_right
    have hlog_PA : ((Real.log (1 / 2) + s₀ * lam n : ℝ) : EReal) ≤ ENNReal.log (P n (A n)) := calc
      ((Real.log (1 / 2) + s₀ * lam n : ℝ) : EReal)
          = ENNReal.log (ENNReal.ofReal (1 / 2)) +
              ENNReal.log (ENNReal.ofReal (Real.exp (s₀ * lam n))) := by
        rw [ENNReal.log_ofReal_of_pos (by norm_num), ENNReal.log_ofReal_of_pos (Real.exp_pos _),
          Real.log_exp]; rfl
      _ = ENNReal.log (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.exp (s₀ * lam n))) :=
        ENNReal.log_mul_add.symm
      _ ≤ ENNReal.log (P n (A n)) := ENNReal.log_monotone hPA_ge
    have hdiv := ereal_coe_le_div_coe hlam_n hlog_PA
    rw [show (Real.log (1 / 2) + s₀ * lam n) / lam n = Real.log (1 / 2) / lam n + s₀ by
      field_simp [hlam_n.ne']] at hdiv
    exact (EReal.coe_lt_coe_iff.mpr (by linarith [hlog_n, hr₀_gt])).trans_le hdiv
  rw [Filter.le_liminf_iff]; intro b hb
  cases b with
  | bot => exact (hreal (-2) (by norm_num)).mono fun _ h ↦ (EReal.bot_lt_coe _).trans h
  | top => exact absurd hb (by simp)
  | coe x => exact hreal x (EReal.coe_lt_coe_iff.mp hb)

private lemma ereal_limsup_neg_div_coe {f : ℕ → EReal} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) :
    Filter.limsup (fun n ↦ (-f n) / ((lam n : ℝ) : EReal)) atTop =
      -Filter.liminf (fun n ↦ f n / ((lam n : ℝ) : EReal)) atTop := by
  rw [← ereal_limsup_neg]
  exact Filter.limsup_congr ((hlam.eventually_gt_atTop 0).mono fun _ hn ↦ ereal_neg_div_coe hn)

private lemma ereal_liminf_neg_div_coe {f : ℕ → EReal} {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) :
    Filter.liminf (fun n ↦ (-f n) / ((lam n : ℝ) : EReal)) atTop =
      -Filter.limsup (fun n ↦ f n / ((lam n : ℝ) : EReal)) atTop := by
  rw [← ereal_liminf_neg]
  exact Filter.liminf_congr ((hlam.eventually_gt_atTop 0).mono fun _ hn ↦ ereal_neg_div_coe hn)

lemma liminf_neg_log_div_ge_one_of_cond {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A G : (n : ℕ) → Set (Ω n)} (hG : ∀ n, MeasurableSet (G n))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    (hGc : (1 : EReal) < Filter.liminf (fun n ↦ (-ENNReal.log (P n (G n)ᶜ)) / ((lam n : ℝ) : EReal))
      atTop)
    (hcond : (1 : EReal) ≤ Filter.liminf
      (fun n ↦ (-ENNReal.log (cond (P n) (G n) (A n))) / ((lam n : ℝ) : EReal)) atTop) :
    (1 : EReal) ≤ Filter.liminf
      (fun n ↦ (-ENNReal.log (P n (A n))) / ((lam n : ℝ) : EReal)) atTop := by
  have hcond' : Filter.limsup
      (fun n ↦ ENNReal.log (cond (P n) (G n) (A n)) / ((lam n : ℝ) : EReal)) atTop ≤ -1 := by
    have heq := ereal_limsup_neg_div_coe (f := fun n ↦ -ENNReal.log (cond (P n) (G n) (A n))) hlam
    simp only [neg_neg] at heq; rw [heq]
    exact EReal.neg_le_neg_iff.mpr hcond
  have hres := limsup_log_div_le_neg_one_of_cond hG hlam hGc hcond'
  rw [ereal_liminf_neg_div_coe hlam]
  have hneg := EReal.neg_le_neg_iff.mpr hres
  rwa [show -(-1 : EReal) = (1 : EReal) by norm_num] at hneg

lemma limsup_neg_log_div_le_one_of_cond {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A G : (n : ℕ) → Set (Ω n)} (hG : ∀ n, MeasurableSet (G n))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    (hGc : (1 : EReal) < Filter.liminf (fun n ↦ (-ENNReal.log (P n (G n)ᶜ)) / ((lam n : ℝ) : EReal))
      atTop)
    (hcond : Filter.limsup
      (fun n ↦ (-ENNReal.log (cond (P n) (G n) (A n))) / ((lam n : ℝ) : EReal)) atTop ≤ 1) :
    Filter.limsup (fun n ↦ (-ENNReal.log (P n (A n))) / ((lam n : ℝ) : EReal)) atTop ≤ 1 := by
  have hcond' : (-1 : EReal) ≤ Filter.liminf
      (fun n ↦ ENNReal.log (cond (P n) (G n) (A n)) / ((lam n : ℝ) : EReal)) atTop := by
    have heq := ereal_liminf_neg_div_coe (f := fun n ↦ -ENNReal.log (cond (P n) (G n) (A n))) hlam
    simp only [neg_neg] at heq; rw [heq]
    exact EReal.neg_le_neg_iff.mpr hcond
  have hres := liminf_log_div_ge_neg_one_of_cond hG hlam hGc hcond'
  rw [ereal_limsup_neg_div_coe hlam]
  have hneg := EReal.neg_le_neg_iff.mpr hres
  rwa [show -(-1 : EReal) = (1 : EReal) by norm_num] at hneg

lemma tendsto_neg_log_div_of_cond {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A G : (n : ℕ) → Set (Ω n)} (hG : ∀ n, MeasurableSet (G n))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    (hGc : (1 : EReal) < Filter.liminf (fun n ↦ (-ENNReal.log (P n (G n)ᶜ)) / ((lam n : ℝ) : EReal))
      atTop)
    (hcond : Tendsto (fun n ↦ (-ENNReal.log (cond (P n) (G n) (A n))) / ((lam n : ℝ) : EReal))
      atTop (𝓝 (1 : EReal))) :
    Tendsto (fun n ↦ (-ENNReal.log (P n (A n))) / ((lam n : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) :=
  tendsto_of_le_liminf_of_limsup_le
    (liminf_neg_log_div_ge_one_of_cond hG hlam hGc hcond.liminf_eq.ge)
    (limsup_neg_log_div_le_one_of_cond hG hlam hGc hcond.limsup_eq.le)

/-! ### 6. `lem:bin-lower`: Stirling–KL Binomial Point-Mass Lower Bound -/

lemma binomial_real_singleton_ge_exp_neg_binaryKLDiv {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (Real.exp (-1 / 6) / Real.sqrt (2 * Real.pi * (k : ℝ))) *
        Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (p : ℝ)) ≤
      (ProbabilityTheory.binomial n p).real {k} := by
  let r : ℕ := n - k
  have hn1 : 1 ≤ n := hk1.trans hkn.le
  have hr1 : 1 ≤ r := Nat.sub_pos_of_lt hkn
  have hkr : k + r = n := Nat.add_sub_cancel' hkn.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let S : ℕ → ℝ := fun a ↦ Real.log (Stirling.stirlingSeq a / √Real.pi)
  have hfac_log : ∀ {a : ℕ}, 1 ≤ a →
      Real.log (Nat.factorial a : ℝ) = S a + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (a : ℝ)) +
        (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) := fun {a} ha ↦ by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hst_pos : 0 < Stirling.stirlingSeq a := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ha; exact Stirling.stirlingSeq'_pos j
    have hlog_div : S a = Real.log (Stirling.stirlingSeq a) - Real.log √Real.pi :=
      Real.log_div hst_pos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hlog_div, Stirling.log_stirlingSeq_formula a, Real.log_sqrt Real.pi_pos.le,
      Real.log_mul (by norm_num) ha_pos.ne', Real.log_mul (by positivity) ha_pos.ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne',
      Real.log_div ha_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hchoose_real : (n.choose k : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial r : ℝ)) := by
    have hnat : n.choose k * (Nat.factorial k * Nat.factorial r) = Nat.factorial n := by
      simpa [r, mul_assoc] using Nat.choose_mul_factorial_mul_factorial hkn.le
    rw [eq_div_iff (by positivity)]; exact_mod_cast hnat
  have hSn : 0 ≤ S n := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hn1
  have hSk : S k ≤ 1 / (12 * (k : ℝ)) := Stirling.log_stirlingSeq_div_sqrt_pi_le hk1
  have hSr : S r ≤ 1 / (12 * (r : ℝ)) := Stirling.log_stirlingSeq_div_sqrt_pi_le hr1
  have hS_bound : -(1 / 6 : ℝ) ≤ S n - S k - S r := by
    have hk_le : 1 / (12 * (k : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1])
    have hr_le : 1 / (12 * (r : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr1])
    linarith
  have hsqrt_bound : -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (k : ℝ)) ≤
      (1 / 2 : ℝ) * (Real.log (2 * Real.pi * (n : ℝ)) - Real.log (2 * Real.pi * (k : ℝ)) -
        Real.log (2 * Real.pi * (r : ℝ))) := by
    have hlog_nr : 0 ≤ Real.log ((n : ℝ) / (r : ℝ)) :=
      Real.log_nonneg ((one_le_div hr_pos).mpr (by exact_mod_cast Nat.sub_le n k))
    rw [Real.log_div hn_pos.ne' hr_pos.ne'] at hlog_nr
    rw [Real.log_mul (by positivity) hn_pos.ne', Real.log_mul (by positivity) hr_pos.ne']
    linarith
  have hkl_id :
      ((n : ℝ) * Real.log (n : ℝ) - (k : ℝ) * Real.log (k : ℝ) - (r : ℝ) * Real.log (r : ℝ) -
          ((n : ℝ) - (k : ℝ) - (r : ℝ))) +
        ((k : ℝ) * Real.log (p : ℝ) + (r : ℝ) * Real.log (1 - (p : ℝ))) =
      -(n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (p : ℝ) := by
    have hnr : (n : ℝ) = (k : ℝ) + (r : ℝ) := by exact_mod_cast hkr.symm
    have h1kn : 1 - (k : ℝ) / (n : ℝ) = (r : ℝ) / (n : ℝ) := by
      rw [hnr]; field_simp [hn_pos.ne']; ring
    rw [InformationTheory.binaryKLDiv_def, h1kn,
      Real.log_div (div_pos hk_pos hn_pos).ne' hp0.ne',
      Real.log_div (div_pos hr_pos hn_pos).ne' h1p_pos.ne',
      Real.log_div hk_pos.ne' hn_pos.ne', Real.log_div hr_pos.ne' hn_pos.ne']
    have hid : -(n : ℝ) * ((k : ℝ) / (n : ℝ) * (Real.log (k : ℝ) - Real.log (n : ℝ) -
          Real.log (p : ℝ)) + (r : ℝ) / (n : ℝ) * (Real.log (r : ℝ) - Real.log (n : ℝ) -
          Real.log (1 - (p : ℝ)))) =
        -(k : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log (n : ℝ) + (k : ℝ) * Real.log (p : ℝ) -
          (r : ℝ) * Real.log (r : ℝ) + (r : ℝ) * Real.log (n : ℝ) +
          (r : ℝ) * Real.log (1 - (p : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [hid, hnr]; ring
  have hbin_pos : 0 < (ProbabilityTheory.binomial n p).real {k} := by
    rw [binomial_real_singleton]
    have : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn.le)
    positivity
  have hlog_lhs :
      Real.log ((Real.exp (-1 / 6) / Real.sqrt (2 * Real.pi * (k : ℝ))) *
          Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (p : ℝ))) =
        -(1 / 6 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * (k : ℝ)) -
          (n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (p : ℝ) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_exp, Real.log_sqrt (by positivity), Real.log_exp]; ring
  have hlog_rhs :
      Real.log ((ProbabilityTheory.binomial n p).real {k}) =
        (S n - S k - S r) +
          (1 / 2 : ℝ) * (Real.log (2 * Real.pi * (n : ℝ)) - Real.log (2 * Real.pi * (k : ℝ)) -
            Real.log (2 * Real.pi * (r : ℝ))) +
          ((n : ℝ) * Real.log (n : ℝ) - (k : ℝ) * Real.log (k : ℝ) - (r : ℝ) * Real.log (r : ℝ) -
            ((n : ℝ) - (k : ℝ) - (r : ℝ))) +
          ((k : ℝ) * Real.log (p : ℝ) + (r : ℝ) * Real.log (1 - (p : ℝ))) := by
    rw [binomial_real_singleton, show n - k = r from rfl, hchoose_real,
      Real.log_mul (by positivity) (pow_pos h1p_pos r).ne',
      Real.log_mul (by positivity) (pow_pos hp0 k).ne',
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hfac_log hn1, hfac_log hk1, hfac_log hr1]; ring
  rw [← Real.exp_log (by positivity :
      0 < (Real.exp (-1 / 6) / Real.sqrt (2 * Real.pi * (k : ℝ))) *
        Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (p : ℝ))),
    ← Real.exp_log hbin_pos]
  exact Real.exp_le_exp.mpr (by rw [hlog_lhs, hlog_rhs]; linarith [hS_bound, hsqrt_bound, hkl_id])

end Papers.arxiv_2609_31127
