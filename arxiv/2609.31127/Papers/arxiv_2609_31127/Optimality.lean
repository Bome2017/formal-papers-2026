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

public import Papers.arxiv_2609_31127.OptimalityCore

import PaperLib.Probability.Concentration.ChernoffKL
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Optimality of Rescaled Hill, Non-Scale-Invariance, and Conservativeness–Consistency Tradeoff

Formalizes the optimality upper bound (`thm:hill-optimality`), the non-scale-invariant
counterexample (`lem:non-scale-invariant`), and the conservativeness–consistency impossibility
corollary (`cor:conservativeness-consistency`) from Section 3 of Martijn Gösgens, Bart P. G. van
Parys, and Bert Zwart, *Large and Moderate Deviations for Conservative Tail-Index Estimation*
(`arXiv:2609.31127`), under standard Lean axioms.

## Main declarations

* `thm_hill_optimality`, `not_isConservativeAtRate_mul_rateFun_add`: Section 3 optimality bound
  (`\label{thm:hill-optimality}`) for scale-invariant estimators.
* `tendsto_log_div_log_of_isRegularlyVarying`,
  `measureReal_decOrderStatFin_gt_le_exp_neg_mul_binaryKLDiv`, `lem_non_scale_invariant`:
  non-scale-invariant counterexample (`\label{lem:non-scale-invariant}`).
* `cor_conservativeness_consistency_one_sided`, `cor_conservativeness_consistency`:
  conservativeness–consistency impossibility (`\label{cor:conservativeness-consistency}`).

## Source correspondence

Corresponds to `body.tex`: L479–608
(`\label{thm:hill-optimality}`), L614–644 (`\label{lem:non-scale-invariant}`), and L647–653
(`\label{cor:conservativeness-consistency}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2609_31127

/-! ### 1. Optimality of the Rescaled Hill Estimator (`\label{thm:hill-optimality}`) -/

private lemma ereal_div_coe_lt_coe {x : EReal} {a b : ℝ} (hb : 0 < b)
    (hx : x / (b : EReal) < (a : EReal)) : x < ((a * b : ℝ) : EReal) := by
  cases x with
  | bot => exact EReal.bot_lt_coe _
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hb) (EReal.coe_ne_top _)] at hx
    exact absurd hx (not_lt_of_ge le_top)
  | coe y =>
    have hy : ((y / b : ℝ) : EReal) < (a : EReal) := hx
    rw [EReal.coe_lt_coe_iff, div_lt_iff₀ hb] at hy; exact EReal.coe_lt_coe_iff.mpr hy

private lemma ereal_div_coe_le_div {A : EReal} {a b c : ℝ} (hAnn : 0 ≤ A) (ha : 0 ≤ a)
    (hA : A < (a : EReal)) (hb : 0 < b) (hc : 0 < c) (hcb : c ≤ b) :
    A / (b : EReal) ≤ ((a / c : ℝ) : EReal) := by
  have hAcoe : (A.toReal : EReal) = A := EReal.coe_toReal
    (ne_top_of_lt (hA.trans (EReal.coe_lt_top _))) (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hAnn))
  have hAr : A.toReal < a := by rwa [← hAcoe, EReal.coe_lt_coe_iff] at hA
  rw [← hAcoe]; exact EReal.coe_le_coe_iff.mpr
    ((div_le_div_of_nonneg_right hAr.le hb.le).trans (div_le_div_of_nonneg_left ha hc hcb))

/-- **Optimality of the rescaled Hill estimator (`\label{thm:hill-optimality}`)**:
any scale-invariant estimator achieving positive exceedance probability above `(1 - θ) * α` on
some NRV distribution cannot achieve conservative decay rate larger than
`k * rateFun θ + o(k)`. -/
theorem thm_hill_optimality {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {θ α : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    {U : ℝ → ℝ} (hU : IsTailQuantileClass U (1 / α))
    (hU_nrv : IsNormalizedRegularlyVarying U (1 / α))
    {αhat : (n : ℕ) → (Fin (k n) → ℝ) → ℝ≥0∞}
    (hmeas : ∀ n, Measurable (αhat n)) (hsi : ∀ n, IsScaleInvariant (k n) (αhat n))
    (hliminf : (0 : ℝ≥0∞) < Filter.liminf (fun n ↦
        (Measure.pi fun _ : Fin n ↦ rvLaw U)
          {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < αhat n (topOrderStats (k n) x)})
      atTop)
    {lam : ℕ → ℝ} (hcons : IsConservativeAtRate (fun n x ↦ αhat n (topOrderStats (k n) x)) lam) :
    Filter.limsup (fun n ↦ ((lam n / (k n : ℝ) : ℝ) : EReal)) atTop ≤
      ((rateFun θ : ℝ) : EReal) := by
  obtain ⟨hα', hU', hlimsup⟩ := thm_hill_optimality_witness hk hθ hα hU hU_nrv hmeas hsi hliminf
  rcases isConservativeAtRate_def _ _ |>.mp hcons with ⟨_, hlam, hrate⟩
  have hcons_U' := hrate ((1 - θ) * α) hα' (fun t : ℝ ↦ U (t ^ (1 / (1 - θ)))) hU'
  by_contra! hgt
  obtain ⟨r, hr_gt, hr_lt⟩ : ∃ r : ℝ, rateFun θ < r ∧
      (r : EReal) < Filter.limsup (fun n ↦ ((lam n / (k n : ℝ) : ℝ) : EReal)) atTop := by
    cases h : Filter.limsup (fun n ↦ ((lam n / (k n : ℝ) : ℝ) : EReal)) atTop with
    | bot => rw [h] at hgt; exact absurd hgt (not_lt_of_ge bot_le)
    | top => exact ⟨rateFun θ + 1, by linarith, EReal.coe_lt_top _⟩
    | coe c =>
      rw [h, EReal.coe_lt_coe_iff] at hgt
      exact ⟨(rateFun θ + c) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  let r₁ : ℝ := (rateFun θ + r) / 2
  have hr_pos : 0 < r := (rateFun_nonneg hθ.2).trans_lt hr_gt
  have hr₁_pos : 0 < r₁ := (rateFun_nonneg hθ.2).trans_lt (by dsimp only [r₁]; linarith)
  let _ : IsProbabilityMeasure (rvLaw fun t : ℝ ↦ U (t ^ (1 / (1 - θ)))) :=
    isProbabilityMeasure_rvLaw_of_monotoneOn hU'.monotoneOn
  have hev_base : ∀ᶠ n in atTop,
      1 ≤ k n ∧ 0 < lam n ∧
      (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw fun t : ℝ ↦ U (t ^ (1 / (1 - θ))))
        {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < αhat n (topOrderStats (k n) x)})) /
          ((k n : ℝ) : EReal) < (r₁ : EReal) := by
    filter_upwards [hk.eventually_le 1, hlam.eventually_gt_atTop 0,
      Filter.eventually_lt_of_limsup_lt (b := (r₁ : EReal))
        (hlimsup.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [r₁]; linarith)))]
      with n hk1 hlam_n hsup_n
    exact ⟨hk1, hlam_n, hsup_n⟩
  have hfreq_rate : ∃ᶠ n in atTop,
      (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw fun t : ℝ ↦ U (t ^ (1 / (1 - θ))))
        {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < αhat n (topOrderStats (k n) x)})) /
          ((lam n : ℝ) : EReal) ≤ ((r₁ / r : ℝ) : EReal) := by
    refine (hev_base.and_frequently
      (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hr_lt)).mono ?_
    rintro n ⟨⟨hk1, hlam_n, hsup_n⟩, hinf_n⟩
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have hlam_k : r * (k n : ℝ) < lam n := (lt_div_iff₀ hk_pos).mp (EReal.coe_lt_coe_iff.mp hinf_n)
    have hA_nn : 0 ≤ -ENNReal.log ((Measure.pi fun _ : Fin n ↦
        rvLaw fun t : ℝ ↦ U (t ^ (1 / (1 - θ))))
        {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < αhat n (topOrderStats (k n) x)}) :=
      EReal.neg_nonneg.mpr ((ENNReal.log_monotone prob_le_one).trans_eq ENNReal.log_one)
    have hle := ereal_div_coe_le_div hA_nn (mul_nonneg hr₁_pos.le hk_pos.le)
      (ereal_div_coe_lt_coe hk_pos hsup_n) hlam_n (mul_pos hr_pos hk_pos) hlam_k.le
    rwa [show (r₁ * (k n : ℝ)) / (r * (k n : ℝ)) = r₁ / r by
      field_simp [hk_pos.ne', hr_pos.ne']] at hle
  exact absurd (hcons_U'.trans (Filter.liminf_le_of_frequently_le hfreq_rate))
    (not_le_of_gt (EReal.coe_lt_coe_iff.mpr
      ((div_lt_one hr_pos).mpr (by dsimp only [r₁]; linarith))))

/-- Explicit negation form of `\label{thm:hill-optimality}`: no scale-invariant estimator
achieving positive exceedance probability above `(1 - θ) * α` on an NRV distribution can be
conservative at rate `k * (rateFun θ + δ)` for any `δ > 0`. -/
theorem not_isConservativeAtRate_mul_rateFun_add {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {θ α δ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α) (hδ : 0 < δ)
    {U : ℝ → ℝ} (hU : IsTailQuantileClass U (1 / α))
    (hU_nrv : IsNormalizedRegularlyVarying U (1 / α))
    {αhat : (n : ℕ) → (Fin (k n) → ℝ) → ℝ≥0∞}
    (hmeas : ∀ n, Measurable (αhat n)) (hsi : ∀ n, IsScaleInvariant (k n) (αhat n))
    (hliminf : (0 : ℝ≥0∞) < Filter.liminf (fun n ↦
        (Measure.pi fun _ : Fin n ↦ rvLaw U)
          {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < αhat n (topOrderStats (k n) x)})
      atTop) :
    ¬ IsConservativeAtRate (fun n x ↦ αhat n (topOrderStats (k n) x))
        (fun n ↦ (k n : ℝ) * (rateFun θ + δ)) := by
  intro hcons
  have hle := thm_hill_optimality hk hθ hα hU hU_nrv hmeas hsi hliminf hcons
  have hev : ∀ᶠ n in atTop, (((rateFun θ + δ : ℝ) : EReal)) ≤
      (((((k n : ℝ) * (rateFun θ + δ)) / (k n : ℝ) : ℝ) : EReal)) :=
    (hk.eventually_le 1).mono fun n hk1 ↦ by
      rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hk1).ne']
  have hlt := (Filter.le_limsup_of_frequently_le hev.frequently).trans hle
  rw [EReal.coe_le_coe_iff] at hlt; linarith

/-! ### 2. Non-Scale-Invariant Estimator (`\label{lem:non-scale-invariant}`) -/

/-- If `U` is monotone on `(1, ∞)` and regularly varying of index `ρ`, then
`log (U t) / log t → ρ` as `t → +∞`. -/
theorem tendsto_log_div_log_of_isRegularlyVarying {U : ℝ → ℝ} {ρ : ℝ}
    (hmono : MonotoneOn U (Set.Ioi 1)) (hU : Asymptotics.IsRegularlyVarying U ρ) :
    Tendsto (fun t : ℝ ↦ Real.log (U t) / Real.log t) atTop (𝓝 ρ) := by
  let L : ℝ → ℝ := fun t ↦ t ^ (-ρ) * tailRestrict U t
  have hL_meas : Measurable L :=
    (measurable_id.pow_const (-ρ)).mul (measurable_tailRestrict hmono)
  have hL : Asymptotics.IsSlowlyVarying L :=
    (Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hU).congr
      ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
        simp only [L, tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim])
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_atTop (1 : ℝ)).and (hU.1.and
    (((hL.tendsto_rpow_mul_atTop hL_meas (half_pos hε)).eventually (eventually_gt_atTop 1)).and
    ((hL.tendsto_rpow_neg_mul_nhds_zero hL_meas (half_pos hε)).eventually
      (Iio_mem_nhds zero_lt_one)))))
  refine ⟨N, fun t ht ↦ ?_⟩
  obtain ⟨ht1, hUt, htop, hzero⟩ := hN t ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlogt : 0 < Real.log t := Real.log_pos ht1
  have hLt : L t = t ^ (-ρ) * U t := by
    dsimp only [L]; rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h ht1).elim]
  have hLt_pos : 0 < L t := hLt ▸ mul_pos (Real.rpow_pos_of_pos ht0 _) hUt
  have hlog_hi : 0 < Real.log (t ^ (ε / 2) * L t) := Real.log_pos htop
  have hlog_lo : Real.log (t ^ (-(ε / 2)) * L t) < 0 :=
    Real.log_neg (mul_pos (Real.rpow_pos_of_pos ht0 _) hLt_pos) hzero
  have hlogL : Real.log (L t) = Real.log (U t) - ρ * Real.log t := by
    rw [hLt, Real.log_mul (Real.rpow_pos_of_pos ht0 _).ne' hUt.ne', Real.log_rpow ht0]; ring
  rw [Real.log_mul (Real.rpow_pos_of_pos ht0 _).ne' hLt_pos.ne', Real.log_rpow ht0,
    hlogL] at hlog_hi hlog_lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hlogt]; linarith,
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hlogt]; linarith⟩

/-- Upper-tail binary-KL Chernoff bound for exponential order statistics `decOrderStatFin e k`:
if `1 ≤ k ≤ n`, `0 < b`, and `exp (-b) ≤ k / n`, then
`P(decOrderStatFin e k > b) ≤ exp (-n * binaryKLDiv (k / n) (exp (-b)))`. -/
lemma measureReal_decOrderStatFin_gt_le_exp_neg_mul_binaryKLDiv {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {b : ℝ} (hb : 0 < b)
    (hkb : Real.exp (-b) ≤ (k : ℝ) / (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {e : Fin n → ℝ | b < decOrderStatFin e k} ≤
      Real.exp (-(n : ℝ) *
        InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (Real.exp (-b))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j e ↦ if b < e j then 1 else 0
  have hindep : iIndepFun X μ :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ expMeasure 1) (fun _ ↦ aemeasurable_id)).comp
      (fun _ x ↦ if b < x then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hmean_j : ∀ j : Fin n, ∫ e, X j e ∂μ = Real.exp (-b) := fun j ↦ by
    have hpre : X j = ((fun e : Fin n → ℝ ↦ e j) ⁻¹' Set.Ioi b).indicator 1 := by
      ext e; by_cases hbe : b < e j <;> simp [X, hbe]
    rw [hpre, integral_indicator_one (measurableSet_Ioi.preimage (measurable_pi_apply j)),
      (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j).measureReal_preimage
        measurableSet_Ioi.nullMeasurableSet,
      measureReal_Ioi_expMeasure one_pos b, ite_eq_left_iff.mpr (fun h ↦ absurd hb.le h), one_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans hk1 hkn)
  have hsub : {e : Fin n → ℝ | b < decOrderStatFin e k} ⊆
      {e : Fin n → ℝ | ((k : ℝ) / (n : ℝ)) * (n : ℝ) ≤ ∑ j : Fin n, X j e} := fun e he ↦ by
    simp only [Set.mem_ofPred_eq] at he ⊢
    rw [← not_le, decOrderStatFin_of_mem e hk1 hkn, TauCeti.orderStatistic_le_iff] at he
    dsimp only at he
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ e j ≤ b).card +
        (Finset.univ.filter fun j : Fin n ↦ b < e j).card = n := by
      simpa [Finset.sum_add_distrib, Finset.sum_boole] using Finset.sum_congr rfl
        fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
          show (if e j ≤ b then 1 else 0) + (if b < e j then 1 else 0) = 1 from by
            by_cases hjb : e j ≤ b <;> simp [hjb, not_le.mp]
    rw [show ∑ j : Fin n, X j e = ((Finset.univ.filter fun j : Fin n ↦ b < e j).card : ℝ) from by
      simp [X, Finset.sum_boole], div_mul_cancel₀ _ hn_pos.ne']
    exact Nat.cast_le.mpr (by omega)
  have hch := hindep.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv (s := Finset.univ)
    (fun j _ ↦ ((Measurable.ite measurableSet_Ioi measurable_const measurable_const).comp
      (measurable_pi_apply j)).aemeasurable)
    (fun j _ ↦ ae_of_all _ fun e ↦ by dsimp only [X]; split_ifs <;> norm_num)
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
    (by simp [hmean_j]) hkb ((div_le_one hn_pos).mpr (by exact_mod_cast hkn))
  simp only [Finset.card_univ, Fintype.card_fin] at hch
  exact (measureReal_mono (μ := μ) hsub).trans hch

private lemma tailRestrict_exp_decOrderStat_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {U : ℝ → ℝ} {e : Fin n → ℝ} (he : ∀ j, 0 < e j) :
    1 < Real.exp (decOrderStatFin e k) ∧
      tailRestrict U (Real.exp (decOrderStatFin e k)) = U (Real.exp (decOrderStatFin e k)) := by
  have h1 : 1 < Real.exp (decOrderStatFin e k) := by
    rw [decOrderStatFin_of_mem e hk1 hkn, TauCeti.orderStatistic_def]
    exact Real.one_lt_exp_iff.mpr (he _)
  exact ⟨h1, by rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]⟩

private lemma rvLaw_nonScaleInvariant_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {ε α₀ : ℝ}
    (hε1 : ε < 1) (hα₀ : 0 < α₀) {U : ℝ → ℝ} (hmono : MonotoneOn U (Set.Ioi 1)) :
    (Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal α₀ < nonScaleInvariantEstimator ε k n x} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {e : Fin n → ℝ | α₀ * Real.log (tailRestrict U (Real.exp (decOrderStatFin e k))) <
          (1 - ε) * Real.log ((n : ℝ) / (k : ℝ))} := by
  let idx : Fin k := ⟨k - 1, by omega⟩; let idxn : Fin n := ⟨k - 1, by omega⟩
  let c : ℝ := (1 - ε) * Real.log ((n : ℝ) / (k : ℝ))
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hε1) (Real.log_pos
    ((one_lt_div (Nat.cast_pos.mpr hk1)).mpr (by exact_mod_cast hkn)))
  let g : (Fin k → ℝ) → ℝ≥0∞ := fun y ↦ recipEstimator c (Real.log (y idx))
  have hg_meas : Measurable g :=
    (measurable_recipEstimator c).comp (Real.measurable_log.comp (measurable_pi_apply idx))
  have hg_eq : ∀ x : Fin n → ℝ, g (topOrderStats k x) = nonScaleInvariantEstimator ε k n x :=
    fun x ↦ by simp only [g, topOrderStats_def, nonScaleInvariantEstimator_def, c, idx,
      Nat.sub_add_cancel hk1]
  have h1 := pi_rvLaw_topOrderStats_eq (α' := α₀) hkn.le hmono hg_meas
  simp_rw [hg_eq] at h1
  let S : Set (Fin n → ℝ) := {z | ENNReal.ofReal α₀ <
    recipEstimator c (Real.log (tailRestrict U (Real.exp (z idxn))))}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_recipEstimator c).comp (Real.measurable_log.comp
      (((measurable_tailRestrict hmono).comp Real.measurable_exp).comp (measurable_pi_apply idxn))))
  have hmap := congrArg (fun m : Measure (Fin n → ℝ) ↦ m S)
    (map_renyiOrderDec_expMeasure_eq_map_decOrderStat n)
  rw [Measure.map_apply (measurable_renyiOrderDec_tuple n) hS_meas,
    Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin n (i.1 + 1))
      hS_meas] at hmap
  have hpre1 : (fun δ (i : Fin n) ↦ renyiOrderDec n δ (i.1 + 1)) ⁻¹' S =
      {δ : Fin n → ℝ | ENNReal.ofReal α₀ <
        g (fun i : Fin k ↦ tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1))))} := by
    ext δ; simp [S, g, idx, idxn, Nat.sub_add_cancel hk1]
  have hpre2 : (fun e (i : Fin n) ↦ decOrderStatFin e (i.1 + 1)) ⁻¹' S =
      {e : Fin n → ℝ | α₀ * Real.log (tailRestrict U (Real.exp (decOrderStatFin e k))) < c} := by
    ext e; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, idxn, Nat.sub_add_cancel hk1]
    exact ofReal_lt_recipEstimator_iff hc_pos hα₀
  rw [hpre1, hpre2] at hmap; exact h1.trans hmap

private lemma mul_binaryKLDiv_exp_neg_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {c : ℝ}
    (hc : 0 < c) :
    (k : ℝ) * (((n : ℝ) / (k : ℝ)) ^ (1 - c) - (1 - c) * Real.log ((n : ℝ) / (k : ℝ)) - 1) ≤
      (n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ))
        (Real.exp (-(c * Real.log ((n : ℝ) / (k : ℝ))))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn.le)
  have ht_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos
  have hb_pos : 0 < c * Real.log ((n : ℝ) / (k : ℝ)) :=
    mul_pos hc (Real.log_pos ((one_lt_div hk_pos).mpr (by exact_mod_cast hkn)))
  have hkl := InformationTheory.binaryKLDiv_ge_mul_log_div_add_sub
    (div_nonneg hk_pos.le hn_pos.le) ((div_le_one hn_pos).mpr (by exact_mod_cast hkn.le))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb_pos))
  have hlog_div : Real.log (((k : ℝ) / (n : ℝ)) / Real.exp (-(c * Real.log ((n : ℝ) / (k : ℝ))))) =
      -(1 - c) * Real.log ((n : ℝ) / (k : ℝ)) := by
    rw [Real.log_div (div_pos hk_pos hn_pos).ne' (Real.exp_pos _).ne', Real.log_exp,
      show (k : ℝ) / (n : ℝ) = ((n : ℝ) / (k : ℝ))⁻¹ by field_simp [hk_pos.ne', hn_pos.ne'],
      Real.log_inv]; ring
  have hexp_rpow : (n : ℝ) * Real.exp (-(c * Real.log ((n : ℝ) / (k : ℝ)))) =
      (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ (1 - c) := by
    rw [show -(c * Real.log ((n : ℝ) / (k : ℝ))) = Real.log ((n : ℝ) / (k : ℝ)) * (-c) by ring,
      ← Real.rpow_def_of_pos ht_pos,
      show (n : ℝ) * ((n : ℝ) / (k : ℝ)) ^ (-c) =
        (k : ℝ) * (((n : ℝ) / (k : ℝ)) ^ (1 : ℝ) * ((n : ℝ) / (k : ℝ)) ^ (-c)) by
        rw [Real.rpow_one]; field_simp [hk_pos.ne'],
      ← Real.rpow_add ht_pos, sub_eq_add_neg]
  have hkn_mul := mul_le_mul_of_nonneg_left hkl hn_pos.le
  rw [hlog_div, mul_add, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hn_pos.ne', hexp_rpow] at hkn_mul
  linarith

/-- **Non-scale-invariant estimator (`\label{lem:non-scale-invariant}`)**: for
`0 < ε < θ < 1`, `α > 0`, `U ∈ RV'_{1/α}`, and an intermediate sequence `k`, the estimator
`nonScaleInvariantEstimator ε (k n) n` satisfies `P(βhat_{k,n} > (1 - θ) * α) → 1` while its
super-level probability `P(βhat_{k,n} > α)` decays faster than `exp(-c * k_n * f(θ))` for every
`c > 0`. -/
theorem lem_non_scale_invariant {ε θ α : ℝ} (hε0 : 0 < ε) (hεθ : ε < θ) (hθ1 : θ < 1)
    (hα : 0 < α) {U : ℝ → ℝ} (hU : IsTailQuantileClass U (1 / α)) {k : ℕ → ℕ}
    (hk : IsIntermediateSeq k) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < nonScaleInvariantEstimator ε (k n) n x})
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
          {x : Fin n → ℝ | ENNReal.ofReal α < nonScaleInvariantEstimator ε (k n) n x})) /
            (((k n : ℝ) * rateFun θ : ℝ) : EReal))
        atTop (𝓝 (⊤ : EReal)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1
  let μ_rvU : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ rvLaw U
  let _ : IsProbabilityMeasure (rvLaw U) := isProbabilityMeasure_rvLaw_of_monotoneOn hU.monotoneOn
  have hε1 : ε < 1 := hεθ.trans hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let L : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) / (k n : ℝ))
  have hL_top : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hk.tendsto_div_atTop
  have hlogU_lim : ∀ {r : ℝ}, 0 < r →
      Tendsto (fun n : ℕ ↦ Real.log (U (Real.exp (r * L n))) / (r * L n)) atTop (𝓝 (1 / α)) :=
    fun {r} hr ↦ ((tendsto_log_div_log_of_isRegularlyVarying hU.monotoneOn
      hU.isRegularlyVarying).comp (Real.tendsto_exp_atTop.comp (hL_top.const_mul_atTop hr))).congr
      (fun n ↦ by simp [Real.log_exp])
  let c₃ : ℝ := (1 + (1 - ε) / (1 - θ)) / 2
  have hc₃_bds : 1 < c₃ ∧ c₃ < (1 - ε) / (1 - θ) := by
    have h1 := (one_lt_div h1θ).mpr (by linarith : 1 - θ < 1 - ε)
    exact ⟨by dsimp only [c₃]; linarith, by dsimp only [c₃]; linarith⟩
  have hc₃_pos : 0 < c₃ := zero_lt_one.trans hc₃_bds.1
  have hlim_part1 : Tendsto (fun n : ℕ ↦ Real.exp (-((c₃ - 1) * L n - 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((hL_top.const_mul_atTop (sub_pos.mpr hc₃_bds.1)).atTop_add tendsto_const_nhds))
  have hpart1_compl : ∀ᶠ n : ℕ in atTop,
      1 - (μ_rvU n).real
          {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < nonScaleInvariantEstimator ε (k n) n x} ≤
        Real.exp (-((c₃ - 1) * L n - 1)) := by
    have hthr : 1 / α < (1 - ε) / ((1 - θ) * α * c₃) := by
      rw [div_lt_div_iff₀ hα (mul_pos (mul_pos h1θ hα) hc₃_pos), one_mul]
      nlinarith [(lt_div_iff₀' h1θ).mp hc₃_bds.2]
    filter_upwards [hk.eventually_le 1, hk.eventually_lt, hL_top.eventually_gt_atTop 1,
      (hL_top.const_mul_atTop (sub_pos.mpr hc₃_bds.1)).eventually_ge_atTop 1,
      (hlogU_lim hc₃_pos).eventually (Iio_mem_nhds hthr)] with n hk1 hkn hLn1 hc₃L_ge1 hlog_bd
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn.le)
    have hc₃L_pos : 0 < c₃ * L n := mul_pos hc₃_pos (zero_lt_one.trans hLn1)
    have hU_lt : (1 - θ) * α * Real.log (U (Real.exp (c₃ * L n))) < (1 - ε) * L n := by
      have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hc₃L_pos).mp hlog_bd) (mul_pos h1θ hα)
      rwa [show (1 - θ) * α * ((1 - ε) / ((1 - θ) * α * c₃) * (c₃ * L n)) = (1 - ε) * L n by
        field_simp [h1θ.ne', hα.ne', hc₃_pos.ne']] at h1
    let A : Set (Fin n → ℝ) := {e | (1 - θ) * α *
      Real.log (tailRestrict U (Real.exp (decOrderStatFin e (k n)))) < (1 - ε) * L n}
    have hA_meas : MeasurableSet A := measurableSet_lt
      (measurable_const.mul (Real.measurable_log.comp (((measurable_tailRestrict hU.monotoneOn).comp
        Real.measurable_exp).comp (measurable_decOrderStatFin n (k n))))) measurable_const
    let E₁ : Set (Fin n → ℝ) := {e | c₃ * L n < decOrderStatFin e (k n)}
    let E₂ : Set (Fin n → ℝ) := {e | ¬ ∀ j : Fin n, 0 < e j}
    have hcompl_sub : Aᶜ ⊆ E₁ ∪ E₂ := fun e he ↦ by
      by_cases hpos : ∀ j : Fin n, 0 < e j
      · by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, E₁, E₂, not_or, not_lt] at hnot
        obtain ⟨hexp1, htr⟩ := tailRestrict_exp_decOrderStat_eq hk1 hkn.le (U := U) hpos
        have hlog_le : Real.log (tailRestrict U (Real.exp (decOrderStatFin e (k n)))) ≤
            Real.log (U (Real.exp (c₃ * L n))) := htr ▸ Real.log_le_log (hU.pos hexp1)
          (hU.monotoneOn hexp1 (Real.one_lt_exp_iff.mpr hc₃L_pos) (Real.exp_le_exp.mpr hnot.1))
        exact he (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_le (mul_pos h1θ hα).le) hU_lt)
      · exact Or.inr hpos
    have hnull : (μ n).real E₂ = 0 := by
      rw [measureReal_def, ae_iff.mp (ae_pos_pi_expMeasure n), ENNReal.toReal_zero]
    have hexp_le : Real.exp (-(c₃ * L n)) ≤ (k n : ℝ) / (n : ℝ) := by
      rw [show (k n : ℝ) / (n : ℝ) = Real.exp (-L n) by
        rw [Real.exp_neg, Real.exp_log (div_pos hn_pos hk_pos), inv_div]]
      exact Real.exp_le_exp.mpr (by nlinarith [zero_lt_one.trans hLn1])
    have hE₁_bd := measureReal_decOrderStatFin_gt_le_exp_neg_mul_binaryKLDiv hk1 hkn.le hc₃L_pos
      hexp_le
    have hkl_ge : (c₃ - 1) * L n - 1 ≤
        (n : ℝ) * InformationTheory.binaryKLDiv ((k n : ℝ) / (n : ℝ)) (Real.exp (-(c₃ * L n))) := by
      have hrpow_nn : 0 ≤ ((n : ℝ) / (k n : ℝ)) ^ (1 - c₃) :=
        Real.rpow_nonneg (div_pos hn_pos hk_pos).le _
      exact ((le_mul_of_one_le_left (by linarith) (by exact_mod_cast hk1)).trans
        (mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith) hk_pos.le)).trans
        (mul_binaryKLDiv_exp_neg_ge hk1 hkn hc₃_pos)
    have hcompl : 1 - (μ n).real A = (μ n).real Aᶜ := by
      rw [measureReal_compl hA_meas, probReal_univ]
    rw [measureReal_def, rvLaw_nonScaleInvariant_eq hk1 hkn hε1 (mul_pos h1θ hα) hU.monotoneOn,
      ← measureReal_def, hcompl]
    have hE₁_le : (μ n).real E₁ ≤ Real.exp (-((c₃ - 1) * L n - 1)) :=
      hE₁_bd.trans (Real.exp_le_exp.mpr (by linarith [hkl_ge]))
    exact (measureReal_mono hcompl_sub).trans ((measureReal_union_le E₁ E₂).trans (by linarith))
  have hpart1_real_one : Tendsto (fun n : ℕ ↦ (μ_rvU n).real
      {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < nonScaleInvariantEstimator ε (k n) n x})
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 - (μ_rvU n).real {x | ENNReal.ofReal ((1 - θ) * α) <
        nonScaleInvariantEstimator ε (k n) n x}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_part1
        (Eventually.of_forall fun _ ↦
          sub_nonneg.mpr ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
        hpart1_compl
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine ⟨by
    have hof := ENNReal.tendsto_ofReal hpart1_real_one; rw [ENNReal.ofReal_one] at hof
    exact hof.congr fun n ↦ ofReal_measureReal (measure_ne_top (μ_rvU n) _), ?_⟩
  let c : ℝ := 1 - ε / 2; let r : ℝ := 1 - c
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hr_pos : 0 < r := by dsimp only [r, c]; linarith
  have hrate_pos : 0 < rateFun θ := rateFun_pos_of_ne_zero hθ1 (hε0.trans hεθ).ne'
  have hg_top : Tendsto (fun t : ℝ ↦ (t ^ r - r * Real.log t - 1) / rateFun θ) atTop atTop := by
    have hfac :
        Tendsto (fun t : ℝ ↦ (1 : ℝ) - r * (Real.log t / t ^ r) - t ^ (-r)) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (isLittleO_log_rpow_atTop hr_pos).tendsto_div_nhds_zero)).sub
          (tendsto_rpow_neg_atTop hr_pos)
    refine (((tendsto_rpow_atTop hr_pos).atTop_mul_pos zero_lt_one hfac).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)).atTop_div_const hrate_pos
    have h1 : t ^ r * t ^ (-r) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    calc t ^ r * (1 - r * (Real.log t / t ^ r) - t ^ (-r))
        = t ^ r - r * (t ^ r * (Real.log t / t ^ r)) - t ^ r * t ^ (-r) := by ring
      _ = t ^ r - r * Real.log t - 1 := by
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht r).ne', h1]
  have hdiv_top := hg_top.comp hk.tendsto_div_atTop
  rw [EReal.tendsto_nhds_top_iff_real]; intro R
  have hthr2 : (1 - ε) / (α * c) < 1 / α := by
    rw [div_lt_div_iff₀ (mul_pos hα hc_pos) hα]; dsimp only [c]; nlinarith
  filter_upwards [hk.eventually_le 1, hk.eventually_lt, hL_top.eventually_gt_atTop 0,
    (hlogU_lim hc_pos).eventually (Ioi_mem_nhds hthr2),
    hdiv_top.eventually_gt_atTop R] with n hk1 hkn hLn_pos hlog_bd hR_lt
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn.le)
  have hcL_pos : 0 < c * L n := mul_pos hc_pos hLn_pos
  have hU_gt : (1 - ε) * L n < α * Real.log (U (Real.exp (c * L n))) := by
    have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hcL_pos).mp hlog_bd) hα
    rwa [show α * ((1 - ε) / (α * c) * (c * L n)) = (1 - ε) * L n by
      field_simp [hα.ne', hc_pos.ne']] at h1
  have hae_sub : {e : Fin n → ℝ |
        α * Real.log (tailRestrict U (Real.exp (decOrderStatFin e (k n)))) < (1 - ε) * L n} ≤ᵐ[μ n]
      {e : Fin n → ℝ | decOrderStatFin e (k n) < c * L n} := by
    filter_upwards [ae_pos_pi_expMeasure n] with e hpos he
    obtain ⟨hexp1, htr⟩ := tailRestrict_exp_decOrderStat_eq hk1 hkn.le (U := U) hpos
    by_contra! hle
    have hlog_le : Real.log (U (Real.exp (c * L n))) ≤
        Real.log (tailRestrict U (Real.exp (decOrderStatFin e (k n)))) := htr ▸ Real.log_le_log
      (hU.pos (Real.one_lt_exp_iff.mpr hcL_pos))
      (hU.monotoneOn (Real.one_lt_exp_iff.mpr hcL_pos) hexp1 (Real.exp_le_exp.mpr hle))
    linarith [mul_le_mul_of_nonneg_left hlog_le hα.le]
  have hexp_ge : (k n : ℝ) / (n : ℝ) ≤ Real.exp (-(c * L n)) := by
    rw [show (k n : ℝ) / (n : ℝ) = Real.exp (-L n) by
      rw [Real.exp_neg, Real.exp_log (div_pos hn_pos hk_pos), inv_div]]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hprob_bd : (μ_rvU n)
      {x : Fin n → ℝ | ENNReal.ofReal α < nonScaleInvariantEstimator ε (k n) n x} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) *
        InformationTheory.binaryKLDiv ((k n : ℝ) / (n : ℝ)) (Real.exp (-(c * L n))))) := by
    rw [rvLaw_nonScaleInvariant_eq hk1 hkn hε1 hα hU.monotoneOn]
    have hm_le := ENNReal.toReal_mono (measure_ne_top (μ n) _) (measure_mono_ae hae_sub)
    rw [← measureReal_def, ← measureReal_def] at hm_le
    rw [← ofReal_measureReal (measure_ne_top (μ n) _)]
    exact ENNReal.ofReal_le_ofReal
      (hm_le.trans (measureReal_decOrderStatFin_lt_le_exp_neg_mul_binaryKLDiv hk1 hkn.le hcL_pos
        hexp_ge))
  have hd_pos : 0 < (k n : ℝ) * rateFun θ := mul_pos hk_pos hrate_pos
  have hM_gt : R * ((k n : ℝ) * rateFun θ) < (n : ℝ) *
      InformationTheory.binaryKLDiv ((k n : ℝ) / (n : ℝ)) (Real.exp (-(c * L n))) := by
    have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hrate_pos).mp hR_lt) hk_pos
    linarith [mul_binaryKLDiv_exp_neg_ge hk1 hkn hc_pos]
  have hlog_enn : (((R * ((k n : ℝ) * rateFun θ) : ℝ) : EReal)) < -ENNReal.log ((μ_rvU n)
      {x : Fin n → ℝ | ENNReal.ofReal α < nonScaleInvariantEstimator ε (k n) n x}) := by
    have h1 := ENNReal.log_monotone hprob_bd
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at h1
    have h2 := EReal.neg_le_neg_iff.mpr h1
    rw [← EReal.coe_neg, neg_mul, neg_neg] at h2
    exact (EReal.coe_lt_coe_iff.mpr hM_gt).trans_le h2
  cases hval : -ENNReal.log ((μ_rvU n)
      {x : Fin n → ℝ | ENNReal.ofReal α < nonScaleInvariantEstimator ε (k n) n x}) with
  | bot => rw [hval] at hlog_enn; exact absurd hlog_enn (not_lt_of_ge bot_le)
  | top =>
    rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hd_pos) (EReal.coe_ne_top _)]
    exact EReal.coe_lt_top _
  | coe y =>
    rw [hval] at hlog_enn; rw [← EReal.coe_div, EReal.coe_lt_coe_iff, lt_div_iff₀ hd_pos]
    exact EReal.coe_lt_coe_iff.mp hlog_enn

/-! ### 3. Conservativeness vs. Consistency (`\label{cor:conservativeness-consistency}`) -/

/-- One-sided conservativeness–consistency impossibility
(`\label{cor:conservativeness-consistency}`): no scale-invariant estimator of `topOrderStats (k n)`
that is conservative at rate `λ_n ≥ c * k_n` (for some `c > 0` eventually) can satisfy
`P(αhat_n(X_{1:k,n}) > (1 - θ) * α) → 1` for every `θ ∈ (0, 1)`. -/
theorem cor_conservativeness_consistency_one_sided {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {α : ℝ} (hα : 0 < α) {U : ℝ → ℝ} (hU : IsTailQuantileClass U (1 / α))
    (hU_nrv : IsNormalizedRegularlyVarying U (1 / α))
    {αhat : (n : ℕ) → (Fin (k n) → ℝ) → ℝ≥0∞}
    (hmeas : ∀ n, Measurable (αhat n)) (hsi : ∀ n, IsScaleInvariant (k n) (αhat n))
    {lam : ℕ → ℝ}
    (hcons : IsConservativeAtRate (fun n x ↦ αhat n (topOrderStats (k n) x)) lam)
    (hc : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * (k n : ℝ) ≤ lam n) :
    ¬ ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < αhat n (topOrderStats (k n) x)})
        atTop (𝓝 1) := by
  intro hall
  obtain ⟨c, hc_pos, hc_ev⟩ := hc
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp
    (continuousOn_rateFun.continuousAt (Iio_mem_nhds zero_lt_one)) c hc_pos
  let θ : ℝ := min (1 / 2) (r / 2)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hr_pos), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hrate_lt : rateFun θ < c := by
    have hdist := hr_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_pos))
    rwa [rateFun_zero, Real.dist_eq, sub_zero, abs_of_nonneg (rateFun_nonneg hθ.2)] at hdist
  have hliminf : (0 : ℝ≥0∞) < Filter.liminf (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ rvLaw U)
      {x : Fin n → ℝ | ENNReal.ofReal ((1 - θ) * α) < αhat n (topOrderStats (k n) x)}) atTop := by
    rw [(hall θ hθ).liminf_eq]; exact zero_lt_one
  have hle := thm_hill_optimality hk hθ hα hU hU_nrv hmeas hsi hliminf hcons
  have hev : ∀ᶠ n in atTop, (c : EReal) ≤ ((lam n / (k n : ℝ) : ℝ) : EReal) :=
    (hk.eventually_le 1 |>.and hc_ev).mono fun _ ⟨hk1, hcn⟩ ↦
      EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (Nat.cast_pos.mpr hk1)).mpr hcn)
  have hcontra := (Filter.le_limsup_of_frequently_le hev.frequently).trans hle
  rw [EReal.coe_le_coe_iff] at hcontra; linarith

/-- **Conservativeness–consistency impossibility (`\label{cor:conservativeness-consistency}`)**:
a scale-invariant estimator of `topOrderStats (k n)` that is conservative at rate `λ_n = Ω(k_n)`
cannot be consistent for `α` at any `U ∈ RV'_{1/α} ∩ NRV_{1/α}`. -/
theorem cor_conservativeness_consistency {k : ℕ → ℕ} (hk : IsIntermediateSeq k)
    {α : ℝ} (hα : 0 < α) {U : ℝ → ℝ} (hU : IsTailQuantileClass U (1 / α))
    (hU_nrv : IsNormalizedRegularlyVarying U (1 / α))
    {αhat : (n : ℕ) → (Fin (k n) → ℝ) → ℝ≥0∞}
    (hmeas : ∀ n, Measurable (αhat n)) (hsi : ∀ n, IsScaleInvariant (k n) (αhat n))
    {lam : ℕ → ℝ}
    (hcons : IsConservativeAtRate (fun n x ↦ αhat n (topOrderStats (k n) x)) lam)
    (hc : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * (k n : ℝ) ≤ lam n) :
    ¬ ∀ δ > (0 : ℝ),
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal ((1 - δ) * α) < αhat n (topOrderStats (k n) x) ∧
          αhat n (topOrderStats (k n) x) < ENNReal.ofReal ((1 + δ) * α)})
        atTop (𝓝 1) := by
  intro hconsistent
  let _ : IsProbabilityMeasure (rvLaw U) := isProbabilityMeasure_rvLaw_of_monotoneOn hU.monotoneOn
  refine cor_conservativeness_consistency_one_sided hk hα hU hU_nrv hmeas hsi hcons hc fun θ hθ ↦ ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hconsistent θ hθ.1) tendsto_const_nhds
    (fun n ↦ measure_mono fun _ hx ↦ hx.1) (fun _ ↦ prob_le_one)

end Papers.arxiv_2609_31127
