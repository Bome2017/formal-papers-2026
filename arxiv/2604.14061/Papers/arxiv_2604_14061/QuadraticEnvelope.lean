module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quadratic Infimum Envelope Integral Equivalence

This module formalizes Lemma 4 (`\label{lem_equi}`) of Jingbo Liu, *Two-Sided Bounds for Entropic
Optimal Transport via a Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`): for any
antitone nonnegative function `y : ℝ → ℝ` on `(0, ∞)`,
$$2 \int_0^\infty y(x)\,dx \le
  \int_0^\infty \inf_{x > 0} (\alpha^{-2} x^2 + y(x)^2)\,d\alpha \le
  4 \int_0^\infty y(x)\,dx.$$

## Main declarations

* `Papers.«arxiv-2604.14061».lintegral_iInf_inv_sq_mul_sq_add_sq_bounds`
* `Papers.«arxiv-2604.14061».integral_sInf_inv_sq_mul_sq_add_sq_bounds`

## Source correspondence

* `ISIT2026.tex`:
  - Lemma 4 (`\label{lem_equi}`, lines 694–718):
    `lintegral_iInf_inv_sq_mul_sq_add_sq_bounds`,
    `integral_sInf_inv_sq_mul_sq_add_sq_bounds`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_14061

section IntegralEquivalence

private def thresholdSet (y : ℝ → ℝ) (α : ℝ) : Set ℝ := {0} ∪ {x : ℝ | 0 < x ∧ x < α * y x}

private def threshold (y : ℝ → ℝ) (α : ℝ) : ℝ := sSup (thresholdSet y α)

private lemma bddAbove_thresholdSet {y : ℝ → ℝ} (hy_anti : AntitoneOn y (Set.Ioi 0))
    {α : ℝ} (hα : 0 < α) : BddAbove (thresholdSet y α) := by
  refine ⟨max 1 (α * y 1), fun x hx ↦ ?_⟩
  rcases hx with rfl | ⟨hx0, hxlt⟩
  · exact le_trans zero_le_one (le_max_left _ _)
  · rcases le_or_gt x 1 with hx1 | hx1
    · exact hx1.trans (le_max_left _ _)
    · exact (hxlt.le.trans (mul_le_mul_of_nonneg_left (hy_anti zero_lt_one hx0 hx1.le)
        hα.le)).trans (le_max_right _ _)

private lemma threshold_nonneg {y : ℝ → ℝ} (hy_anti : AntitoneOn y (Set.Ioi 0))
    {α : ℝ} (hα : 0 < α) : 0 ≤ threshold y α :=
  le_csSup (bddAbove_thresholdSet hy_anti hα) (Or.inl rfl)

private lemma lt_mul_of_lt_threshold {y : ℝ → ℝ} (hy_anti : AntitoneOn y (Set.Ioi 0))
    {α x : ℝ} (hα : 0 < α) (hx0 : 0 < x) (hx : x < threshold y α) : x < α * y x := by
  rw [threshold, lt_csSup_iff (bddAbove_thresholdSet hy_anti hα) ⟨0, Or.inl rfl⟩] at hx
  obtain ⟨u, rfl | ⟨hu0, hult⟩, hxu⟩ := hx
  · linarith
  · exact hxu.trans (hult.trans_le (mul_le_mul_of_nonneg_left (hy_anti hx0 hu0 hxu.le) hα.le))

private lemma mul_le_of_threshold_lt {y : ℝ → ℝ} (hy_anti : AntitoneOn y (Set.Ioi 0))
    {α x : ℝ} (hα : 0 < α) (hx : threshold y α < x) : α * y x ≤ x := by
  by_contra! hlt
  exact hx.not_ge (le_csSup (bddAbove_thresholdSet hy_anti hα)
    (Or.inr ⟨(threshold_nonneg hy_anti hα).trans_lt hx, hlt⟩))

private lemma sq_threshold_div_le_sInf {y : ℝ → ℝ} (hy_anti : AntitoneOn y (Set.Ioi 0))
    {α : ℝ} (hα : 0 < α) :
    (threshold y α / α) ^ 2 ≤ sInf ((fun x : ℝ ↦ α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0) := by
  refine le_csInf ((Set.nonempty_Ioi).image _) ?_; rintro _ ⟨x, (hx0 : 0 < x), rfl⟩
  have h0 : 0 ≤ threshold y α / α := div_nonneg (threshold_nonneg hy_anti hα) hα.le
  rcases le_or_gt (threshold y α) x with hle | hlt
  · refine (sq_le_sq.mpr ?_).trans ((by ring : (x / α) ^ 2 = α⁻¹ ^ 2 * x ^ 2).trans_le
      (le_add_of_nonneg_right (sq_nonneg _)))
    rw [abs_of_nonneg h0, abs_of_nonneg (div_nonneg hx0.le hα.le)]
    exact div_le_div_of_nonneg_right hle hα.le
  · have hle_mul : threshold y α ≤ α * y x := by
      have hx_lt := lt_mul_of_lt_threshold hy_anti hα hx0 hlt
      refine csSup_le ⟨0, Or.inl rfl⟩ fun u hu ↦ ?_
      rcases le_or_gt u x with hux | hxu
      · exact hux.trans hx_lt.le
      · rcases hu with rfl | ⟨hu0, hult⟩
        · linarith
        · exact hult.le.trans (mul_le_mul_of_nonneg_left (hy_anti hx0 hu0 hxu.le) hα.le)
    have hdiv : threshold y α / α ≤ y x := (div_le_iff₀ hα).mpr (by linarith)
    refine (sq_le_sq.mpr (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans hdiv)])).trans
      (le_add_of_nonneg_left (by positivity))

private lemma sInf_le_two_mul_sq_threshold_div {y : ℝ → ℝ} (hy_anti : AntitoneOn y (Set.Ioi 0))
    (hy_nonneg : ∀ x > 0, 0 ≤ y x) {α : ℝ} (hα : 0 < α) :
    sInf ((fun x : ℝ ↦ α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0) ≤
      2 * (threshold y α / α) ^ 2 := by
  have h_bdd : BddBelow ((fun x : ℝ ↦ α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩
  have h_eps (x : ℝ) (hx : x ∈ Set.Ioi (threshold y α)) :
      sInf ((fun u : ℝ ↦ α⁻¹ ^ 2 * u ^ 2 + y u ^ 2) '' Set.Ioi 0) ≤ 2 * (x / α) ^ 2 := by
    have hx0 : 0 < x := (threshold_nonneg hy_anti hα).trans_lt hx
    have hdiv : y x ≤ x / α :=
      (le_div_iff₀ hα).mpr (by linarith [mul_le_of_threshold_lt hy_anti hα hx])
    have hsq : y x ^ 2 ≤ (x / α) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (hy_nonneg x hx0), abs_of_nonneg (by positivity)])
    refine csInf_le_of_le h_bdd ⟨x, hx0, rfl⟩ ?_
    have : α⁻¹ ^ 2 * x ^ 2 = (x / α) ^ 2 := by ring
    linarith
  have hcont : ContinuousAt (fun x : ℝ ↦ 2 * (x / α) ^ 2) (threshold y α) := by fun_prop
  exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (threshold y α))))
    (eventually_nhdsWithin_of_forall h_eps)

private lemma measurable_indicator_Ioi_of_antitoneOn {y : ℝ → ℝ}
    (hy_anti : AntitoneOn y (Set.Ioi 0)) : Measurable ((Set.Ioi (0 : ℝ)).indicator y) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hord : Set.OrdConnected {x : ℝ | 0 < x ∧ c < y x} :=
    ⟨fun x₁ hx₁ x₂ hx₂ x hx ↦
      ⟨hx₁.1.trans_le hx.1, hx₂.2.trans_le (hy_anti (hx₁.1.trans_le hx.1) hx₂.1 hx.2)⟩⟩
  by_cases hc : c < 0
  · rw [show (Set.Ioi (0 : ℝ)).indicator y ⁻¹' Set.Ioi c = Set.Iic 0 ∪ {x : ℝ | 0 < x ∧ c < y x} by
      ext x; by_cases hx : 0 < x <;> simp [hx, hc, le_of_not_gt]]
    exact measurableSet_Iic.union hord.measurableSet
  · rw [show (Set.Ioi (0 : ℝ)).indicator y ⁻¹' Set.Ioi c = {x : ℝ | 0 < x ∧ c < y x} by
      ext x; by_cases hx : 0 < x <;> simp [hx, hc]]
    exact hord.measurableSet

private lemma lintegral_Ioc_two_mul_id (b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (2 * x) = ENNReal.ofReal (b ^ 2) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume 0 b :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 b
  have hderiv : ∀ x ∈ Set.uIcc 0 b, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := fun x _ ↦ by
    simpa using hasDerivAt_pow 2 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hb, zero_pow two_ne_zero, sub_zero] at hftc
  rw [← hftc, ofReal_integral_eq_lintegral_ofReal hint.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ mul_nonneg zero_le_two hx.1.le)]

private lemma lintegral_Ioi_inv_sq {c : ℝ} (hc : 0 < c) :
    ∫⁻ α in Set.Ioi c, ENNReal.ofReal (α⁻¹ ^ 2) = ENNReal.ofReal c⁻¹ := by
  have hderiv : ∀ x ∈ Set.Ici c, HasDerivAt (fun α : ℝ ↦ -α⁻¹) (x⁻¹ ^ 2) x := fun x hx ↦ by
    convert (hasDerivAt_inv (hc.trans_le hx).ne').neg using 1; ring
  have hnonneg : ∀ x ∈ Set.Ioi c, 0 ≤ x⁻¹ ^ 2 := fun x _ ↦ sq_nonneg _
  have htend : Tendsto (fun α : ℝ ↦ -α⁻¹) atTop (nhds 0) := by
    rw [← neg_zero]; exact Filter.Tendsto.neg tendsto_inv_atTop_zero
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [zero_sub, neg_neg] at hval
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma lintegral_sq_threshold_div_eq {y : ℝ → ℝ} (hy_anti : AntitoneOn y (Set.Ioi 0))
    (hy_nonneg : ∀ x > 0, 0 ≤ y x) :
    ∫⁻ α in Set.Ioi (0 : ℝ), ENNReal.ofReal ((threshold y α / α) ^ 2) =
      2 * ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (y x) := by
  classical
  let y₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator y
  have hy₀_meas : Measurable y₀ := measurable_indicator_Ioi_of_antitoneOn hy_anti
  let K : ℝ → ℝ → ℝ≥0∞ := fun α x ↦
    if x < α * y₀ x then ENNReal.ofReal (2 * x) * ENNReal.ofReal (α⁻¹ ^ 2) else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite
      (measurableSet_lt measurable_snd (measurable_fst.mul (hy₀_meas.comp measurable_snd)))
      ((ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul measurable_snd)).mul
        (ENNReal.continuous_ofReal.measurable.comp ((measurable_fst.inv).pow_const 2)))
      measurable_const
  have h_lhs (α : ℝ) (hα : α ∈ Set.Ioi (0 : ℝ)) :
      ∫⁻ x in Set.Ioi (0 : ℝ), K α x = ENNReal.ofReal ((threshold y α / α) ^ 2) := by
    let S : Set ℝ := {x : ℝ | 0 < x ∧ x < α * y x}
    have hK_eq (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
        K α x = S.indicator (fun x ↦ ENNReal.ofReal (2 * x) * ENNReal.ofReal (α⁻¹ ^ 2)) x := by
      have hy₀_x : y₀ x = y x := Set.indicator_of_mem hx y
      by_cases hlt : x < α * y x
      · have hS : x ∈ S := ⟨hx, hlt⟩; simp [K, hy₀_x, hlt, Set.indicator_of_mem hS]
      · have hS : x ∉ S := fun h ↦ hlt h.2; simp [K, hy₀_x, hlt, Set.indicator_of_notMem hS]
    have hS_meas : MeasurableSet S := by
      rw [show S = Set.Ioi (0 : ℝ) ∩ {x : ℝ | x < α * y₀ x} by
        ext x; by_cases hx : 0 < x <;> simp [S, y₀, hx]]
      exact measurableSet_Ioi.inter (measurableSet_lt measurable_id (measurable_const.mul hy₀_meas))
    rw [setLIntegral_congr_fun measurableSet_Ioi hK_eq,
      lintegral_indicator hS_meas, Measure.restrict_restrict hS_meas,
      Set.inter_eq_self_of_subset_left (fun x (hx : x ∈ S) ↦ hx.1)]
    have h_int_S : ∫⁻ x in S, ENNReal.ofReal (2 * x) * ENNReal.ofReal (α⁻¹ ^ 2) =
        ∫⁻ x in Set.Ioc 0 (threshold y α), ENNReal.ofReal (2 * x) * ENNReal.ofReal (α⁻¹ ^ 2) := by
      refine le_antisymm (lintegral_mono_set fun x hx ↦
        ⟨hx.1, le_csSup (bddAbove_thresholdSet hy_anti hα) (Or.inr hx)⟩) ?_
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
      exact lintegral_mono_set fun x hx ↦ ⟨hx.1, lt_mul_of_lt_threshold hy_anti hα hx.1 hx.2⟩
    rw [h_int_S, lintegral_mul_const _ (by fun_prop),
      lintegral_Ioc_two_mul_id _ (threshold_nonneg hy_anti hα), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  have h_rhs (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
      ∫⁻ α in Set.Ioi (0 : ℝ), K α x = 2 * ENNReal.ofReal (y x) := by
    have hy₀_x : y₀ x = y x := Set.indicator_of_mem hx y
    rcases eq_or_lt_of_le (hy_nonneg x hx) with hy0 | hy_pos
    · have h0 (α : ℝ) (_ : α ∈ Set.Ioi (0 : ℝ)) : K α x = 0 := by
        have hnot : ¬ (x < α * y₀ x) := by
          rw [hy₀_x, ← hy0, mul_zero]; linarith [show 0 < x from hx]
        simp [K, hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero,
        ← hy0, ENNReal.ofReal_zero, mul_zero]
    · let T : Set ℝ := Set.Ioi (x / y x)
      have hK_eq (α : ℝ) (_ : α ∈ Set.Ioi (0 : ℝ)) :
          K α x = T.indicator (fun α ↦ ENNReal.ofReal (2 * x) * ENNReal.ofReal (α⁻¹ ^ 2)) α := by
        have hiff : x < α * y₀ x ↔ α ∈ T := by
          rw [hy₀_x, Set.mem_Ioi, div_lt_iff₀ hy_pos, mul_comm]
        by_cases hlt : x < α * y₀ x
        · simp [K, hlt, Set.indicator_of_mem (hiff.mp hlt)]
        · simp [K, hlt, Set.indicator_of_notMem (mt hiff.mpr hlt)]
      have hc_pos : 0 < x / y x := div_pos hx hy_pos
      rw [setLIntegral_congr_fun measurableSet_Ioi hK_eq,
        lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi hc_pos.le),
        lintegral_const_mul _ (by fun_prop), lintegral_Ioi_inv_sq hc_pos,
        ← ENNReal.ofReal_mul (by linarith [show 0 < x from hx]), inv_div,
        show 2 * x * (y x / x) = 2 * y x by
          have : x ≠ 0 := (show 0 < x from hx).ne'; field_simp,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [← setLIntegral_congr_fun measurableSet_Ioi h_lhs,
    lintegral_lintegral_swap hK_meas.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi h_rhs,
    lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]

private lemma iInf_ofReal_inv_sq_mul_sq_add_sq_eq (y : ℝ → ℝ) (α : ℝ) :
    (⨅ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * x ^ 2 + y x ^ 2)) =
      ENNReal.ofReal (sInf ((fun x : ℝ ↦ α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0)) := by
  have h_bdd : BddBelow ((fun x : ℝ ↦ α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩
  refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ ENNReal.ofReal_le_ofReal (csInf_le h_bdd ⟨x, hx, rfl⟩))
  have hle (x : ℝ) (hx : x > 0) :
      (⨅ u ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * u ^ 2 + y u ^ 2)) ≤
        ENNReal.ofReal (α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) := iInf₂_le x hx
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 1 zero_lt_one))]
  refine ENNReal.ofReal_le_ofReal (le_csInf ((Set.nonempty_Ioi).image _) ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle x hx)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h1

/-- **Lemma 4 (`\label{lem_equi}`, extended-real Lebesgue integral form)**: for any antitone
nonnegative function `y : ℝ → ℝ` on `(0, ∞)`, $2 \int_0^\infty y(x)\,dx \le
\int_0^\infty \inf_{x > 0} (\alpha^{-2} x^2 + y(x)^2)\,d\alpha \le 4 \int_0^\infty y(x)\,dx$. -/
theorem lintegral_iInf_inv_sq_mul_sq_add_sq_bounds {y : ℝ → ℝ}
    (hy_anti : AntitoneOn y (Set.Ioi 0)) (hy_nonneg : ∀ x > 0, 0 ≤ y x) :
    2 * (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (y x)) ≤
        (∫⁻ α in Set.Ioi (0 : ℝ),
          ⨅ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * x ^ 2 + y x ^ 2)) ∧
      (∫⁻ α in Set.Ioi (0 : ℝ),
          ⨅ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * x ^ 2 + y x ^ 2)) ≤
        4 * (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (y x)) := by
  have h_low_pt (α : ℝ) (hα : α ∈ Set.Ioi (0 : ℝ)) :
      ENNReal.ofReal ((threshold y α / α) ^ 2) ≤
        ⨅ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) := by
    rw [iInf_ofReal_inv_sq_mul_sq_add_sq_eq]
    exact ENNReal.ofReal_le_ofReal (sq_threshold_div_le_sInf hy_anti hα)
  have h_up_pt (α : ℝ) (hα : α ∈ Set.Ioi (0 : ℝ)) :
      (⨅ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * x ^ 2 + y x ^ 2)) ≤
        2 * ENNReal.ofReal ((threshold y α / α) ^ 2) := by
    rw [iInf_ofReal_inv_sq_mul_sq_add_sq_eq, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (sInf_le_two_mul_sq_threshold_div hy_anti hy_nonneg hα)
  have h_id := lintegral_sq_threshold_div_eq hy_anti hy_nonneg
  refine ⟨by rw [← h_id]; exact setLIntegral_mono' measurableSet_Ioi h_low_pt, ?_⟩
  refine (setLIntegral_mono' measurableSet_Ioi h_up_pt).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, h_id, ← mul_assoc]; norm_num

/-- **Lemma 4 (`\label{lem_equi}`, Bochner integral form)**: for any antitone nonnegative function
`y : ℝ → ℝ` integrable on `(0, ∞)`, $2 \int_0^\infty y(x)\,dx \le
\int_0^\infty \inf_{x > 0} (\alpha^{-2} x^2 + y(x)^2)\,d\alpha \le 4 \int_0^\infty y(x)\,dx$. -/
theorem integral_sInf_inv_sq_mul_sq_add_sq_bounds {y : ℝ → ℝ}
    (hy_anti : AntitoneOn y (Set.Ioi 0)) (hy_nonneg : ∀ x > 0, 0 ≤ y x)
    (hy_int : IntegrableOn y (Set.Ioi 0)) :
    2 * (∫ x in Set.Ioi (0 : ℝ), y x) ≤
        (∫ α in Set.Ioi (0 : ℝ),
          sInf ((fun x : ℝ ↦ α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0)) ∧
      (∫ α in Set.Ioi (0 : ℝ),
          sInf ((fun x : ℝ ↦ α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0)) ≤
        4 * (∫ x in Set.Ioi (0 : ℝ), y x) := by
  let J : ℝ → ℝ := fun α ↦ sInf ((fun x : ℝ ↦ α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0)
  have hJ_nonneg (α : ℝ) : 0 ≤ J α := Real.sInf_nonneg (by rintro _ ⟨x, _, rfl⟩; positivity)
  have hJ_anti : AntitoneOn J (Set.Ioi 0) := fun α₁ hα₁ α₂ hα₂ h12 ↦ by
    have h_bdd : BddBelow ((fun x : ℝ ↦ α₂⁻¹ ^ 2 * x ^ 2 + y x ^ 2) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨x, _, rfl⟩; positivity⟩
    refine le_csInf ((Set.nonempty_Ioi).image _) ?_; rintro _ ⟨x, hx, rfl⟩
    refine (csInf_le h_bdd ⟨x, hx, rfl⟩).trans ?_
    have hsq : α₂⁻¹ ^ 2 ≤ α₁⁻¹ ^ 2 := sq_le_sq.mpr
      (by rw [abs_of_nonneg (inv_nonneg.mpr (le_of_lt hα₂)),
        abs_of_nonneg (inv_nonneg.mpr (le_of_lt hα₁))]; exact inv_anti₀ hα₁ h12)
    linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg x)]
  have hJ_meas : AEMeasurable J (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (measurable_indicator_Ioi_of_antitoneOn hJ_anti).aemeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ Set.indicator_of_mem hα J)
  have hJ_lint : (∫⁻ α in Set.Ioi (0 : ℝ), ENNReal.ofReal (J α)) =
      ∫⁻ α in Set.Ioi (0 : ℝ),
        ⨅ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * x ^ 2 + y x ^ 2) :=
    (setLIntegral_congr_fun measurableSet_Ioi fun α _ ↦
      iInf_ofReal_inv_sq_mul_sq_add_sq_eq y α).symm
  have hy_lint_eq : ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), y x) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (y x) :=
    ofReal_integral_eq_lintegral_ofReal hy_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hy_nonneg)
  have hy_int_nonneg : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), y x :=
    setIntegral_nonneg measurableSet_Ioi hy_nonneg
  have hbounds := lintegral_iInf_inv_sq_mul_sq_add_sq_bounds hy_anti hy_nonneg
  rw [← hJ_lint, ← hy_lint_eq] at hbounds
  have hJ_int : IntegrableOn J (Set.Ioi (0 : ℝ)) := by
    refine ⟨hJ_meas.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    simp_rw [fun α ↦ Real.eNorm_eq_ofReal (hJ_nonneg α)]
    exact hbounds.2.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
  have hJ_lint_eq : ENNReal.ofReal (∫ α in Set.Ioi (0 : ℝ), J α) =
      ∫⁻ α in Set.Ioi (0 : ℝ), ENNReal.ofReal (J α) :=
    ofReal_integral_eq_lintegral_ofReal hJ_int (Eventually.of_forall hJ_nonneg)
  rw [← hJ_lint_eq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity)] at hbounds
  have hJ_int_nonneg : 0 ≤ ∫ α in Set.Ioi (0 : ℝ), J α :=
    setIntegral_nonneg measurableSet_Ioi (fun α _ ↦ hJ_nonneg α)
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hJ_int_nonneg).mp hbounds.1,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hy_int_nonneg)).mp hbounds.2⟩

end IntegralEquivalence

end Papers.arxiv_2604_14061

end
