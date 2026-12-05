module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silouanos Brazitikos, Colin Tang, Tomasz
   Tkocz, "Moments of sums of exponentials, beyond CHS", arXiv:2602.03058,
   https://arxiv.org/abs/2602.03058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03058.SchurMonotonicity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Failure of Schur-Monotonicity for `p > 4` and Theorem 5 (`arXiv:2602.03058`)

This module formalizes Lemma 15 and the combined headline statement of
Theorem 5 of:

* Silouanos Brazitikos, Colin Tang, and Tomasz Tkocz,
  *"Moments of sums of exponentials, beyond CHS"*, `arXiv:2602.03058`.

All proofs use only standard Lean axioms.

## Main results

* **Two-variable moment formulas**: `lowMomentMp_fin2_eq_integral` proves the simplex integral
  formula `M_p(a^2, b^2) = Γ(p + 1) (p + 1) ∫_0^1 ((1 - t) a + t b)^p dt`, from which
  `lowMomentMp_fin2_eq` and `lowMomentMp_fin2_eq_diag` deduce the closed forms for `a ≠ b` and
  `a = b`.
* **Lemma 15**: `hasDerivWithinAt_failureProfile_zero` (`f'(0) = 1`),
  `hasDerivAt_failureProfile_inv_sqrt_two` (`f'(1 / √2) = 0`),
  `hasDerivAt_deriv_failureProfile_inv_sqrt_two`
  (`f''(1 / √2) = (1 / 3) 2^(1 - p / 2) p (p + 1) (p - 4)`),
  `exists_isLocalMax_lowMomentMp_two`, and `not_isSchurMonotone_lowMomentMp`.
* **Theorem 5**: `schur_monotonicity_lowMomentMp` completely characterizes
  Schur-monotonicity of `M_p` on `ℝ_+^n` for `n ≥ 2`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set Finset

namespace Papers.arxiv_2602_03058

/-! ### 1. Simplex integral and closed-form formulas for `M_p(a^2, b^2)` -/

private theorem intervalIntegrable_convex_comb_rpow {p a b : ℝ} (hp : -1 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    IntervalIntegrable (fun t : ℝ ↦ ((1 - t) * a + t * b) ^ p) volume 0 1 := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb_pos : 0 < b := by linarith
    have heq : (fun t : ℝ ↦ ((1 - t) * 0 + t * b) ^ p) =ᶠ[ae (volume.restrict (uIoc (0 : ℝ) 1))]
        fun t : ℝ ↦ b ^ p * t ^ p := by
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [mul_zero, zero_add, mul_rpow ht.1.le hb_pos.le, mul_comm]
    have hint : IntervalIntegrable (fun t : ℝ ↦ b ^ p * t ^ p) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' hp).const_mul (b ^ p)
    exact hint.congr_ae heq.symm
  · by_cases hb0 : b = 0
    · subst hb0
      have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have heq : (fun t : ℝ ↦ ((1 - t) * a + t * 0) ^ p) =ᶠ[ae (volume.restrict (uIoc (0 : ℝ) 1))]
          fun t : ℝ ↦ a ^ p * (1 - t) ^ p := by
        rw [uIoc_of_le zero_le_one]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [mul_zero, add_zero, mul_rpow (by linarith [ht.2]) ha_pos.le, mul_comm]
      have hint : IntervalIntegrable (fun t : ℝ ↦ a ^ p * (1 - t) ^ p) volume 0 1 := by
        have h1 := ((intervalIntegral.intervalIntegrable_rpow' hp (a := (0 : ℝ))
          (b := (1 : ℝ))).comp_sub_left (1 : ℝ)).symm
        simp only [sub_zero, sub_self] at h1
        exact h1.const_mul (a ^ p)
      exact hint.congr_ae heq.symm
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.rpow_const (by fun_prop) (fun t ht ↦ Or.inl ?_)
      have hpos : 0 < (1 - t) * a + t * b := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith [ht.2]
      exact hpos.ne'

private theorem lintegral_convex_comb_rpow {p a b : ℝ} (hp : -1 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Ioo (0 : ℝ) r, ENNReal.ofReal ((a * u + b * (r - u)) ^ p)) =
      ENNReal.ofReal (r ^ (p + 1) * ∫ t in (0 : ℝ)..1, ((1 - t) * a + t * b) ^ p) := by
  have hIoo_eq : (∫⁻ u in Ioo (0 : ℝ) r, ENNReal.ofReal ((a * u + b * (r - u)) ^ p)) =
      ∫⁻ u in Ioc (0 : ℝ) r, ENNReal.ofReal ((a * u + b * (r - u)) ^ p) :=
    setLIntegral_congr Ioo_ae_eq_Ioc
  rw [hIoo_eq]
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ (a * u + b * (r - u)) ^ p) volume 0 r := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb_pos : 0 < b := by linarith
      have h1 := ((intervalIntegral.intervalIntegrable_rpow' hp (a := (0 : ℝ))
        (b := r)).comp_sub_left r).symm
      simp only [sub_zero, sub_self] at h1
      refine (h1.const_mul (b ^ p)).congr_ae ?_
      rw [uIoc_of_le hr.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [zero_mul, zero_add, mul_rpow hb_pos.le (by linarith [hu.2])]
    · by_cases hb0 : b = 0
      · subst hb0
        have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        refine ((intervalIntegral.intervalIntegrable_rpow' hp (a := (0 : ℝ))
          (b := r)).const_mul (a ^ p)).congr_ae ?_
        rw [uIoc_of_le hr.le]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [zero_mul, add_zero, mul_rpow ha_pos.le hu.1.le]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hr.le]
        refine ContinuousOn.rpow_const (by fun_prop) (fun u hu ↦ Or.inl ?_)
        have hpos : 0 < a * u + b * (r - u) := by
          rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · nlinarith
          · nlinarith [hu.2]
        exact hpos.ne'
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) r)] fun u : ℝ ↦ (a * u + b * (r - u)) ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact rpow_nonneg (by nlinarith [hu.1, hu.2]) p
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hint_u) hae_nn]
  congr 1
  rw [← intervalIntegral.integral_of_le hr.le]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ (a * u + b * (r - u)) ^ p) hr.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hmul_eq : (∫ u in (0 : ℝ)..r, (a * u + b * (r - u)) ^ p) =
      r * ∫ s in (0 : ℝ)..1, (a * (r * s) + b * (r - r * s)) ^ p := by
    have h1 := congr_arg (fun z : ℝ ↦ r * z) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h1
    exact h1.symm
  rw [hmul_eq]
  have hfactor : (∫ s in (0 : ℝ)..1, (a * (r * s) + b * (r - r * s)) ^ p) =
      r ^ p * ∫ s in (0 : ℝ)..1, (s * a + (1 - s) * b) ^ p := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun s hs ↦ ?_))
    rw [uIoc_of_le zero_le_one] at hs
    have hnn : 0 ≤ s * a + (1 - s) * b := by nlinarith [hs.1, hs.2]
    have hlin : a * (r * s) + b * (r - r * s) = r * (s * a + (1 - s) * b) := by ring
    rw [hlin, mul_rpow hr.le hnn]
  have hflip : (∫ s in (0 : ℝ)..1, (s * a + (1 - s) * b) ^ p) =
      ∫ t in (0 : ℝ)..1, ((1 - t) * a + t * b) ^ p := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ ((1 - t) * a + t * b) ^ p) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    simpa [sub_sub_cancel] using h1
  rw [hfactor, hflip, ← mul_assoc]
  congr 1
  calc
    r * r ^ p = r ^ (1 : ℝ) * r ^ p := by rw [rpow_one]
    _ = r ^ (1 + p) := (rpow_add hr _ _).symm
    _ = r ^ (p + 1) := by ring_nf

/-- **Simplex integral representation for `M_p(a^2, b^2)`**: for `p > -1`, `a ≥ 0`, `b ≥ 0`,
and `a + b > 0`,
`M_p(a^2, b^2) = Γ(p + 1) (p + 1) ∫_0^1 ((1 - t) a + t b)^p dt`. -/
theorem lowMomentMp_fin2_eq_integral {p a b : ℝ} (hp : -1 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    lowMomentMp p ![a ^ 2, b ^ 2] =
      Real.Gamma (p + 1) * (p + 1) * ∫ t in (0 : ℝ)..1, ((1 - t) * a + t * b) ^ p := by
  let I : ℝ := ∫ t in (0 : ℝ)..1, ((1 - t) * a + t * b) ^ p
  have hI_nn : 0 ≤ I := by
    refine intervalIntegral.integral_nonneg zero_le_one (fun t ht ↦ ?_)
    exact rpow_nonneg (by nlinarith [ht.1, ht.2]) p
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < p + 2 := by linarith
  have hG2 : Real.Gamma (p + 2) = Real.Gamma (p + 1) * (p + 1) := by
    rw [show p + 2 = (p + 1) + 1 by ring, Real.Gamma_add_one hp1.ne', mul_comm]
  have hsqrt : ∀ ω : Fin 2 → ℝ,
      (∑ j : Fin 2, Real.sqrt (![a ^ 2, b ^ 2] j) * ω j) = a * ω 0 + b * ω 1 := by
    intro ω
    rw [Fin.sum_univ_two]
    simp [Real.sqrt_sq ha, Real.sqrt_sq hb]
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hlin_step1 : (∫⁻ ω, ENNReal.ofReal ((a * ω 0 + b * ω 1) ^ p) ∂iidExpMeasure 2) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-u) * Real.exp (-v) * (a * u + b * v) ^ p) := by
    have hmp := MeasureTheory.measurePreserving_finTwoArrow (expMeasure 1)
    have hcomp := hmp.lintegral_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((a * z.1 + b * z.2) ^ p))
    rw [iidExpMeasure_def]
    change (∫⁻ ω, ENNReal.ofReal ((a * (MeasurableEquiv.finTwoArrow ω).1 +
        b * (MeasurableEquiv.finTwoArrow ω).2) ^ p) ∂Measure.pi fun _ ↦ expMeasure 1) = _
    rw [hcomp]
    have hmeas_prod : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((a * z.1 + b * z.2) ^ p)) :=
      (((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd)).pow_const p).ennreal_ofReal
    rw [MeasureTheory.lintegral_prod _ hmeas_prod.aemeasurable]
    have hexp_eq : ∀ g : ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ x, g x ∂expMeasure 1) = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * g x := by
      intro g hg
      have hm_pdf : Measurable (exponentialPDF 1) := by
        have h : exponentialPDF 1 = fun x : ℝ ↦ ENNReal.ofReal (exponentialPDFReal 1 x) :=
          funext (fun _ ↦ rfl)
        rw [h]
        exact (measurable_exponentialPDFReal 1).ennreal_ofReal
      rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1,
        lintegral_withDensity_eq_lintegral_mul _ hm_pdf hg]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
      simp [exponentialPDF, exponentialPDFReal, hx.le]
    have hinner : ∀ u : ℝ,
        (∫⁻ v, ENNReal.ofReal ((a * u + b * v) ^ p) ∂expMeasure 1) =
          ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v) * (a * u + b * v) ^ p) := by
      intro u
      rw [hexp_eq (fun v : ℝ ↦ ENNReal.ofReal ((a * u + b * v) ^ p))
        (((measurable_const.add (measurable_const.mul measurable_id)).pow_const
          p).ennreal_ofReal)]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hinner]
    rw [hexp_eq]
    · refine setLIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ ?_)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    · exact Measurable.lintegral_prod_right'
        (((Real.measurable_exp.comp measurable_snd.neg).mul
          (((measurable_const.mul measurable_fst).add
            (measurable_const.mul measurable_snd)).pow_const p)).ennreal_ofReal)
  have hlin_step2 : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-u) * Real.exp (-v) * (a * u + b * v) ^ p)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r)) *
        ∫⁻ u in Ioo (0 : ℝ) r, ENNReal.ofReal ((a * u + b * (r - u)) ^ p) := by
    let F : ℝ → ℝ → ℝ≥0∞ := fun u r ↦
      if u < r then ENNReal.ofReal (Real.exp (-r) * (a * u + b * (r - u)) ^ p) else 0
    have hF_meas : Measurable (Function.uncurry F) := by
      refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
      exact ((Real.measurable_exp.comp measurable_snd.neg).mul
        (((measurable_const.mul measurable_fst).add
          (measurable_const.mul (measurable_snd.sub measurable_fst))).pow_const p)).ennreal_ofReal
    have htrans : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ v in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-u) * Real.exp (-v) * (a * u + b * v) ^ p)) =
          ∫⁻ r in Ioi (0 : ℝ), F u r := by
      intro u hu
      have h1 : (∫⁻ v in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-u) * Real.exp (-v) * (a * u + b * v) ^ p)) =
          ∫⁻ v, (Ioi (0 : ℝ)).indicator
            (fun v ↦ ENNReal.ofReal (Real.exp (-u) * Real.exp (-v) * (a * u + b * v) ^ p)) v :=
        (lintegral_indicator measurableSet_Ioi _).symm
      rw [h1, ← MeasureTheory.lintegral_sub_right_eq_self _ u]
      have h2 : (∫⁻ r in Ioi (0 : ℝ), F u r) = ∫⁻ r, (Ioi (0 : ℝ)).indicator (F u) r :=
        (lintegral_indicator measurableSet_Ioi _).symm
      rw [h2]
      refine lintegral_congr (fun r ↦ ?_)
      by_cases hur : u < r
      · have hr0 : 0 < r := lt_trans hu hur
        have hru : 0 < r - u := sub_pos.mpr hur
        rw [Set.indicator_of_mem hru, Set.indicator_of_mem hr0]
        dsimp only [F]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hur h), ← Real.exp_add]
        congr 2; ring_nf
      · have hru : ¬ (0 < r - u) := by linarith
        rw [Set.indicator_of_notMem hru]
        by_cases hr0 : 0 < r
        · rw [Set.indicator_of_mem hr0]; dsimp only [F]
          exact (ite_eq_right_iff.mpr (fun h ↦ absurd h hur)).symm
        · rw [Set.indicator_of_notMem hr0]
    rw [setLIntegral_congr_fun measurableSet_Ioi htrans]
    change (∫⁻ u, ∫⁻ r, F u r ∂ν ∂ν) = _
    rw [MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r _ ↦ ?_)
    have hsplit : (∫⁻ u in Ioi (0 : ℝ), F u r) =
        ∫⁻ u in Ioo (0 : ℝ) r, ENNReal.ofReal (Real.exp (-r) * (a * u + b * (r - u)) ^ p) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr (fun u ↦ ?_)
      by_cases hu0 : 0 < u
      · by_cases hur : u < r
        · rw [Set.indicator_of_mem hu0,
            Set.indicator_of_mem (show u ∈ Ioo 0 r from ⟨hu0, hur⟩)]
          dsimp only [F]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hur h)
        · rw [Set.indicator_of_mem hu0,
            Set.indicator_of_notMem (show u ∉ Ioo 0 r from fun h ↦ hur h.2)]
          dsimp only [F]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hur)
      · rw [Set.indicator_of_notMem hu0,
          Set.indicator_of_notMem (show u ∉ Ioo 0 r from fun h ↦ hu0 h.1)]
    rw [hsplit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun u _ ↦ ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hlin_step3 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r)) *
        ∫⁻ u in Ioo (0 : ℝ) r, ENNReal.ofReal ((a * u + b * (r - u)) ^ p)) =
      ENNReal.ofReal (Real.Gamma (p + 2) * I) := by
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-r)) *
          (∫⁻ u in Ioo (0 : ℝ) r, ENNReal.ofReal ((a * u + b * (r - u)) ^ p)) =
        ENNReal.ofReal (Real.exp (-r) * r ^ (p + 1)) * ENNReal.ofReal I := by
      intro r hr
      rw [lintegral_convex_comb_rpow hp ha hb hab hr, ENNReal.ofReal_mul (rpow_nonneg hr.le _),
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hGamma_lin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r) * r ^ (p + 1))) =
        ENNReal.ofReal (Real.Gamma (p + 2)) := by
      have hae : 0 ≤ᵐ[ν] fun r : ℝ ↦ Real.exp (-r) * r ^ ((p + 2) - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact mul_nonneg (Real.exp_pos _).le (rpow_nonneg hr.le _)
      have hint := Real.GammaIntegral_convergent hp2
      have hconv : ∀ r : ℝ, Real.exp (-r) * r ^ (p + 1) = Real.exp (-r) * r ^ ((p + 2) - 1) :=
        fun r ↦ by congr 2; ring
      simp_rw [hconv]
      rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← Real.Gamma_eq_integral hp2]
    rw [hGamma_lin, ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hp2).le]
  have hlin_total : (∫⁻ ω, ENNReal.ofReal ((a * ω 0 + b * ω 1) ^ p) ∂iidExpMeasure 2) =
      ENNReal.ofReal (Real.Gamma (p + 2) * I) :=
    hlin_step1.trans (hlin_step2.trans hlin_step3)
  have hae_pos : ∀ᵐ ω ∂iidExpMeasure 2, 0 < a * ω 0 + b * ω 1 := by
    filter_upwards [ae_forall_pos_iidExpMeasure 2] with ω hω
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      nlinarith [hω 1]
    · nlinarith [hω 0, hω 1]
  have hae_nn : 0 ≤ᵐ[iidExpMeasure 2] fun ω : Fin 2 → ℝ ↦ (a * ω 0 + b * ω 1) ^ p := by
    filter_upwards [hae_pos] with ω hω
    exact rpow_nonneg hω.le p
  have hint_total : Integrable (fun ω : Fin 2 → ℝ ↦ (a * ω 0 + b * ω 1) ^ p) (iidExpMeasure 2) := by
    refine ⟨(((measurable_const.mul (measurable_pi_apply 0)).add
      (measurable_const.mul (measurable_pi_apply 1))).pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖(a * ω 0 + b * ω 1) ^ p‖ₑ ∂iidExpMeasure 2) =
        ∫⁻ ω, ENNReal.ofReal ((a * ω 0 + b * ω 1) ^ p) ∂iidExpMeasure 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_nn] with ω hω
      exact Real.eNorm_eq_ofReal hω
    rw [heq, hlin_total]
    exact ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint_total hae_nn] at hlin_total
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hae_nn)
    (mul_nonneg (Real.Gamma_pos_of_pos hp2).le hI_nn)).mp hlin_total
  rw [lowMomentMp_def]
  simp_rw [hsqrt]
  rw [heq, hG2]

/-- **Closed formula for `M_p(a^2, b^2)` (`exps-moments.tex:709`)**: for `p > -1` and `a, b > 0`
with `a ≠ b`, `M_p(a^2, b^2) = Γ(p + 1) * (b^(p+1) - a^(p+1)) / (b - a)`. -/
theorem lowMomentMp_fin2_eq {p a b : ℝ} (hp : -1 < p) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    lowMomentMp p ![a ^ 2, b ^ 2] =
      Real.Gamma (p + 1) * (b ^ (p + 1) - a ^ (p + 1)) / (b - a) := by
  rw [lowMomentMp_fin2_eq_integral hp ha.le hb.le (by linarith)]
  have hp1 : 0 < p + 1 := by linarith
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let F : ℝ → ℝ := fun t ↦ ((1 - t) * a + t * b) ^ (p + 1) / ((p + 1) * (b - a))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (((1 - t) * a + t * b) ^ p) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < (1 - t) * a + t * b := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · linarith
      · nlinarith [ht.2]
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 - u) * a + u * b) (b - a) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * a) (-a) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const a
      have h2 : HasDerivAt (fun u : ℝ ↦ u * b) b t := by
        simpa using (hasDerivAt_id t).mul_const b
      exact (h1.fun_add h2).congr_deriv (by ring)
    have hpow : HasDerivAt (fun u : ℝ ↦ ((1 - u) * a + u * b) ^ (p + 1))
        ((p + 1) * ((1 - t) * a + t * b) ^ p * (b - a)) t := by
      have h0 := (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hpos.ne')).comp t hlin
      refine h0.congr_deriv ?_
      simp only [add_sub_cancel_right]
    refine (hpow.div_const ((p + 1) * (b - a))).congr_deriv ?_
    field_simp [hp1.ne', hba]
  have hint := intervalIntegrable_convex_comb_rpow hp ha.le hb.le (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
  field_simp [hp1.ne', hba]

/-- Diagonal formula `M_p(a^2, a^2) = Γ(p + 2) * a^p` for `p > -1` and `a > 0`. -/
theorem lowMomentMp_fin2_eq_diag {p a : ℝ} (hp : -1 < p) (ha : 0 < a) :
    lowMomentMp p ![a ^ 2, a ^ 2] = Real.Gamma (p + 2) * a ^ p := by
  rw [lowMomentMp_fin2_eq_integral hp ha.le ha.le (by linarith)]
  have hconst : (fun t : ℝ ↦ ((1 - t) * a + t * a) ^ p) = fun _ ↦ a ^ p := by
    ext t; congr 1; ring
  rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
  have hp1 : 0 < p + 1 := by linarith
  rw [show p + 2 = (p + 1) + 1 by ring, Real.Gamma_add_one hp1.ne']
  ring

/-! ### 2. Lemma 15: profile derivatives, local maximum, and failure -/

/-- The normalized two-coordinate profile
`f(x) = M_p(x^2, 1 - x^2) / Γ(p + 1)` from the proof of Lemma 15 (`exps-moments.tex:713`). -/
noncomputable def failureProfile (p x : ℝ) : ℝ :=
  lowMomentMp p ![x ^ 2, 1 - x ^ 2] / Real.Gamma (p + 1)

theorem failureProfile_def (p x : ℝ) :
    failureProfile p x = lowMomentMp p ![x ^ 2, 1 - x ^ 2] / Real.Gamma (p + 1) := by rfl

/-- Integral representation of `failureProfile p x` on `[0, 1]` without any `0/0` singularity
at `x = 1 / √2`. -/
theorem failureProfile_eq_integral {p x : ℝ} (hp : -1 < p) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    failureProfile p x =
      (p + 1) * ∫ t in (0 : ℝ)..1, ((1 - t) * x + t * Real.sqrt (1 - x ^ 2)) ^ p := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hsq : ![x ^ 2, 1 - x ^ 2] = ![x ^ 2, (Real.sqrt (1 - x ^ 2)) ^ 2] := by
    rw [Real.sq_sqrt h1x]
  have hsum : 0 < x + Real.sqrt (1 - x ^ 2) := by
    rcases hx0.eq_or_lt with rfl | hpos
    · norm_num
    · linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  rw [failureProfile_def, hsq,
    lowMomentMp_fin2_eq_integral hp hx0 (Real.sqrt_nonneg _) hsum, mul_assoc,
    mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- Closed divided-difference formula for `failureProfile p x` on `[0, 1 / √2)`. -/
theorem failureProfile_eq_div {p x : ℝ} (hp : -1 < p) (hx0 : 0 ≤ x) (hx : x < 1 / Real.sqrt 2) :
    failureProfile p x =
      ((1 - x ^ 2) ^ ((p + 1) / 2) - x ^ (p + 1)) / (Real.sqrt (1 - x ^ 2) - x) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hx2 : x ^ 2 < 1 / 2 := by
    have h1 : x * Real.sqrt 2 < 1 := (lt_div_iff₀ hsqrt2_pos).mp hx
    have h2 : (x * Real.sqrt 2) ^ 2 < 1 := by nlinarith [mul_nonneg hx0 hsqrt2_pos.le]
    rw [mul_pow, Real.sq_sqrt zero_le_two] at h2
    linarith
  have h1x : 0 < 1 - x ^ 2 := by linarith
  have hx_lt_s : x < Real.sqrt (1 - x ^ 2) := by
    have hlt : x ^ 2 < 1 - x ^ 2 := by linarith [hx2]
    calc
      x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx0).symm
      _ < Real.sqrt (1 - x ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg x) hlt
  have hpow : (Real.sqrt (1 - x ^ 2)) ^ (p + 1) = (1 - x ^ 2) ^ ((p + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← rpow_mul h1x.le]; ring_nf
  rcases hx0.eq_or_lt with rfl | hxpos
  · rw [failureProfile_eq_integral hp le_rfl zero_le_one]
    have hp1 : 0 < p + 1 := by linarith
    have h1 : (∫ t in (0 : ℝ)..1, ((1 - t) * 0 + t * Real.sqrt (1 - 0 ^ 2)) ^ p) =
        ∫ t in (0 : ℝ)..1, t ^ p := by
      refine intervalIntegral.integral_congr (fun t _ ↦ by simp)
    rw [h1, integral_rpow (Or.inl hp)]
    simp [Real.zero_rpow hp1.ne', mul_inv_cancel₀ hp1.ne']
  · have hsq : ![x ^ 2, 1 - x ^ 2] = ![x ^ 2, (Real.sqrt (1 - x ^ 2)) ^ 2] := by
      rw [Real.sq_sqrt h1x.le]
    rw [failureProfile_def, hsq, lowMomentMp_fin2_eq hp hxpos (Real.sqrt_pos.mpr h1x) hx_lt_s.ne,
      hpow]
    have hG : Real.Gamma (p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hG]

/-- Right derivative `f'(0) = 1` of `failureProfile p` at `0` for `p > 0`
(`exps-moments.tex:717`). -/
theorem hasDerivWithinAt_failureProfile_zero {p : ℝ} (hp : 0 < p) :
    HasDerivWithinAt (failureProfile p) 1 (Ici (0 : ℝ)) 0 := by
  have hEv : failureProfile p =ᶠ[𝓝[Ici (0 : ℝ)] 0]
      fun x : ℝ ↦ ((1 - x ^ 2) ^ ((p + 1) / 2) - x ^ (p + 1)) / (Real.sqrt (1 - x ^ 2) - x) := by
    have hmem : Ico (0 : ℝ) (1 / Real.sqrt 2) ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      Ico_mem_nhdsGE (by positivity)
    filter_upwards [hmem] with x hx
    exact failureProfile_eq_div (by linarith) hx.1 hx.2
  have h1mx : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_sub (1 : ℝ))
  have hnum1 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ ((p + 1) / 2)) 0 0 := by
    have h0 := (Real.hasDerivAt_rpow_const (p := (p + 1) / 2)
      (Or.inl (show (1 : ℝ) - 0 ^ 2 ≠ 0 by norm_num))).comp (0 : ℝ) h1mx
    simpa only [Function.comp_def, mul_zero] using h0
  have hnum2 : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1)) 0 0 := by
    have h0 := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := p + 1) (Or.inr (by linarith))
    simpa [Real.zero_rpow hp.ne'] using h0
  have hden1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) 0 0 := by
    have h0 := (Real.hasDerivAt_sqrt (show (1 : ℝ) - 0 ^ 2 ≠ 0 by norm_num)).comp (0 : ℝ) h1mx
    simpa only [Function.comp_def, mul_zero] using h0
  have hden : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) - x) (-1) 0 := by
    simpa using hden1.fun_sub (hasDerivAt_id (0 : ℝ))
  have hq : HasDerivAt
      (fun x : ℝ ↦ ((1 - x ^ 2) ^ ((p + 1) / 2) - x ^ (p + 1)) / (Real.sqrt (1 - x ^ 2) - x))
      1 0 := by
    have h0 := (hnum1.fun_sub hnum2).fun_div hden (by norm_num)
    refine h0.congr_deriv ?_
    have hp1 : 0 < p + 1 := by linarith
    norm_num [Real.zero_rpow hp1.ne']
  exact hq.hasDerivWithinAt.congr_of_eventuallyEq hEv
    (failureProfile_eq_div (by linarith) le_rfl (by positivity))

private theorem profile_kernel_bounds {y t : ℝ} (hy : y ∈ Ioo (1 / 2 : ℝ) (4 / 5))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (9 / 25 : ℝ) < 1 - y ^ 2 ∧
    (3 / 5 : ℝ) < Real.sqrt (1 - y ^ 2) ∧
    Real.sqrt (1 - y ^ 2) ≤ 1 ∧
    (1 / 2 : ℝ) < (1 - t) * y + t * Real.sqrt (1 - y ^ 2) ∧
    (1 - t) * y + t * Real.sqrt (1 - y ^ 2) ≤ 2 ∧
    |(1 - t) - t * y / Real.sqrt (1 - y ^ 2)| ≤ 3 := by
  have h1y : (9 / 25 : ℝ) < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_lo : (3 / 5 : ℝ) < Real.sqrt (1 - y ^ 2) := by
    calc
      (3 / 5 : ℝ) = Real.sqrt (9 / 25) := by
        rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt (1 - y ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1y
  have hs_hi : Real.sqrt (1 - y ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - y ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
      _ = 1 := Real.sqrt_one
  have hw_lo : (1 / 2 : ℝ) < (1 - t) * y + t * Real.sqrt (1 - y ^ 2) := by
    have h1 : (1 - t) * (1 / 2) ≤ (1 - t) * y :=
      mul_le_mul_of_nonneg_left (by linarith [hy.1]) (by linarith [ht.2])
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith [hy.1]
    · have h2 : t * (1 / 2) < t * Real.sqrt (1 - y ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) ht0
      linarith
  have hw_hi : (1 - t) * y + t * Real.sqrt (1 - y ^ 2) ≤ 2 := by
    nlinarith [hy.1, hy.2, ht.1, ht.2, hs_hi]
  have hwx_abs : |(1 - t) - t * y / Real.sqrt (1 - y ^ 2)| ≤ 3 := by
    have hy_pos : 0 < y := by linarith [hy.1]
    have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := by linarith
    have h1 : |1 - t| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have h2 : |t * y / Real.sqrt (1 - y ^ 2)| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg ht.1 hy_pos.le) hs_pos.le), div_le_iff₀ hs_pos]
      nlinarith [ht.2, hy.2, hs_lo]
    linarith [abs_sub (1 - t) (t * y / Real.sqrt (1 - y ^ 2))]
  exact ⟨h1y, hs_lo, hs_hi, hw_lo, hw_hi, hwx_abs⟩

private theorem hasDerivAt_profile_sqrt {y : ℝ} (hy : y ∈ Ioo (1 / 2 : ℝ) (4 / 5)) :
    HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - z ^ 2)) (-y / Real.sqrt (1 - y ^ 2)) y := by
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h1y_pos
  have h1my : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * y) y := by
    have h0 := (hasDerivAt_pow 2 y).const_sub (1 : ℝ)
    refine h0.congr_deriv ?_; ring
  refine ((Real.hasDerivAt_sqrt h1y_pos.ne').comp y h1my).congr_deriv ?_
  field_simp [hs_pos.ne']

private theorem failureProfile_deriv_on_Ioo {p : ℝ} (hp : 2 < p) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ (1 - t) * x + t * Real.sqrt (1 - x ^ 2)
    let wx : ℝ → ℝ → ℝ := fun x t ↦ (1 - t) - t * x / Real.sqrt (1 - x ^ 2)
    ∀ x ∈ Ioo (1 / 2 : ℝ) (4 / 5),
      HasDerivAt (failureProfile p)
        ((p + 1) * p * ∫ t in (0 : ℝ)..1, (w x t) ^ (p - 1) * wx x t) x := by
  intro w wx x hx
  have hU_nhds : Ioo (1 / 2 : ℝ) (4 / 5) ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hEv : failureProfile p =ᶠ[𝓝 x]
      fun y : ℝ ↦ (p + 1) * ∫ t in Ioc (0 : ℝ) 1, (w y t) ^ p := by
    filter_upwards [hU_nhds] with y hy
    rw [failureProfile_eq_integral (by linarith) (by linarith [hy.1]) (by linarith [hy.2]),
      intervalIntegral.integral_of_le zero_le_one]
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun y t ↦ (w y t) ^ p
  let F' : ℝ → ℝ → ℝ := fun y t ↦ p * (w y t) ^ (p - 1) * wx y t
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards [hU_nhds] with y _
    exact (ContinuousOn.rpow_const (s := Ioc (0 : ℝ) 1) (by fun_prop)
      (fun _ _ ↦ Or.inr (by linarith))).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F x) μ := by
    have hcont : ContinuousOn (F x) (Icc (0 : ℝ) 1) :=
      ContinuousOn.rpow_const (by fun_prop) (fun _ _ ↦ Or.inr (by linarith))
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    have hcont : ContinuousOn (F' x) (Ioc (0 : ℝ) 1) := by
      dsimp only [F', w, wx]
      exact (continuousOn_const.mul
        (ContinuousOn.rpow_const (by fun_prop) (fun _ _ ↦ Or.inr (by linarith)))).mul (by fun_prop)
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  let B : ℝ := p * (2 : ℝ) ^ (p - 1) * 3
  have hbound : ∀ᵐ t ∂μ, ∀ y ∈ Ioo (1 / 2 : ℝ) (4 / 5), ‖F' y t‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    obtain ⟨_, _, _, hw1, hw2, hwx_abs⟩ := profile_kernel_bounds hy ⟨ht.1.le, ht.2⟩
    have hpow : (w y t) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
      rpow_le_rpow (by linarith) hw2 (by linarith)
    dsimp only [F', B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p),
      abs_of_nonneg (rpow_nonneg (by linarith) _)]
    have hpow_nn : 0 ≤ (w y t) ^ (p - 1) := rpow_nonneg (by linarith) _
    nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ p by linarith),
      mul_le_mul_of_nonneg_left hwx_abs (mul_nonneg (show 0 ≤ p by linarith) hpow_nn)]
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ Ioo (1 / 2 : ℝ) (4 / 5), HasDerivAt (fun z ↦ F z t) (F' y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    obtain ⟨_, _, _, hw1, _, _⟩ := profile_kernel_bounds hy ⟨ht.1.le, ht.2⟩
    have hsq := hasDerivAt_profile_sqrt hy
    have hw_d : HasDerivAt (fun z : ℝ ↦ w z t) (wx y t) y := by
      dsimp only [w, wx]
      exact (((hasDerivAt_id y).const_mul (1 - t)).fun_add (hsq.const_mul t)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl (by linarith))).comp y hw_d).congr_deriv rfl
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU_nhds hF_meas hF_int hF'_meas
    hbound (integrable_const B) hdiff).2
  have hd_mul := (hd_int.const_mul (p + 1)).congr_of_eventuallyEq hEv
  refine hd_mul.congr_deriv ?_
  dsimp only [F']
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ by ring)

/-- Vanishing first derivative `f'(1 / √2) = 0` of `failureProfile p` for `p > 2`
(`exps-moments.tex:717`). -/
theorem hasDerivAt_failureProfile_inv_sqrt_two {p : ℝ} (hp : 2 < p) :
    HasDerivAt (failureProfile p) 0 (1 / Real.sqrt 2) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hmem : (1 / Real.sqrt 2 : ℝ) ∈ Ioo (1 / 2 : ℝ) (4 / 5) := by
    constructor
    · rw [div_lt_div_iff₀ zero_lt_two hs2_pos]; nlinarith [hs2_sq]
    · rw [div_lt_div_iff₀ hs2_pos (by norm_num : (0 : ℝ) < 5)]; nlinarith [hs2_sq]
  have hd := failureProfile_deriv_on_Ioo hp (1 / Real.sqrt 2) hmem
  refine hd.congr_deriv ?_
  have h1mx : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    rw [div_pow, one_pow, hs2_sq, show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by
      rw [div_pow, one_pow, hs2_sq]; norm_num, Real.sqrt_sq (by positivity)]
  have hval : (∫ t in (0 : ℝ)..1,
      ((1 - t) * (1 / Real.sqrt 2) + t * Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) ^ (p - 1) *
        (1 - t - t * (1 / Real.sqrt 2) / Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2))) = 0 := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ((1 - t) * (1 / Real.sqrt 2) + t * Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) ^ (p - 1) *
          (1 - t - t * (1 / Real.sqrt 2) / Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) =
        (1 / Real.sqrt 2) ^ (p - 1) * (1 - 2 * t) := by
      intro t _
      rw [h1mx, mul_div_cancel_right₀ t (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)]
      congr 1
      · congr 1; ring
      · ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hlin : (∫ t in (0 : ℝ)..1, (1 - 2 * t : ℝ)) = 0 := by
      have hsub := intervalIntegral.integral_sub (μ := volume)
        (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ 2 * t)
        (continuous_const.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      rw [hsub, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id]
      norm_num
    rw [hlin, mul_zero]
  rw [hval, mul_zero]

/-- Exact second derivative `f''(1 / √2) = (1 / 3) * 2^(1 - p / 2) * p * (p + 1) * (p - 4)`
of `failureProfile p` for `p > 2` (`exps-moments.tex:717`). -/
theorem hasDerivAt_deriv_failureProfile_inv_sqrt_two {p : ℝ} (hp : 2 < p) :
    HasDerivAt (deriv (failureProfile p))
      ((1 / 3) * (2 : ℝ) ^ (1 - p / 2) * p * (p + 1) * (p - 4)) (1 / Real.sqrt 2) := by
  let x₀ : ℝ := 1 / Real.sqrt 2
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; positivity
  have hmem : x₀ ∈ Ioo (1 / 2 : ℝ) (4 / 5) := by
    dsimp only [x₀]
    constructor
    · rw [div_lt_div_iff₀ zero_lt_two hs2_pos]; nlinarith [hs2_sq]
    · rw [div_lt_div_iff₀ hs2_pos (by norm_num : (0 : ℝ) < 5)]; nlinarith [hs2_sq]
  have hU_nhds : Ioo (1 / 2 : ℝ) (4 / 5) ∈ 𝓝 x₀ := Ioo_mem_nhds hmem.1 hmem.2
  let w : ℝ → ℝ → ℝ := fun y t ↦ (1 - t) * y + t * Real.sqrt (1 - y ^ 2)
  let wx : ℝ → ℝ → ℝ := fun y t ↦ (1 - t) - t * y / Real.sqrt (1 - y ^ 2)
  let wxx : ℝ → ℝ → ℝ := fun y t ↦ -t / ((1 - y ^ 2) * Real.sqrt (1 - y ^ 2))
  let G : ℝ → ℝ → ℝ := fun y t ↦ (w y t) ^ (p - 1) * wx y t
  let G' : ℝ → ℝ → ℝ := fun y t ↦
    (p - 1) * (w y t) ^ (p - 2) * (wx y t) ^ 2 + (w y t) ^ (p - 1) * wxx y t
  have hEv : deriv (failureProfile p) =ᶠ[𝓝 x₀]
      fun y : ℝ ↦ (p + 1) * p * ∫ t in Ioc (0 : ℝ) 1, G y t := by
    filter_upwards [hU_nhds] with y hy
    rw [(failureProfile_deriv_on_Ioo hp y hy).deriv, intervalIntegral.integral_of_le zero_le_one]
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hG_meas : ∀ᶠ y in 𝓝 x₀, AEStronglyMeasurable (G y) μ := by
    filter_upwards [hU_nhds] with y _
    have hcont : ContinuousOn (G y) (Ioc (0 : ℝ) 1) := by
      dsimp only [G, w, wx]
      exact (ContinuousOn.rpow_const (by fun_prop) (fun _ _ ↦ Or.inr (by linarith))).mul
        (by fun_prop)
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hG_int : Integrable (G x₀) μ := by
    have hcont : ContinuousOn (G x₀) (Icc (0 : ℝ) 1) := by
      dsimp only [G, w, wx]
      exact (ContinuousOn.rpow_const (by fun_prop) (fun _ _ ↦ Or.inr (by linarith))).mul
        (by fun_prop)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hG'_meas : AEStronglyMeasurable (G' x₀) μ := by
    have hcont : ContinuousOn (G' x₀) (Ioc (0 : ℝ) 1) := by
      dsimp only [G', w, wx, wxx]
      have h1 : ContinuousOn (fun t : ℝ ↦ (w x₀ t) ^ (p - 2)) (Ioc (0 : ℝ) 1) :=
        ContinuousOn.rpow_const (by fun_prop) (fun _ _ ↦ Or.inr (by linarith))
      have h2 : ContinuousOn (fun t : ℝ ↦ (w x₀ t) ^ (p - 1)) (Ioc (0 : ℝ) 1) :=
        ContinuousOn.rpow_const (by fun_prop) (fun _ _ ↦ Or.inr (by linarith))
      exact ((continuousOn_const.mul h1).mul (by fun_prop)).add (h2.mul (by fun_prop))
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  let B : ℝ := (p - 1) * (2 : ℝ) ^ (p - 2) * 9 + (2 : ℝ) ^ (p - 1) * 5
  have hbound : ∀ᵐ t ∂μ, ∀ y ∈ Ioo (1 / 2 : ℝ) (4 / 5), ‖G' y t‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    obtain ⟨h1y_lo, hs_lo, _, hw1, hw2, hwx_abs⟩ := profile_kernel_bounds hy ⟨ht.1.le, ht.2⟩
    have h1y_pos : 0 < 1 - y ^ 2 := by linarith
    have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := by linarith
    have hp2 : (w y t) ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) :=
      rpow_le_rpow (by linarith) hw2 (by linarith)
    have hp1 : (w y t) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
      rpow_le_rpow (by linarith) hw2 (by linarith)
    have hwx_sq : (wx y t) ^ 2 ≤ 9 := by nlinarith [abs_le.mp hwx_abs]
    have hwxx_abs : |wxx y t| ≤ 5 := by
      dsimp only [wxx]
      rw [abs_div, abs_neg, abs_of_pos ht.1, abs_of_pos (mul_pos h1y_pos hs_pos),
        div_le_iff₀ (mul_pos h1y_pos hs_pos)]
      have hden : (27 / 125 : ℝ) < (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by nlinarith
      nlinarith [ht.2]
    dsimp only [G', B]
    have h1 : |(p - 1) * (w y t) ^ (p - 2) * (wx y t) ^ 2| ≤
        (p - 1) * (2 : ℝ) ^ (p - 2) * 9 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (rpow_nonneg (by linarith) _))
        (sq_nonneg _))]
      have h1a : (p - 1) * (w y t) ^ (p - 2) ≤ (p - 1) * (2 : ℝ) ^ (p - 2) :=
        mul_le_mul_of_nonneg_left hp2 (by linarith)
      exact mul_le_mul h1a hwx_sq (sq_nonneg _)
        (mul_nonneg (by linarith) (rpow_nonneg zero_le_two _))
    have h2 : |(w y t) ^ (p - 1) * wxx y t| ≤ (2 : ℝ) ^ (p - 1) * 5 := by
      rw [abs_mul, abs_of_nonneg (rpow_nonneg (by linarith) _)]
      exact mul_le_mul hp1 hwxx_abs (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    linarith [abs_add_le ((p - 1) * (w y t) ^ (p - 2) * (wx y t) ^ 2)
      ((w y t) ^ (p - 1) * wxx y t)]
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ Ioo (1 / 2 : ℝ) (4 / 5), HasDerivAt (fun z ↦ G z t) (G' y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    obtain ⟨h1y_lo, hs_lo, _, hw1, _, _⟩ := profile_kernel_bounds hy ⟨ht.1.le, ht.2⟩
    have h1y_pos : 0 < 1 - y ^ 2 := by linarith
    have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := by linarith
    have hsq := hasDerivAt_profile_sqrt hy
    have hw_d : HasDerivAt (fun z : ℝ ↦ w z t) (wx y t) y := by
      dsimp only [w, wx]
      exact (((hasDerivAt_id y).const_mul (1 - t)).fun_add (hsq.const_mul t)).congr_deriv (by ring)
    have hwx_d : HasDerivAt (fun z : ℝ ↦ wx z t) (wxx y t) y := by
      dsimp only [wx, wxx]
      have hnum : HasDerivAt (fun z : ℝ ↦ t * z) t y := by
        simpa using (hasDerivAt_id y).const_mul t
      have hdiv := hnum.fun_div hsq hs_pos.ne'
      refine (hdiv.const_sub (1 - t)).congr_deriv ?_
      have hsq_sq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1y_pos.le
      field_simp [hs_pos.ne', h1y_pos.ne']
      rw [hsq_sq]; ring
    have hpow_d : HasDerivAt (fun z : ℝ ↦ (w z t) ^ (p - 1))
        ((p - 1) * (w y t) ^ (p - 2) * wx y t) y := by
      have h0 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (by linarith))).comp y hw_d
      refine h0.congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
    exact (hpow_d.fun_mul hwx_d).congr_deriv (by dsimp only [G']; ring)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU_nhds hG_meas hG_int hG'_meas
    hbound (integrable_const B) hdiff).2
  have hd_mul := (hd_int.const_mul ((p + 1) * p)).congr_of_eventuallyEq hEv
  refine hd_mul.congr_deriv ?_
  have h1mx : Real.sqrt (1 - x₀ ^ 2) = x₀ := by
    dsimp only [x₀]
    rw [div_pow, one_pow, hs2_sq, show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by
      rw [div_pow, one_pow, hs2_sq]; norm_num, Real.sqrt_sq (by positivity)]
  have h1mx_val : 1 - x₀ ^ 2 = 1 / 2 := by
    dsimp only [x₀]; rw [div_pow, one_pow, hs2_sq]; norm_num
  have hG'_eval : ∀ t ∈ Ioc (0 : ℝ) 1,
      G' x₀ t = (p - 1) * x₀ ^ (p - 2) * (1 - 2 * t) ^ 2 +
        x₀ ^ (p - 1) * (-2 * t / x₀) := by
    intro t _
    dsimp only [G', w, wx, wxx]
    rw [h1mx, h1mx_val, mul_div_cancel_right₀ t hx₀_pos.ne']
    have hlin : (1 - t) * x₀ + t * x₀ = x₀ := by ring
    have hlin2 : 1 - t - t = 1 - 2 * t := by ring
    have hlin3 : -t / (1 / 2 * x₀) = -2 * t / x₀ := by field_simp [hx₀_pos.ne']
    rw [hlin, hlin2, hlin3]
  rw [setIntegral_congr_fun measurableSet_Ioc hG'_eval, ← intervalIntegral.integral_of_le
    zero_le_one]
  have hI1 : (∫ t in (0 : ℝ)..1, (1 - 2 * t : ℝ) ^ 2) = 1 / 3 := by
    have hexp : (fun t : ℝ ↦ (1 - 2 * t) ^ 2) = fun t ↦ (1 : ℝ) - 4 * t + 4 * t ^ 2 := by
      ext t; ring
    have hc1 : Continuous (fun t : ℝ ↦ (1 : ℝ) - 4 * t) := by fun_prop
    have hc2 : Continuous (fun t : ℝ ↦ (4 : ℝ) * t ^ 2) := by fun_prop
    have hc3 : Continuous (fun t : ℝ ↦ (4 : ℝ) * t) := by fun_prop
    rw [hexp,
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
        (hc3.intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  have hI2 : (∫ t in (0 : ℝ)..1, (-2 * t / x₀ : ℝ)) = -1 / x₀ := by
    have hexp : (fun t : ℝ ↦ -2 * t / x₀) = fun t ↦ (-2 / x₀) * t := by ext t; ring
    rw [hexp, intervalIntegral.integral_const_mul, integral_id]
    ring
  have hca : Continuous (fun t : ℝ ↦ (p - 1) * x₀ ^ (p - 2) * (1 - 2 * t) ^ 2) := by fun_prop
  have hcb : Continuous (fun t : ℝ ↦ x₀ ^ (p - 1) * (-2 * t / x₀)) := by fun_prop
  rw [intervalIntegral.integral_add (hca.intervalIntegrable 0 1) (hcb.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI1, hI2]
  have hx₀_pow1 : x₀ ^ (p - 1) * (-1 / x₀) = -x₀ ^ (p - 2) := by
    have h1 : x₀ ^ (p - 1) * x₀⁻¹ = x₀ ^ (p - 2) := by
      rw [← rpow_neg_one x₀, ← rpow_add hx₀_pos]; congr 1; ring
    calc
      x₀ ^ (p - 1) * (-1 / x₀) = -(x₀ ^ (p - 1) * x₀⁻¹) := by ring
      _ = -x₀ ^ (p - 2) := by rw [h1]
  have hx₀_two : x₀ ^ (p - 2) = (2 : ℝ) ^ (1 - p / 2) := by
    have hx₀_eq : x₀ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [x₀]
      rw [one_div, Real.sqrt_eq_rpow, ← rpow_neg zero_le_two]
    rw [hx₀_eq, ← rpow_mul zero_le_two]
    congr 1; ring
  rw [hx₀_pow1, hx₀_two]
  ring

private theorem continuousOn_failureProfile {p : ℝ} (hp : 0 < p) :
    ContinuousOn (failureProfile p) (Icc (0 : ℝ) (1 / Real.sqrt 2)) := by
  have hs2_ge : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hEq : Set.EqOn (failureProfile p)
      (fun x : ℝ ↦ (p + 1) * ∫ t in Ioc (0 : ℝ) 1,
        ((1 - t) * x + t * Real.sqrt (1 - x ^ 2)) ^ p) (Icc (0 : ℝ) (1 / Real.sqrt 2)) := by
    intro x hx
    rw [failureProfile_eq_integral (by linarith) hx.1 (le_trans hx.2 hs2_ge),
      intervalIntegral.integral_of_le zero_le_one]
  refine ContinuousOn.congr ?_ hEq
  refine continuousOn_const.mul ?_
  intro x₀ hx₀
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hcont : ContinuousAt
      (fun x : ℝ ↦ ∫ t, ((1 - t) * x + t * Real.sqrt (1 - x ^ 2)) ^ p ∂μ) x₀ := by
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ (3 : ℝ) ^ p)
      (Filter.Eventually.of_forall (fun x ↦
        (ContinuousOn.rpow_const (s := Ioc (0 : ℝ) 1) (by fun_prop)
          (fun _ _ ↦ Or.inr hp.le)).aestronglyMeasurable measurableSet_Ioc))
      ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhds (show x₀ - 1 < x₀ by linarith)
        (show x₀ < x₀ + 1 by linarith)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hx_le : |x| ≤ 2 := by
        rw [abs_le]
        have hx0_le : x₀ ≤ 1 := le_trans hx₀.2 hs2_ge
        constructor <;> linarith [hx.1, hx.2, hx₀.1]
      have hs_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by
        calc
          Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
          _ = 1 := Real.sqrt_one
      have harg_le : |(1 - t) * x + t * Real.sqrt (1 - x ^ 2)| ≤ 3 := by
        have h1 : |(1 - t) * x| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]; nlinarith [ht.1, abs_nonneg x]
        have h2 : |t * Real.sqrt (1 - x ^ 2)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg ht.1.le (Real.sqrt_nonneg _))]
          nlinarith [ht.1, ht.2, hs_le, Real.sqrt_nonneg (1 - x ^ 2)]
        linarith [abs_add_le ((1 - t) * x) (t * Real.sqrt (1 - x ^ 2))]
      rw [Real.norm_eq_abs]
      by_cases hnn : 0 ≤ (1 - t) * x + t * Real.sqrt (1 - x ^ 2)
      · rw [abs_of_nonneg (rpow_nonneg hnn p)]
        exact rpow_le_rpow hnn (le_trans (le_abs_self _) harg_le) hp.le
      · exact le_trans (Real.abs_rpow_le_abs_rpow _ p)
          (rpow_le_rpow (abs_nonneg _) harg_le hp.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      exact (Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr hp.le)).continuousAt
  exact hcont.continuousWithinAt

private theorem exists_points_failureProfile {p : ℝ} (hp : 4 < p) :
    (∃ x₁ ∈ Ioo (0 : ℝ) (1 / Real.sqrt 2), failureProfile p 0 < failureProfile p x₁) ∧
    (∃ x₂ ∈ Ioo (0 : ℝ) (1 / Real.sqrt 2),
      failureProfile p (1 / Real.sqrt 2) < failureProfile p x₂) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hinv_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  constructor
  · have hd0 := hasDerivWithinAt_failureProfile_zero (p := p) (by linarith)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd0
    have hd0_gt : Tendsto (slope (failureProfile p) 0) (𝓝[>] 0) (𝓝 1) :=
      hd0.mono_left (nhdsWithin_mono 0 (fun x hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩))
    have hgt : ∀ᶠ x in 𝓝[>] (0 : ℝ), (0 : ℝ) < slope (failureProfile p) 0 x :=
      hd0_gt.eventually (Ioi_mem_nhds zero_lt_one)
    have hboth : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        x ∈ Ioo (0 : ℝ) (1 / Real.sqrt 2) ∧ (0 : ℝ) < slope (failureProfile p) 0 x :=
      Filter.Eventually.and (Ioo_mem_nhdsGT hinv_pos) hgt
    obtain ⟨x₁, hx₁_mem, hx₁_slope⟩ := hboth.exists
    refine ⟨x₁, hx₁_mem, ?_⟩
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hx₁_mem.1] at hx₁_slope
    linarith
  · let x₀ : ℝ := 1 / Real.sqrt 2
    have hmem : x₀ ∈ Ioo (1 / 2 : ℝ) (4 / 5) := by
      dsimp only [x₀]
      constructor
      · rw [div_lt_div_iff₀ zero_lt_two hs2_pos]; nlinarith [hs2_sq]
      · rw [div_lt_div_iff₀ hs2_pos (by norm_num : (0 : ℝ) < 5)]; nlinarith [hs2_sq]
    have hd1 := hasDerivAt_failureProfile_inv_sqrt_two (p := p) (by linarith)
    have hd2 := hasDerivAt_deriv_failureProfile_inv_sqrt_two (p := p) (by linarith)
    have hc_pos : 0 < (1 / 3) * (2 : ℝ) ^ (1 - p / 2) * p * (p + 1) * (p - 4) := by
      have h1 : 0 < (2 : ℝ) ^ (1 - p / 2) := rpow_pos_of_pos zero_lt_two _
      have h2 : 0 < p - 4 := by linarith
      have h3 : 0 < p + 1 := by linarith
      positivity
    rw [hasDerivAt_iff_tendsto_slope] at hd2
    have hgt : {y : ℝ | (0 : ℝ) < slope (deriv (failureProfile p)) x₀ y} ∈ 𝓝[≠] x₀ :=
      hd2.eventually (Ioi_mem_nhds hc_pos)
    rcases Metric.mem_nhdsWithin_iff.mp hgt with ⟨δ, hδ_pos, hδ⟩
    let δ' : ℝ := min (δ / 2) ((x₀ - 1 / 2) / 2)
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith [hmem.1])
    let x₂ : ℝ := x₀ - δ'
    have hx₂_lo : 1 / 2 < x₂ := by
      dsimp only [x₂]; linarith [min_le_right (δ / 2) ((x₀ - 1 / 2) / 2), hmem.1]
    have hx₂_lt : x₂ < x₀ := by dsimp only [x₂]; linarith
    have hx₂_mem : x₂ ∈ Ioo (0 : ℝ) x₀ := ⟨by linarith, hx₂_lt⟩
    refine ⟨x₂, hx₂_mem, ?_⟩
    have hanti : StrictAntiOn (failureProfile p) (Icc x₂ x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x₂ x₀) ?_ ?_
      · exact (continuousOn_failureProfile (p := p) (by linarith)).mono
          (fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩)
      · intro y hy
        rw [interior_Icc] at hy
        have hdist : dist y x₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hy.2])]
          linarith [hy.1, min_le_left (δ / 2) ((x₀ - 1 / 2) / 2)]
        have hslope : (0 : ℝ) < slope (deriv (failureProfile p)) x₀ y :=
          hδ ⟨Metric.mem_ball.mpr hdist, ne_of_lt hy.2⟩
        rw [slope_def_field, hd1.deriv, sub_zero] at hslope
        by_contra hnn
        push Not at hnn
        have hle := div_nonpos_of_nonneg_of_nonpos hnn (by linarith [hy.2] : y - x₀ ≤ 0)
        linarith
    exact hanti ⟨le_rfl, hx₂_lt.le⟩ ⟨hx₂_lt.le, le_rfl⟩ hx₂_lt

/-- **Lemma 15 (interior local maximum, )**: for every `p > 4`,
`x ↦ M_p(x^2, 1 - x^2)` attains a local maximum at some point `x₀ ∈ (0, 1 / √2)`. -/
theorem exists_isLocalMax_lowMomentMp_two {p : ℝ} (hp : 4 < p) :
    ∃ x₀ ∈ Ioo (0 : ℝ) (1 / Real.sqrt 2),
      IsLocalMax (fun x : ℝ ↦ lowMomentMp p ![x ^ 2, 1 - x ^ 2]) x₀ := by
  have hinv_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hne : (Icc (0 : ℝ) (1 / Real.sqrt 2)).Nonempty := ⟨0, le_rfl, hinv_pos.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuousOn_failureProfile (p := p) (by linarith))
  obtain ⟨⟨x₁, hx₁_mem, hx₁_gt⟩, ⟨x₂, hx₂_mem, hx₂_gt⟩⟩ := exists_points_failureProfile hp
  have hx₀_ne0 : x₀ ≠ 0 := by
    intro h0
    subst h0
    have hle : failureProfile p x₁ ≤ failureProfile p 0 := hx₀_max ⟨hx₁_mem.1.le, hx₁_mem.2.le⟩
    linarith
  have hx₀_ne1 : x₀ ≠ 1 / Real.sqrt 2 := by
    intro h1
    subst h1
    have hle : failureProfile p x₂ ≤ failureProfile p (1 / Real.sqrt 2) :=
      hx₀_max ⟨hx₂_mem.1.le, hx₂_mem.2.le⟩
    linarith
  have hx₀_oo : x₀ ∈ Ioo (0 : ℝ) (1 / Real.sqrt 2) :=
    ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hx₀_ne0), lt_of_le_of_ne hx₀_mem.2 hx₀_ne1⟩
  refine ⟨x₀, hx₀_oo, ?_⟩
  have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hmax_prof : IsLocalMax (failureProfile p) x₀ :=
    hx₀_max.isLocalMax (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2)
  filter_upwards [hmax_prof] with x hx
  rw [failureProfile_def, failureProfile_def, div_le_div_iff_of_pos_right hG_pos] at hx
  exact hx

private def padTwo {n : ℕ} (hn : 2 ≤ n) (u v : ℝ) : Fin n → ℝ :=
  fun k ↦ if k = ⟨0, by omega⟩ then u else if k = ⟨1, by omega⟩ then v else 0

private theorem lowMomentMp_padTwo {n : ℕ} (hn : 2 ≤ n) (p u v : ℝ) :
    lowMomentMp p (padTwo hn u v) = lowMomentMp p ![u, v] := by
  let proj : (Fin n → ℝ) → (Fin 2 → ℝ) := fun ω k ↦ ω ⟨k.val, by omega⟩
  have hmeas_proj : Measurable proj :=
    measurable_pi_iff.mpr (fun k ↦ measurable_pi_apply (⟨k.val, by omega⟩ : Fin n))
  have hmp : MeasurePreserving proj (iidExpMeasure n) (iidExpMeasure 2) := by
    refine ⟨hmeas_proj, ?_⟩
    rw [iidExpMeasure_def, iidExpMeasure_def]
    symm
    refine Measure.pi_eq (fun s hs ↦ ?_)
    rw [Measure.map_apply hmeas_proj (MeasurableSet.univ_pi hs)]
    let t : Fin n → Set ℝ := fun j ↦ if h : j.val < 2 then s ⟨j.val, h⟩ else Set.univ
    have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ_pi, proj, t]
      constructor
      · intro h j
        split_ifs with hj
        · exact h ⟨j.val, hj⟩
        · trivial
      · intro h k
        have hk := h ⟨k.val, by omega⟩
        simpa [k.isLt] using hk
    rw [hpre, Measure.pi_pi]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; norm_num [i0, i1] at this
    have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) _ hi1_mem, Fin.prod_univ_two]
    have hrest : (∏ j ∈ (Finset.univ.erase i0).erase i1, expMeasure 1 (t j)) = 1 :=
      Finset.prod_eq_one (fun j hj ↦ by
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hge : ¬ j.val < 2 := by
          intro hlt
          have h0 : j.val ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
          have h1 : j.val ≠ 1 := fun hv ↦ hj1 (Fin.ext hv)
          omega
        dsimp only [t]
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hge)]
        exact measure_univ)
    rw [hrest, mul_one]
    simp [t, i0, i1]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; norm_num [i0, i1] at this
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  have hsum_eq : ∀ ω : Fin n → ℝ,
      (∑ j : Fin n, Real.sqrt (padTwo hn u v j) * ω j) =
        ∑ k : Fin 2, Real.sqrt (![u, v] k) * (proj ω) k := by
    intro ω
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_mem, Fin.sum_univ_two]
    have hrest : (∑ j ∈ (Finset.univ.erase i0).erase i1, Real.sqrt (padTwo hn u v j) * ω j) = 0 :=
      Finset.sum_eq_zero (fun j hj ↦ by
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [padTwo, i0, i1, hj0, hj1])
    rw [hrest, add_zero]
    simp [padTwo, proj, i0, i1, h01.symm]
  rw [lowMomentMp_def, lowMomentMp_def]
  simp_rw [hsum_eq]
  have hf_meas : AEStronglyMeasurable
      (fun η : Fin 2 → ℝ ↦ (∑ k : Fin 2, Real.sqrt (![u, v] k) * η k) ^ p) (iidExpMeasure 2) :=
    ((Finset.measurable_sum Finset.univ (fun k _ ↦
      measurable_const.mul (measurable_pi_apply k))).pow_const p).aestronglyMeasurable
  have hmap := integral_map hmeas_proj.aemeasurable (by rw [hmp.map_eq]; exact hf_meas)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

private theorem majorizedBy_padTwo_of_le {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / Real.sqrt 2) :
    TauCeti.MajorizedBy (padTwo hn (b ^ 2) (1 - b ^ 2)) (padTwo hn (a ^ 2) (1 - a ^ 2)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; norm_num [i0, i1] at this
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hb2 : b ^ 2 ≤ 1 / 2 := by
    have h1 : b * Real.sqrt 2 ≤ 1 := (le_div_iff₀ hs2_pos).mp hb
    have h2 : (b * Real.sqrt 2) ^ 2 ≤ 1 := by
      nlinarith [h1, mul_nonneg (show 0 ≤ b by linarith) hs2_pos.le]
    rw [mul_pow, hs2_sq] at h2; linarith
  have ha2 : a ^ 2 < b ^ 2 := by nlinarith
  have hden : 0 < 1 - 2 * a ^ 2 := by linarith
  let t : ℝ := (b ^ 2 - a ^ 2) / (1 - 2 * a ^ 2)
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := by
    dsimp only [t]
    constructor
    · exact div_nonneg (by linarith) hden.le
    · rw [div_le_one hden]; linarith
  have ht0 : (1 - t) * a ^ 2 + t * (1 - a ^ 2) = b ^ 2 := by
    rw [show (1 - t) * a ^ 2 + t * (1 - a ^ 2) = a ^ 2 + t * (1 - 2 * a ^ 2) by ring]
    dsimp only [t]; rw [div_mul_cancel₀ _ hden.ne']; ring
  have ht1 : (1 - t) * (1 - a ^ 2) + t * a ^ 2 = 1 - b ^ 2 := by
    rw [show (1 - t) * (1 - a ^ 2) + t * a ^ 2 = (1 - a ^ 2) - t * (1 - 2 * a ^ 2) by ring]
    dsimp only [t]; rw [div_mul_cancel₀ _ hden.ne']; ring
  have heq : padTwo hn (b ^ 2) (1 - b ^ 2) =
      (1 - t) • padTwo hn (a ^ 2) (1 - a ^ 2) +
        t • (padTwo hn (a ^ 2) (1 - a ^ 2) ∘ Equiv.swap i0 i1) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    by_cases hk0 : k = i0
    · subst hk0
      simp only [padTwo, i0, i1, ite_true, Equiv.swap_apply_left, h01.symm, ite_false]
      exact ht0.symm
    · by_cases hk1 : k = i1
      · subst hk1
        simp only [padTwo, i0, i1, h01.symm, ite_false, ite_true, Equiv.swap_apply_right]
        exact ht1.symm
      · simp [padTwo, i0, i1, hk0, hk1, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
  rw [heq]
  exact TauCeti.majorizedBy_convex_swap (padTwo hn (a ^ 2) (1 - a ^ 2)) i0 i1 ht_mem

/-- **Lemma 15 (failure of Schur-monotonicity, )**: for every `n ≥ 2` and
`p > 4`, `M_p` is neither Schur-convex nor Schur-concave on `{x : Fin n → ℝ | ∀ k, 0 ≤ x k}`. -/
theorem not_isSchurMonotone_lowMomentMp {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 4 < p) :
    ¬ TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp p) ∧
    ¬ TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp p) := by
  obtain ⟨⟨x₁, hx₁_mem, hx₁_gt⟩, ⟨x₂, hx₂_mem, hx₂_gt⟩⟩ := exists_points_failureProfile hp
  have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpad_nn : ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 / Real.sqrt 2 →
      ∀ k : Fin n, 0 ≤ padTwo hn (a ^ 2) (1 - a ^ 2) k := by
    intro a ha ha2 k
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have ha_sq : a ^ 2 ≤ 1 / 2 := by
      have h1 : a * Real.sqrt 2 ≤ 1 := (le_div_iff₀ hs2_pos).mp ha2
      have h2 : (a * Real.sqrt 2) ^ 2 ≤ 1 := by nlinarith [h1, mul_nonneg ha hs2_pos.le]
      rw [mul_pow, hs2_sq] at h2; linarith
    dsimp only [padTwo]
    split_ifs <;> nlinarith
  constructor
  · intro hconv
    have hmaj := majorizedBy_padTwo_of_le hn le_rfl hx₁_mem.1 hx₁_mem.2.le
    have hle := (TauCeti.isSchurConvexOn_iff.mp hconv)
      (hpad_nn hx₁_mem.1.le hx₁_mem.2.le) (hpad_nn le_rfl (by positivity)) hmaj
    rw [lowMomentMp_padTwo, lowMomentMp_padTwo] at hle
    rw [failureProfile_def, failureProfile_def, div_lt_div_iff_of_pos_right hG_pos] at hx₁_gt
    linarith
  · intro hconc
    have hmaj := majorizedBy_padTwo_of_le hn hx₂_mem.1.le hx₂_mem.2 le_rfl
    have hle := (TauCeti.isSchurConcaveOn_iff.mp hconc)
      (hpad_nn (by positivity) le_rfl) (hpad_nn hx₂_mem.1.le hx₂_mem.2.le) hmaj
    rw [lowMomentMp_padTwo, lowMomentMp_padTwo] at hle
    rw [failureProfile_def, failureProfile_def, div_lt_div_iff_of_pos_right hG_pos] at hx₂_gt
    linarith

/-! ### 3. Theorem 5: complete Schur-monotonicity characterization -/

/-- **Theorem 5**: for every integer `n ≥ 2`, the moment functional
`M_p(x_1, …, x_n) = 𝔼[(∑_{j=1}^n √(x_j) ℰ_j)^p]` on `ℝ_+^n` is:
1. Schur-convex for `-1 < p < 0`;
2. Schur-concave for `0 ≤ p ≤ 4`;
3. neither Schur-convex nor Schur-concave for `p > 4`. -/
theorem schur_monotonicity_lowMomentMp {n : ℕ} (hn : 2 ≤ n) :
    (∀ p : ℝ, -1 < p → p < 0 →
      TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp p)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 4 →
      TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp p)) ∧
    (∀ p : ℝ, 4 < p →
      ¬ TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp p) ∧
      ¬ TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ k, 0 ≤ x k} (lowMomentMp p)) :=
  ⟨fun _ hp1 hp0 ↦ isSchurConvexOn_lowMomentMp_neg hp1 hp0,
   fun _ hp0 hp4 ↦ isSchurConcaveOn_lowMomentMp hp0 hp4,
   fun _ hp4 ↦ not_isSchurMonotone_lowMomentMp hn hp4⟩

end Papers.arxiv_2602_03058

end
