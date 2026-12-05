module
/-
Source paper attribution (adapted work):
- Title: "A sharp logarithmic condition for the Hardy operator on L^1(0,\infty) and \ell^1"
- Creators: Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- Source: arXiv:2603.21252 (v1), https://arxiv.org/abs/2603.21252v1
- Copyright © 2026 Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
  (see Section 5 disclaimer of warranties).
- Adaptation: AI-generated Lean 4 formalization adapted from the source preprint; modifications
  consist of formalizing definitions, statements, proofs, and statement-discrepancy repairs in
  Lean 4. No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2603_21252.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hardy–Littlewood Local $L \log^+ L$ Theory for the Continuous Averaging Hardy Operator

This module formalizes under standard Lean axioms the local Hardy–Littlewood $L \log^+ L$
estimates for `hardyAvgOp` on `(0, a)` (`arXiv:2603.21252v1`, Section 1, Theorem 1.1), together with
counterexamples showing that the implicit constants in both parts (i) and (ii) must depend on
`a > 0` when both sides are required to be strictly positive.

## Main declarations

- Uniform-constant counterexamples (`a`-dependence of implicit constants):
  `not_exists_uniform_const_hardyAvgOp_Ioo_le_posLog`,
  `not_exists_uniform_const_posLog_le_hardyAvgOp_Ioo`
- Forward local $L \log^+ L$ estimates:
  `exists_const_integral_hardyAvgOp_Ioo_le_posLog`,
  `exists_const_integral_hardyAvgOp_Ioo_le_posLog_of_pos`,
  `integral_hardyAvgOp_Ioo_unit_le_posLog`
- Converse local $L \log^+ L$ estimates for antitone functions:
  `lintegral_eHardyAvgOp_Ioo_lt_top_iff_integrableOn_of_antitoneOn`,
  `exists_const_integral_mul_posLog_Ioo_le`,
  `exists_const_integral_mul_posLog_Ioo_le_of_pos`,
  `exists_const_integral_mul_posLog_Ioo_le_of_integrableOn`,
  `integral_mul_posLog_Ioo_unit_le`
-/

public section

namespace Papers.arxiv_2603_21252

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

/-- Counterexample showing that the implicit constant in the forward Hardy–Littlewood local
`L log⁺ L` inequality on `(0, a)` cannot be chosen independently of `a > 0`. -/
theorem not_exists_uniform_const_hardyAvgOp_Ioo_le_posLog :
    ¬ ∃ C > 0, ∀ a > 0, ∀ f : ℝ → ℝ, Measurable f → (∀ x > 0, 0 < f x) →
      IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) →
      IntegrableOn (hardyAvgOp f) (Ioo 0 a) →
      0 < ∫ x in Ioo 0 a, hardyAvgOp f x →
      0 < 1 + ∫ x in Ioo 0 a, f x * log⁺ (f x) →
      ∫ x in Ioo 0 a, hardyAvgOp f x ≤ C * (1 + ∫ x in Ioo 0 a, f x * log⁺ (f x)) := by
  rintro ⟨C, hC, hbound⟩
  let a : ℝ := 2 * C + 2
  have ha : 0 < a := by linarith
  let f : ℝ → ℝ := fun _ ↦ 1 / 2
  have hposLog_half : log⁺ (1 / 2 : ℝ) = 0 := (Real.posLog_eq_zero_iff (1 / 2)).mpr (by norm_num)
  have hf_int : IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) := by
    simp only [f, hposLog_half, mul_zero]; exact integrableOn_zero
  have hQ_eq : ∀ x ∈ Ioo (0 : ℝ) a, hardyAvgOp f x = 1 / 2 := fun x hx ↦ by
    rw [hardyAvgOp_def, hardyOp_def, show ∫ _ in Ioo (0 : ℝ) x, (1 / 2 : ℝ) = x * (1 / 2) by
      simp [hx.1.le], ← mul_assoc, inv_mul_cancel₀ hx.1.ne', one_mul]
  have hQ_int : IntegrableOn (hardyAvgOp f) (Ioo 0 a) :=
    (integrableOn_const (C := (1 / 2 : ℝ)) (by simp)).congr_fun
      (fun x hx ↦ (hQ_eq x hx).symm) measurableSet_Ioo
  have hLHS : ∫ x in Ioo 0 a, hardyAvgOp f x = a / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo hQ_eq, setIntegral_const,
      Real.volume_real_Ioo_of_le ha.le, sub_zero, smul_eq_mul]; ring
  have hRHS : ∫ x in Ioo 0 a, f x * log⁺ (f x) = 0 := by
    simp only [f, hposLog_half, mul_zero, integral_zero]
  have hLHS_pos : 0 < ∫ x in Ioo 0 a, hardyAvgOp f x := by rw [hLHS]; positivity
  have hRHS_pos : 0 < 1 + ∫ x in Ioo 0 a, f x * log⁺ (f x) := by rw [hRHS]; norm_num
  have hle := hbound a ha f measurable_const (fun _ _ ↦ by norm_num) hf_int hQ_int
    hLHS_pos hRHS_pos
  rw [hLHS, hRHS, add_zero, mul_one] at hle; linarith

/-- Counterexample showing that the implicit constant in the converse Hardy–Littlewood local
`L log⁺ L` inequality for decreasing positive functions on `(0, a)` cannot be chosen
independently of `a > 0`. -/
theorem not_exists_uniform_const_posLog_le_hardyAvgOp_Ioo :
    ¬ ∃ C > 0, ∀ a > 0, ∀ f : ℝ → ℝ, Measurable f → (∀ x > 0, 0 < f x) →
      StrictAntiOn f (Ioi 0) →
      (∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤) →
      0 < ∫ x in Ioo 0 a, f x * log⁺ (f x) →
      0 < 1 + (∫ x in Ioo 0 a, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 a, hardyAvgOp f x) →
      ∫ x in Ioo 0 a, f x * log⁺ (f x) ≤
        C * (1 + (∫ x in Ioo 0 a, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 a, hardyAvgOp f x)) := by
  rintro ⟨C, hC, hbound⟩
  let a : ℝ := min (1 : ℝ) (Real.exp (-(Real.exp 1 * C + 2)))
  have ha_pos : 0 < a := lt_min zero_lt_one (Real.exp_pos _)
  have ha_le_one : a ≤ 1 := min_le_left _ _
  have hlog_inv_ge : Real.exp 1 * C + 2 ≤ Real.log (1 / a) := by
    rw [one_div, Real.log_inv, le_neg]
    exact (Real.log_le_log ha_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
  let f : ℝ → ℝ := fun x ↦ a⁻¹ * Real.exp (-x)
  have hf_meas : Measurable f :=
    measurable_const.mul (Real.continuous_exp.measurable.comp measurable_neg)
  have hf_pos : ∀ x > 0, 0 < f x := fun x _ ↦ mul_pos (inv_pos.mpr ha_pos) (Real.exp_pos _)
  have hf_anti : StrictAntiOn f (Ioi 0) := fun x _ y _ hxy ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) (inv_pos.mpr ha_pos)
  have hQ_le : ∀ x ∈ Ioo (0 : ℝ) a, hardyAvgOp f x ≤ a⁻¹ := fun x hx ↦ by
    have hf_le : ∀ t ∈ Ioo (0 : ℝ) x, f t ≤ a⁻¹ := fun t ht ↦ by
      simpa [f] using mul_le_of_le_one_right (inv_pos.mpr ha_pos).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))
    have hf_int : IntegrableOn f (Ioo 0 x) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono Ioo_subset_Icc_self le_rfl
    have hH_le : ∫ t in Ioo 0 x, f t ≤ x * a⁻¹ := by
      simpa [Real.volume_Ioo, hx.1.le] using
        setIntegral_mono_on hf_int (integrableOn_const (by simp)) measurableSet_Ioo hf_le
    rw [hardyAvgOp_def, hardyOp_def]
    calc x⁻¹ * ∫ t in Ioo 0 x, f t ≤ x⁻¹ * (x * a⁻¹) :=
          mul_le_mul_of_nonneg_left hH_le (inv_nonneg.mpr hx.1.le)
      _ = a⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hx.1.ne', one_mul]
  have heQ_lt : ∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤ := by
    have hpt : ∀ x ∈ Ioo (0 : ℝ) a,
        eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x ≤ ENNReal.ofReal a⁻¹ := fun x hx ↦ by
      have hf_le_e : ∀ t ∈ Ioo (0 : ℝ) x, ENNReal.ofReal (f t) ≤ ENNReal.ofReal a⁻¹ := fun t ht ↦
        ENNReal.ofReal_le_ofReal (by
          simpa [f] using mul_le_of_le_one_right (inv_pos.mpr ha_pos).le
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)))
      have hH : ∫⁻ t in Ioo 0 x, ENNReal.ofReal (f t) ≤ ENNReal.ofReal x * ENNReal.ofReal a⁻¹ :=
        (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hf_le_e)).trans_eq
          (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm])
      rw [eHardyAvgOp_def, eHardyOp_def]
      refine (mul_le_mul_right hH _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.1.le),
        inv_mul_cancel₀ hx.1.ne', ENNReal.ofReal_one, one_mul]
    exact ((setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpt)).trans_eq
      (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero])).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hQ_int : IntegrableOn (hardyAvgOp f) (Ioo 0 a) := by
    have hf_loc : ∀ x > 0, IntegrableOn f (Ioo 0 x) := fun x _ ↦
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono Ioo_subset_Icc_self le_rfl
    exact (integrableOn_const (C := a⁻¹) (by simp)).mono'
      (((continuousOn_hardyAvgOp_Ioi hf_loc).mono Ioo_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        rw [Real.norm_of_nonneg (hardyAvgOp_nonneg (fun t ht ↦ (hf_pos t ht).le) x)]
        exact hQ_le x hx)
  have hK_le : ∫ x in Ioo 0 a, hardyAvgOp f x ≤ 1 := by
    simpa [Real.volume_Ioo, ha_pos.le, mul_inv_cancel₀ ha_pos.ne'] using
      setIntegral_mono_on hQ_int (integrableOn_const (by simp)) measurableSet_Ioo hQ_le
  have hK_nn : 0 ≤ ∫ x in Ioo 0 a, hardyAvgOp f x :=
    setIntegral_nonneg measurableSet_Ioo fun x _ ↦ hardyAvgOp_nonneg (fun t ht ↦ (hf_pos t ht).le) x
  have hRHS_eq : (∫ x in Ioo 0 a, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 a, hardyAvgOp f x) = 0 := by
    rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg hK_nn]; exact hK_le), mul_zero]
  have hf_log_int : IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) :=
    ((by fun_prop : Continuous f).mul
      (Real.continuous_posLog.comp (by fun_prop))).continuousOn.integrableOn_Icc.mono
      Ioo_subset_Icc_self le_rfl
  have hLHS_lb : (Real.log (1 / a) - 1) / Real.exp 1 ≤ ∫ x in Ioo 0 a, f x * log⁺ (f x) := by
    have hpt : ∀ x ∈ Ioo (0 : ℝ) a,
        (Real.log (1 / a) - 1) / (a * Real.exp 1) ≤ f x * log⁺ (f x) := fun x hx ↦ by
      have hexp_le : Real.exp (-1) ≤ Real.exp (-x) :=
        Real.exp_le_exp.mpr (neg_le_neg (hx.2.le.trans ha_le_one))
      have hf_lb : (a * Real.exp 1)⁻¹ ≤ f x := by
        calc (a * Real.exp 1)⁻¹ = a⁻¹ * Real.exp (-1) := by rw [mul_inv, Real.exp_neg]
          _ ≤ a⁻¹ * Real.exp (-x) := mul_le_mul_of_nonneg_left hexp_le (inv_pos.mpr ha_pos).le
      have hlog_lb : Real.log (1 / a) - 1 ≤ log⁺ (f x) := by
        calc Real.log (1 / a) - 1 = Real.log (a⁻¹ * Real.exp (-1)) := by
              rw [Real.log_mul (inv_pos.mpr ha_pos).ne' (Real.exp_pos _).ne',
                Real.log_exp, one_div, Real.log_inv]; ring
          _ ≤ Real.log (f x) := Real.log_le_log (mul_pos (inv_pos.mpr ha_pos) (Real.exp_pos _))
                (mul_le_mul_of_nonneg_left hexp_le (inv_pos.mpr ha_pos).le)
          _ ≤ log⁺ (f x) := le_max_right _ _
      have hlog_nn : 0 ≤ Real.log (1 / a) - 1 := by
        have : 0 ≤ Real.exp 1 * C := mul_nonneg (Real.exp_pos _).le hC.le; linarith
      calc (Real.log (1 / a) - 1) / (a * Real.exp 1)
          = (a * Real.exp 1)⁻¹ * (Real.log (1 / a) - 1) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ f x * (Real.log (1 / a) - 1) := mul_le_mul_of_nonneg_right hf_lb hlog_nn
        _ ≤ f x * log⁺ (f x) := mul_le_mul_of_nonneg_left hlog_lb (hf_pos x hx.1).le
    have h1 := setIntegral_mono_on (integrableOn_const (by simp)) hf_log_int measurableSet_Ioo hpt
    have heval : ∫ _ in Ioo (0 : ℝ) a, (Real.log (1 / a) - 1) / (a * Real.exp 1) =
        (Real.log (1 / a) - 1) / Real.exp 1 := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le ha_pos.le, sub_zero, smul_eq_mul]
      field_simp [ha_pos.ne']
    rwa [heval] at h1
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hLHS_pos : 0 < ∫ x in Ioo 0 a, f x * log⁺ (f x) :=
    (div_pos (by nlinarith) hexp_pos).trans_le hLHS_lb
  have hRHS_pos : 0 < 1 +
    (∫ x in Ioo 0 a, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 a, hardyAvgOp f x) := by
    rw [hRHS_eq]; norm_num
  have hbd := hbound a ha_pos f hf_meas hf_pos hf_anti heQ_lt hLHS_pos hRHS_pos
  rw [hRHS_eq, add_zero, mul_one] at hbd
  have h1 : Real.log (1 / a) - 1 ≤ Real.exp 1 * C := by
    have := mul_le_mul_of_nonneg_left (hLHS_lb.trans hbd) hexp_pos.le
    rwa [mul_div_cancel₀ _ hexp_pos.ne'] at this
  linarith

/-- Pointwise Young-type inequality `(1 / 2) * u * log (a / t) ≤ u * log⁺ u + sqrt (a / t)`. -/
private lemma half_mul_log_div_le_mul_posLog_add_sqrt {u a t : ℝ} (hu : 0 ≤ u)
    (ht : 0 < t) (hta : t < a) :
    (1 / 2 : ℝ) * u * Real.log (a / t) ≤ u * log⁺ u + Real.sqrt (a / t) := by
  have hat_pos : 0 < a / t := div_pos (ht.trans hta) ht
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.sqrt_nonneg]
  · have harg_pos : 0 < Real.sqrt (a / t) / u := div_pos (Real.sqrt_pos.mpr hat_pos) hu_pos
    have hlog_sqrt := Real.log_le_sub_one_of_pos harg_pos
    rw [Real.log_div (Real.sqrt_pos.mpr hat_pos).ne' hu_pos.ne', Real.sqrt_eq_rpow,
      Real.log_rpow hat_pos] at hlog_sqrt
    have hmul := mul_le_mul_of_nonneg_left hlog_sqrt hu_pos.le
    have h1 : u * ((1 / 2 : ℝ) * Real.log (a / t) - Real.log u) =
        (1 / 2 : ℝ) * u * Real.log (a / t) - u * Real.log u := by ring
    have h2 : u * ((a / t) ^ (1 / 2 : ℝ) / u - 1) = Real.sqrt (a / t) - u := by
      rw [← Real.sqrt_eq_rpow]
      field_simp [hu_pos.ne']
    rw [h1, h2] at hmul
    have hu_posLog : u * Real.log u ≤ u * log⁺ u :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hu_pos.le
    linarith [hu_pos.le]

/-- Pointwise bound `u ≤ Real.exp 1 + u * log⁺ u` for all `u ≥ 0`. -/
private lemma self_le_exp_one_add_mul_posLog {u : ℝ} (hu : 0 ≤ u) :
    u ≤ Real.exp 1 + u * log⁺ u := by
  rcases le_or_gt u (Real.exp 1) with hle | hgt
  · exact hle.trans (le_add_of_nonneg_right (mul_nonneg hu Real.posLog_nonneg))
  · have h1 : 1 ≤ u := (one_le_exp zero_le_one).trans hgt.le
    have hlog1 : 1 ≤ Real.log u := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hgt.le
    have hlog_eq : log⁺ u = Real.log u := Real.posLog_eq_log (by rw [abs_of_nonneg hu]; exact h1)
    calc u = u * 1 := (mul_one u).symm
      _ ≤ u * log⁺ u := mul_le_mul_of_nonneg_left (hlog_eq ▸ hlog1) hu
      _ ≤ Real.exp 1 + u * log⁺ u := le_add_of_nonneg_left (Real.exp_pos 1).le

/-- Pointwise bound `K ≤ Real.exp 1 * (1 + K * log⁺ K)` for all `K ≥ 0`. -/
private lemma self_le_exp_one_mul_one_add_mul_posLog {K : ℝ} (hK : 0 ≤ K) :
    K ≤ Real.exp 1 * (1 + K * log⁺ K) := by
  have hexp : 1 ≤ Real.exp 1 := one_le_exp zero_le_one
  rcases le_or_gt K (Real.exp 1) with hle | hgt
  · calc K ≤ Real.exp 1 := hle
      _ = Real.exp 1 * 1 := (mul_one _).symm
      _ ≤ Real.exp 1 * (1 + K * log⁺ K) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hK Real.posLog_nonneg))
            (Real.exp_pos 1).le
  · have h1 : 1 ≤ K := hexp.trans hgt.le
    have hlog1 : 1 ≤ Real.log K := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hgt.le
    have hlog_eq : log⁺ K = Real.log K := Real.posLog_eq_log (by rw [abs_of_nonneg hK]; exact h1)
    calc K ≤ K * log⁺ K := by simpa [hlog_eq] using mul_le_mul_of_nonneg_left hlog1 hK
      _ ≤ 1 + K * log⁺ K := le_add_of_nonneg_left zero_le_one
      _ = 1 * (1 + K * log⁺ K) := (one_mul _).symm
      _ ≤ Real.exp 1 * (1 + K * log⁺ K) :=
          mul_le_mul_of_nonneg_right hexp
            (add_nonneg zero_le_one (mul_nonneg hK Real.posLog_nonneg))

/-- Exact Tonelli identity on `(0, a)` for `eHardyAvgOp`. -/
private lemma setLIntegral_Ioo_eHardyAvgOp (a : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioo 0 a, eHardyAvgOp g x =
      ∫⁻ t in Ioo 0 a, g t * ENNReal.ofReal (Real.log (a / t)) := by
  let g' : ℝ → ℝ≥0∞ := hg.mk g
  have hg'_m : Measurable g' := hg.measurable_mk
  have hcongr1 : ∫⁻ x in Ioo 0 a, eHardyAvgOp g x = ∫⁻ x in Ioo 0 a, eHardyAvgOp g' x :=
    setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ eHardyAvgOp_congr_ae hg.ae_eq_mk x
  have hcongr2 : ∫⁻ t in Ioo 0 a, g t * ENNReal.ofReal (Real.log (a / t)) =
      ∫⁻ t in Ioo 0 a, g' t * ENNReal.ofReal (Real.log (a / t)) :=
    lintegral_congr_ae (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hg.ae_eq_mk] with
        t ht
      rw [ht])
  rw [hcongr1, hcongr2]
  let F : ℝ → ℝ → ℝ≥0∞ := fun x t ↦ if t < x then ENNReal.ofReal x⁻¹ * g' t else 0
  have hF_m : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((ENNReal.measurable_ofReal.comp (measurable_inv.comp measurable_fst)).mul
        (hg'_m.comp measurable_snd)) measurable_const
  have hLHS : ∫⁻ x in Ioo 0 a, eHardyAvgOp g' x =
      ∫⁻ x in Ioo 0 a, ∫⁻ t in Ioo 0 a, F x t := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [eHardyAvgOp_def, eHardyOp_def, ← lintegral_const_mul _ hg'_m]
    have hsub : ∀ t ∈ Ioo (0 : ℝ) x, ENNReal.ofReal x⁻¹ * g' t = F x t := fun t ht ↦ by
      simp only [F, ht.2, ↓reduceIte]
    rw [setLIntegral_congr_fun measurableSet_Ioo hsub,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht1 : t ∈ Ioo (0 : ℝ) x
    · have ht_a : t ∈ Ioo (0 : ℝ) a := ⟨ht1.1, ht1.2.trans_le hx.2.le⟩
      rw [indicator_of_mem ht1, indicator_of_mem ht_a]
    · by_cases ht2 : t ∈ Ioo (0 : ℝ) a
      · have hnt : ¬ t < x := fun h ↦ ht1 ⟨ht2.1, h⟩
        rw [indicator_of_notMem ht1, indicator_of_mem ht2]; simp only [F, hnt, ↓reduceIte]
      · rw [indicator_of_notMem ht1, indicator_of_notMem ht2]
  have hRHS : ∫⁻ t in Ioo 0 a, g' t * ENNReal.ofReal (Real.log (a / t)) =
      ∫⁻ t in Ioo 0 a, ∫⁻ x in Ioo 0 a, F x t := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hind : ∫⁻ x in Ioo 0 a, F x t = ∫⁻ x in Ioo t a, ENNReal.ofReal x⁻¹ * g' t := by
      have hsub : ∀ x ∈ Ioo (0 : ℝ) a,
          F x t = (Ioo t a).indicator (fun x ↦ ENNReal.ofReal x⁻¹ * g' t) x := fun x hx ↦ by
        by_cases htx : t < x
        · have hx_ta : x ∈ Ioo t a := ⟨htx, hx.2⟩
          simp only [F, htx, ↓reduceIte, hx_ta, indicator_of_mem]
        · simp only [F, htx, ↓reduceIte]
          rw [indicator_of_notMem (fun h : x ∈ Ioo t a ↦ htx h.1)]
      rw [setLIntegral_congr_fun measurableSet_Ioo hsub, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_left ht.1.le)]
    have hcomm : ∫⁻ x in Ioo t a, ENNReal.ofReal x⁻¹ * g' t =
        g' t * ∫⁻ x in Ioo t a, ENNReal.ofReal x⁻¹ := by
      rw [show (fun x ↦ ENNReal.ofReal x⁻¹ * g' t) = fun x ↦ g' t * ENNReal.ofReal x⁻¹ from
        funext fun x ↦ mul_comm _ _]
      exact lintegral_const_mul (g' t) (ENNReal.measurable_ofReal.comp measurable_inv)
    have hlog_eq : ∫⁻ x in Ioo t a, ENNReal.ofReal x⁻¹ = ENNReal.ofReal (Real.log (a / t)) := by
      have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo t a) :=
        (continuousOn_inv₀.mono fun x (hx : x ∈ Icc t a) ↦
          ne_of_gt (ht.1.trans_le hx.1)).integrableOn_Icc.mono Ioo_subset_Icc_self le_rfl
      have heval : ∫ x in Ioo t a, x⁻¹ = Real.log (a / t) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.2.le,
          integral_inv_of_pos ht.1 (ht.1.trans ht.2)]
      rw [← heval, ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
          inv_nonneg.mpr (ht.1.trans hx.1).le)]
    rw [hind, hcomm, hlog_eq]
  rw [hLHS, hRHS]
  exact lintegral_lintegral_swap hF_m.aemeasurable

private lemma aestronglyMeasurable_hardyAvgOp_Ioo {a : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioo 0 a)) :
    AEStronglyMeasurable (hardyAvgOp f) (volume.restrict (Ioo 0 a)) := by
  have hcont : ContinuousOn (hardyAvgOp f) (Ioo 0 a) := fun x hx ↦ by
    obtain ⟨b, hxb, hba⟩ := exists_between hx.2
    have hIoo : IntegrableOn f (Ioc 0 b) :=
      (hf_int.mono_set (Ioo_subset_Ioo_right hba.le)).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hprim : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, f t) (uIcc 0 b) :=
      intervalIntegral.continuousOn_primitive_interval
        (by rwa [uIcc_of_le (hx.1.trans hxb).le, integrableOn_Icc_iff_integrableOn_Ioc])
    have heq : (fun y ↦ y⁻¹ * ∫ t in (0 : ℝ)..y, f t) =ᶠ[𝓝 x] hardyAvgOp f := by
      filter_upwards [Ioo_mem_nhds hx.1 hxb] with y hy
      rw [hardyAvgOp_def, hardyOp_def, intervalIntegral.integral_of_le hy.1.le,
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hmem : uIcc 0 b ∈ 𝓝 x := by
      rw [uIcc_of_le (hx.1.trans hxb).le]; exact Icc_mem_nhds hx.1 hxb
    exact (((continuousAt_inv₀ hx.1.ne').mul
      ((hprim x (mem_of_mem_nhds hmem)).continuousAt hmem)).congr heq).continuousWithinAt
  exact hcont.aestronglyMeasurable measurableSet_Ioo

private lemma integral_hardyAvgOp_Ioo_eq_log_div {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Ioi 0))) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_int : IntegrableOn f (Ioo 0 a))
    (h_e_or_int : (∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤) ∨
      IntegrableOn (fun t ↦ f t * Real.log (a / t)) (Ioo 0 a)) :
    IntegrableOn (hardyAvgOp f) (Ioo 0 a) ∧
      IntegrableOn (fun t ↦ f t * Real.log (a / t)) (Ioo 0 a) ∧
      ∫ x in Ioo 0 a, hardyAvgOp f x = ∫ t in Ioo 0 a, f t * Real.log (a / t) := by
  have hf_loc : ∀ x ∈ Ioo (0 : ℝ) a, IntegrableOn f (Ioo 0 x) := fun x hx ↦
    hf_int.mono_set (Ioo_subset_Ioo_right hx.2.le)
  have hQ_eq_e : ∀ x ∈ Ioo (0 : ℝ) a, ENNReal.ofReal (hardyAvgOp f x) =
      eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x := fun x hx ↦ by
    rw [hardyAvgOp_def, hardyOp_def, ENNReal.ofReal_mul (inv_nonneg.mpr hx.1.le),
      ofReal_integral_eq_lintegral_ofReal (hf_loc x hx)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hf_nn t ht.1),
      eHardyAvgOp_def, eHardyOp_def]
  have hTonelli : ∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x =
      ∫⁻ t in Ioo 0 a, ENNReal.ofReal (f t * Real.log (a / t)) := by
    rw [setLIntegral_Ioo_eHardyAvgOp a hf_meas.ennreal_ofReal]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [ENNReal.ofReal_mul (hf_nn t ht.1)]
  have hlog_meas : AEStronglyMeasurable (fun t ↦ f t * Real.log (a / t))
      (volume.restrict (Ioo 0 a)) :=
    (hf_meas.mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).aestronglyMeasurable.mul
      (((continuousOn_const.div continuousOn_id fun t (ht : t ∈ Ioo 0 a) ↦ ne_of_gt ht.1).log
        fun t (ht : t ∈ Ioo 0 a) ↦ (div_pos ha ht.1).ne').aestronglyMeasurable measurableSet_Ioo)
  have hQ_meas := aestronglyMeasurable_hardyAvgOp_Ioo hf_int
  have hboth : IntegrableOn (hardyAvgOp f) (Ioo 0 a) ∧
      IntegrableOn (fun t ↦ f t * Real.log (a / t)) (Ioo 0 a) := by
    rcases h_e_or_int with h_e | h_log
    · refine ⟨⟨hQ_meas, ?_⟩, ⟨hlog_meas, ?_⟩⟩
      · rw [HasFiniteIntegral]
        rwa [setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [Real.eNorm_eq_ofReal (hardyAvgOp_nonneg hf_nn x), hQ_eq_e x hx]]
      · rw [HasFiniteIntegral]
        have hcongr : ∫⁻ t in Ioo 0 a, ‖f t * Real.log (a / t)‖ₑ =
            ∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x := by
          rw [hTonelli]
          exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            rw [Real.eNorm_eq_ofReal (mul_nonneg (hf_nn t ht.1)
              (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le)]
        rwa [hcongr]
    · refine ⟨⟨hQ_meas, ?_⟩, h_log⟩
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ x in Ioo 0 a, ‖hardyAvgOp f x‖ₑ =
          ∫⁻ t in Ioo 0 a, ENNReal.ofReal (f t * Real.log (a / t)) := by
        rw [← hTonelli]
        exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          rw [Real.eNorm_eq_ofReal (hardyAvgOp_nonneg hf_nn x), hQ_eq_e x hx]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal h_log
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          mul_nonneg (hf_nn t ht.1) (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le)]
      exact ENNReal.ofReal_lt_top
  refine ⟨hboth.1, hboth.2, ?_⟩
  have heq : ENNReal.ofReal (∫ x in Ioo 0 a, hardyAvgOp f x) =
      ENNReal.ofReal (∫ t in Ioo 0 a, f t * Real.log (a / t)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hboth.1
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ hardyAvgOp_nonneg hf_nn x),
      ofReal_integral_eq_lintegral_ofReal hboth.2
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          mul_nonneg (hf_nn t ht.1) (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le),
      ← hTonelli]
    exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ hQ_eq_e x hx
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioo fun x _ ↦ hardyAvgOp_nonneg hf_nn x)
    (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (hf_nn t ht.1) (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le)).mp heq

private lemma hardyAvgOp_Ioo_le_of_posLog {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Ioi 0))) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_log_int : IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a)) :
    IntegrableOn (hardyAvgOp f) (Ioo 0 a) ∧
      ∫ x in Ioo 0 a, hardyAvgOp f x ≤ (2 * ∫ x in Ioo 0 a, f x * log⁺ (f x)) + 4 * a := by
  have hf_int_Ioo : IntegrableOn f (Ioo 0 a) := by
    have hsum : IntegrableOn (fun t ↦ Real.exp 1 + f t * log⁺ (f t)) (Ioo 0 a) :=
      (integrableOn_const (by simp)).add hf_log_int
    refine hsum.mono'
      (hf_meas.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn t ht.1)]
    exact (self_le_exp_one_add_mul_posLog (hf_nn t ht.1)).trans_eq rfl
  have hsqrt_fun : ∀ t ∈ Ioo (0 : ℝ) a, Real.sqrt (a / t) = Real.sqrt a * t ^ (-(1 / 2 : ℝ)) :=
    fun t ht ↦ by
      rw [div_eq_mul_inv, Real.sqrt_mul ha.le, Real.sqrt_inv, Real.sqrt_eq_rpow,
        Real.rpow_neg ht.1.le, Real.sqrt_eq_rpow]
  have hsqrt_int : IntegrableOn (fun t ↦ Real.sqrt (a / t)) (Ioo 0 a) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.sqrt a * t ^ (-(1 / 2 : ℝ))) (Ioo 0 a) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr
        (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul (Real.sqrt a)
    exact h1.congr_fun (fun t ht ↦ (hsqrt_fun t ht).symm) measurableSet_Ioo
  have hsqrt_eval : ∫ t in Ioo 0 a, Real.sqrt (a / t) = 2 * a := by
    rw [setIntegral_congr_fun measurableSet_Ioo hsqrt_fun, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    calc Real.sqrt a * (Real.sqrt a / (1 / 2)) = 2 * (Real.sqrt a * Real.sqrt a) := by ring
      _ = 2 * a := by rw [Real.mul_self_sqrt ha.le]
  have hlog_div_int : IntegrableOn (fun t ↦ f t * Real.log (a / t)) (Ioo 0 a) := by
    have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (a / t)) (Ioo 0 a) :=
      (continuousOn_const.div continuousOn_id fun t (ht : t ∈ Ioo 0 a) ↦ ne_of_gt ht.1).log
        fun t (ht : t ∈ Ioo 0 a) ↦ (div_pos ha ht.1).ne'
    have hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 a)) :=
      (hf_meas.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).aestronglyMeasurable
    exact ((hf_log_int.add hsqrt_int).const_mul 2).mono'
      (hf_m.mul (hlog_cont.aestronglyMeasurable measurableSet_Ioo))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf_nn t ht.1)
          (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le)]
        have hy := half_mul_log_div_le_mul_posLog_add_sqrt (hf_nn t ht.1) ht.1 ht.2
        change f t * Real.log (a / t) ≤ 2 * (f t * log⁺ (f t) + Real.sqrt (a / t)); linarith)
  obtain ⟨hQ_int, _, hI_eq⟩ := integral_hardyAvgOp_Ioo_eq_log_div ha hf_meas hf_nn hf_int_Ioo
    (Or.inr hlog_div_int)
  refine ⟨hQ_int, ?_⟩; rw [hI_eq]
  have hbound_int : (1 / 2 : ℝ) * ∫ t in Ioo 0 a, f t * Real.log (a / t) ≤
      (∫ t in Ioo 0 a, f t * log⁺ (f t)) + 2 * a := by
    have hmono := setIntegral_mono_on (hlog_div_int.const_mul (1 / 2)) (hf_log_int.add hsqrt_int)
      measurableSet_Ioo fun t ht ↦ by
        have hy := half_mul_log_div_le_mul_posLog_add_sqrt (hf_nn t ht.1) ht.1 ht.2
        change (1 / 2 : ℝ) * (f t * Real.log (a / t)) ≤ f t * log⁺ (f t) + Real.sqrt (a / t)
        linarith
    have hadd : ∫ t in Ioo 0 a, (f t * log⁺ (f t) + Real.sqrt (a / t)) =
        (∫ t in Ioo 0 a, f t * log⁺ (f t)) + ∫ t in Ioo 0 a, Real.sqrt (a / t) :=
      integral_add hf_log_int hsqrt_int
    have hcm : ∫ t in Ioo 0 a, (1 / 2 : ℝ) * (f t * Real.log (a / t)) =
        (1 / 2 : ℝ) * ∫ t in Ioo 0 a, f t * Real.log (a / t) :=
      integral_const_mul (1 / 2 : ℝ) (fun t ↦ f t * Real.log (a / t))
    have hmono' : ∫ t in Ioo 0 a, (1 / 2 : ℝ) * (f t * Real.log (a / t)) ≤
        ∫ t in Ioo 0 a, (f t * log⁺ (f t) + Real.sqrt (a / t)) := hmono
    rw [hcm, hadd, hsqrt_eval] at hmono'; exact hmono'
  change ∫ t in Ioo 0 a, f t * Real.log (a / t) ≤
    (2 * ∫ t in Ioo 0 a, f t * log⁺ (f t)) + 4 * a; linarith

/-- **Repaired Hardy–Littlewood local $L \log^+ L$ theorem, part (i)**:
for every `a > 0`, there exists `C > 0` (depending on `a`) such that for every nonnegative a.e.
measurable function `f` on `(0, ∞)` with `f * log⁺ f ∈ L^1(0, a)`, `hardyAvgOp f` is integrable
on `(0, a)` and `∫ x in (0, a), hardyAvgOp f x ≤ C * (1 + ∫ x in (0, a), f x * log⁺ (f x))`. -/
theorem exists_const_integral_hardyAvgOp_Ioo_le_posLog {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ {f : ℝ → ℝ}, AEMeasurable f (volume.restrict (Ioi 0)) → (∀ x > 0, 0 ≤ f x) →
      IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) →
      IntegrableOn (hardyAvgOp f) (Ioo 0 a) ∧
        ∫ x in Ioo 0 a, hardyAvgOp f x ≤ C * (1 + ∫ x in Ioo 0 a, f x * log⁺ (f x)) := by
  refine ⟨max 2 (4 * a), lt_of_lt_of_le zero_lt_two (le_max_left _ _),
    fun {f} hf_meas hf_nn hf_log_int ↦ ?_⟩
  obtain ⟨hQ_int, hle⟩ := hardyAvgOp_Ioo_le_of_posLog ha hf_meas hf_nn hf_log_int
  have hlog_nonneg : 0 ≤ ∫ x in Ioo 0 a, f x * log⁺ (f x) :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg (hf_nn t ht.1) Real.posLog_nonneg
  refine ⟨hQ_int, hle.trans ?_⟩
  have hmul : 2 * ∫ x in Ioo 0 a, f x * log⁺ (f x) ≤
      max 2 (4 * a) * ∫ x in Ioo 0 a, f x * log⁺ (f x) :=
    mul_le_mul_of_nonneg_right (le_max_left 2 (4 * a)) hlog_nonneg
  have h4a : 4 * a ≤ max 2 (4 * a) := le_max_right 2 (4 * a)
  have h1 : (2 * ∫ x in Ioo 0 a, f x * log⁺ (f x)) + 4 * a ≤
      (max 2 (4 * a) * ∫ x in Ioo 0 a, f x * log⁺ (f x)) + max 2 (4 * a) := by linarith
  have h2 : (max 2 (4 * a) * ∫ x in Ioo 0 a, f x * log⁺ (f x)) + max 2 (4 * a) =
      max 2 (4 * a) * (1 + ∫ x in Ioo 0 a, f x * log⁺ (f x)) := by
    set J := ∫ x in Ioo 0 a, f x * log⁺ (f x); ring
  exact h1.trans_eq h2

/-- Specialization of `exists_const_integral_hardyAvgOp_Ioo_le_posLog` for strictly positive `f`. -/
theorem exists_const_integral_hardyAvgOp_Ioo_le_posLog_of_pos {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ {f : ℝ → ℝ}, Measurable f → (∀ x > 0, 0 < f x) →
      IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) →
      IntegrableOn (hardyAvgOp f) (Ioo 0 a) ∧
        ∫ x in Ioo 0 a, hardyAvgOp f x ≤ C * (1 + ∫ x in Ioo 0 a, f x * log⁺ (f x)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_integral_hardyAvgOp_Ioo_le_posLog ha
  exact ⟨C, hC, fun {f} hf hf_pos hf_int ↦
    hbound hf.aemeasurable (fun x hx ↦ (hf_pos x hx).le) hf_int⟩

/-- Universal-constant local $L \log^+ L$ forward bound on `(0, 1)`. -/
theorem integral_hardyAvgOp_Ioo_unit_le_posLog {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) (hf_nonneg : ∀ x > 0, 0 ≤ f x)
    (hf_int : IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 1)) :
    IntegrableOn (hardyAvgOp f) (Ioo 0 1) ∧
      ∫ x in Ioo 0 1, hardyAvgOp f x ≤ 4 * (1 + ∫ x in Ioo 0 1, f x * log⁺ (f x)) := by
  obtain ⟨hQ_int, hle⟩ := hardyAvgOp_Ioo_le_of_posLog zero_lt_one hf hf_nonneg hf_int
  have hlog_nn : 0 ≤ ∫ x in Ioo 0 1, f x * log⁺ (f x) :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦ mul_nonneg (hf_nonneg x hx.1) Real.posLog_nonneg
  refine ⟨hQ_int, hle.trans ?_⟩
  have h1 : (2 * ∫ x in Ioo 0 1, f x * log⁺ (f x)) + 4 * 1 ≤
      (4 * ∫ x in Ioo 0 1, f x * log⁺ (f x)) + 4 := by linarith
  have h2 : (4 * ∫ x in Ioo 0 1, f x * log⁺ (f x)) + 4 =
      4 * (1 + ∫ x in Ioo 0 1, f x * log⁺ (f x)) := by
    set J := ∫ x in Ioo 0 1, f x * log⁺ (f x); ring
  exact h1.trans_eq h2

/-- Helper: under `AntitoneOn f (Ioi 0)`, finiteness of `∫⁻ x in Ioo 0 a, eHardyAvgOp ... x`
is equivalent to `IntegrableOn f (Ioo 0 a) ∧ IntegrableOn (hardyAvgOp f) (Ioo 0 a)`. -/
theorem lintegral_eHardyAvgOp_Ioo_lt_top_iff_integrableOn_of_antitoneOn {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_anti : AntitoneOn f (Ioi 0)) :
    (∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤) ↔
      IntegrableOn f (Ioo 0 a) ∧ IntegrableOn (hardyAvgOp f) (Ioo 0 a) := by
  have hf_meas : AEMeasurable f (volume.restrict (Ioi 0)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hf_anti
  constructor
  · intro hK
    have hae_lt : ∀ᵐ x ∂volume.restrict (Ioo 0 a),
        eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤ :=
      ae_lt_top' ((measurable_eHardyAvgOp _).aemeasurable.mono_measure
        (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) hK.ne
    have hnot_null : volume (Ioo (a / 2) a ∩
        {x | eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤}) ≠ 0 := by
      have hvol : volume (Ioo (a / 2) a) ≠ 0 := by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hae_diff : volume (Ioo (a / 2) a \
          {x | eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤}) = 0 := by
        have hsub : Ioo (a / 2) a \ {x | eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤} ⊆
            Ioo 0 a ∩ {x | ¬ eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤} :=
          fun x ⟨hx1, hx2⟩ ↦ ⟨⟨by linarith [hx1.1], hx1.2⟩, hx2⟩
        refine measure_mono_null hsub ?_
        rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo, inter_comm] at hae_lt
      intro h0
      exact hvol (measure_mono_null (fun x hx ↦ by
        by_cases hm : x ∈ {x | eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤}
        · exact Or.inl ⟨hx, hm⟩
        · exact Or.inr ⟨hx, hm⟩) (measure_union_null h0 hae_diff))
    obtain ⟨x₀, hx₀_mem, hx₀_lt⟩ := nonempty_of_measure_ne_zero hnot_null
    have hx₀_pos : 0 < x₀ := lt_trans (by linarith) hx₀_mem.1
    have hH_lt : ∫⁻ t in Ioo 0 x₀, ENNReal.ofReal (f t) < ⊤ := by
      have hx₀_lt' : eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x₀ < ⊤ := hx₀_lt
      rw [eHardyAvgOp_def, eHardyOp_def] at hx₀_lt'
      rcases ENNReal.mul_lt_top_iff.mp hx₀_lt' with ⟨_, hlt⟩ | h0 | h0
      · exact hlt
      · exact absurd h0 (ENNReal.ofReal_pos.mpr (inv_pos.mpr hx₀_pos)).ne'
      · exact h0.symm ▸ ENNReal.zero_lt_top
    have hf_int_left : IntegrableOn f (Ioo 0 x₀) := by
      refine ⟨(hf_meas.mono_measure
        (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      rwa [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ Real.eNorm_eq_ofReal (hf_nn t ht.1)]
    have hf_int_right : IntegrableOn f (Ico x₀ a) := by
      refine (integrableOn_const (C := f x₀) (by simp)).mono'
        (hf_meas.mono_measure (Measure.restrict_mono
          (fun (_ : ℝ) (ht : _ ∈ Ico x₀ a) ↦ hx₀_pos.trans_le ht.1) le_rfl)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (hf_nn t (hx₀_pos.trans_le ht.1))]
      exact hf_anti hx₀_pos (hx₀_pos.trans_le ht.1) ht.1
    have hf_int_Ioo : IntegrableOn f (Ioo 0 a) := by
      rw [← Ioo_union_Ico_eq_Ioo hx₀_pos hx₀_mem.2.le]; exact hf_int_left.union hf_int_right
    exact ⟨hf_int_Ioo, (integral_hardyAvgOp_Ioo_eq_log_div ha hf_meas hf_nn hf_int_Ioo
      (Or.inl hK)).1⟩
  · rintro ⟨hf_int_Ioo, hQ_int⟩
    have hf_loc : ∀ x ∈ Ioo (0 : ℝ) a, IntegrableOn f (Ioo 0 x) := fun x hx ↦
      hf_int_Ioo.mono_set (Ioo_subset_Ioo_right hx.2.le)
    have hcongr : ∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x =
        ∫⁻ x in Ioo 0 a, ‖hardyAvgOp f x‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [Real.eNorm_eq_ofReal (hardyAvgOp_nonneg hf_nn x), hardyAvgOp_def, hardyOp_def,
        ENNReal.ofReal_mul (inv_nonneg.mpr hx.1.le),
        ofReal_integral_eq_lintegral_ofReal (hf_loc x hx)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hf_nn t ht.1),
        eHardyAvgOp_def, eHardyOp_def]
    rw [hcongr]; exact hQ_int.hasFiniteIntegral

private lemma integral_mul_posLog_Ioo_le_explicit {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_nn : ∀ x > 0, 0 ≤ f x) (hf_anti : AntitoneOn f (Ioi 0))
    (heQ : ∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤) :
    IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) ∧
      ∫ x in Ioo 0 a, f x * log⁺ (f x) ≤
        (1 + Real.exp 1 * (1 + log⁺ (1 / a))) *
          (1 + (∫ x in Ioo 0 a, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 a, hardyAvgOp f x)) := by
  have hf_meas : AEMeasurable f (volume.restrict (Ioi 0)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hf_anti
  obtain ⟨hf_int, hQ_int⟩ :=
    (lintegral_eHardyAvgOp_Ioo_lt_top_iff_integrableOn_of_antitoneOn ha hf_nn hf_anti).mp heQ
  obtain ⟨_, hlog_div_int, hlog_div_eq⟩ :=
    integral_hardyAvgOp_Ioo_eq_log_div ha hf_meas hf_nn hf_int (Or.inl heQ)
  set K : ℝ := ∫ x in Ioo 0 a, hardyAvgOp f x
  have hK_nn : 0 ≤ K := setIntegral_nonneg measurableSet_Ioo fun x _ ↦ hardyAvgOp_nonneg hf_nn x
  have hlog_div_eq' : ∫ t in Ioo 0 a, f t * Real.log (a / t) = K := hlog_div_eq.symm
  have hf_loc : ∀ x ∈ Ioo (0 : ℝ) a, IntegrableOn f (Ioo 0 x) := fun x hx ↦
    hf_int.mono_set (Ioo_subset_Ioo_right hx.2.le)
  have hf_le_K_div : ∀ t ∈ Ioo (0 : ℝ) a, f t ≤ K / t := fun t ht ↦ by
    have hlog_int_t : IntegrableOn Real.log (Ioo 0 t) :=
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := t)).1.mono_set Ioo_subset_Ioc_self
    have hinner_eval : ∫ s in Ioo 0 t, Real.log (a / s) = t * (1 + Real.log (a / t)) := by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ Real.log_div ha.ne' hs.1.ne'),
        integral_sub (integrableOn_const (by simp)) hlog_int_t, setIntegral_const,
        Real.volume_real_Ioo_of_le ht.1.le, sub_zero, smul_eq_mul,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.1.le,
        _root_.integral_log, zero_mul, sub_zero, add_zero, Real.log_div ha.ne' ht.1.ne']; ring
    have hK_ge : t * f t ≤ K := by
      have hlog_nn : 0 ≤ Real.log (a / t) := (Real.log_pos ((one_lt_div ht.1).mpr ht.2)).le
      have h1 : t * f t ≤ f t * (t * (1 + Real.log (a / t))) := by
        have hmul : f t * t ≤ f t * (t * (1 + Real.log (a / t))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.1.le (by linarith)) (hf_nn t ht.1)
        linarith
      have h2 : f t * (t * (1 + Real.log (a / t))) = ∫ s in Ioo 0 t, f t * Real.log (a / s) := by
        rw [← hinner_eval, ← integral_const_mul]
      have hint_ft : IntegrableOn (fun s ↦ f t * Real.log (a / s)) (Ioo 0 t) :=
        (((integrableOn_const (by simp)).sub hlog_int_t).congr_fun
          (fun s hs ↦ (Real.log_div ha.ne' hs.1.ne').symm) measurableSet_Ioo).const_mul (f t)
      have h3 : ∫ s in Ioo 0 t, f t * Real.log (a / s) ≤ ∫ s in Ioo 0 t, f s * Real.log (a / s) :=
        setIntegral_mono_on hint_ft (hlog_div_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
          measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonneg_right (hf_anti hs.1 ht.1 hs.2.le)
            (Real.log_pos ((one_lt_div hs.1).mpr (hs.2.trans ht.2))).le
      have h4 : ∫ s in Ioo 0 t, f s * Real.log (a / s) ≤ K := by
        rw [← hlog_div_eq']
        exact setIntegral_mono_set hlog_div_int (ae_restrict_of_forall_mem measurableSet_Ioo
          fun s hs ↦ mul_nonneg (hf_nn s hs.1) (Real.log_pos ((one_lt_div hs.1).mpr hs.2)).le)
          (Ioo_subset_Ioo_right ht.2.le).eventuallySubset
      exact h1.trans (h2 ▸ h3.trans h4)
    exact (le_div_iff₀' ht.1).mpr hK_ge
  have hposLog_bnd : ∀ t ∈ Ioo (0 : ℝ) a,
      log⁺ (f t) ≤ log⁺ K + log⁺ (1 / a) + Real.log (a / t) := fun t ht ↦ by
    have hf_le_prod : f t ≤ (K / a) * (a / t) :=
      (hf_le_K_div t ht).trans_eq (by field_simp [ha.ne', ht.1.ne'])
    have hlog_at_eq : log⁺ (a / t) = Real.log (a / t) :=
      Real.posLog_eq_log (by
        rw [abs_of_pos (div_pos ha ht.1)]; exact ((one_lt_div ht.1).mpr ht.2).le)
    calc log⁺ (f t)
        ≤ log⁺ ((K / a) * (a / t)) :=
          Real.posLog_le_posLog (neg_one_lt_zero.le.trans (hf_nn t ht.1)) hf_le_prod
      _ ≤ log⁺ (K / a) + log⁺ (a / t) := Real.posLog_mul
      _ = log⁺ (K * (1 / a)) + Real.log (a / t) := by rw [div_eq_mul_one_div, hlog_at_eq]
      _ ≤ (log⁺ K + log⁺ (1 / a)) + Real.log (a / t) := by gcongr; exact Real.posLog_mul
  have hf_int_le_K : ∫ t in Ioo 0 a, f t ≤ K := by
    have hpt : ∀ t ∈ Ioo (0 : ℝ) a, f t ≤ hardyAvgOp f t := fun t ht ↦ by
      have h1 : t * f t ≤ ∫ s in Ioo 0 t, f s := by
        simpa [Real.volume_Ioo, ht.1.le] using setIntegral_mono_on (integrableOn_const (by simp))
          (hf_loc t ht) measurableSet_Ioo fun s hs ↦ hf_anti hs.1 ht.1 hs.2.le
      rw [hardyAvgOp_def, hardyOp_def]
      calc f t = t⁻¹ * (t * f t) := by rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
        _ ≤ t⁻¹ * ∫ s in Ioo 0 t, f s := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.1.le)
    exact setIntegral_mono_on hf_int hQ_int measurableSet_Ioo hpt
  have hf_log_int : IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) := by
    have hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 a)) :=
      (hf_meas.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).aestronglyMeasurable
    have hdom : IntegrableOn (fun t ↦ f t * (log⁺ K + log⁺ (1 / a)) + f t * Real.log (a / t))
        (Ioo 0 a) := (hf_int.mul_const (log⁺ K + log⁺ (1 / a))).add hlog_div_int
    refine hdom.mono' (hf_m.mul (Real.continuous_posLog.comp_aestronglyMeasurable hf_m))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    have h1 := mul_le_mul_of_nonneg_left (hposLog_bnd t ht) (hf_nn t ht.1)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn t ht.1) Real.posLog_nonneg)]
    have h2 : f t * (log⁺ K + log⁺ (1 / a) + Real.log (a / t)) =
        f t * (log⁺ K + log⁺ (1 / a)) + f t * Real.log (a / t) := by ring
    exact h1.trans_eq h2
  refine ⟨hf_log_int, ?_⟩
  have hmain_le : ∫ t in Ioo 0 a, f t * log⁺ (f t) ≤ (log⁺ K + log⁺ (1 / a) + 1) * K := by
    have h1 : ∫ t in Ioo 0 a, f t * log⁺ (f t) ≤
        ∫ t in Ioo 0 a, (f t * (log⁺ K + log⁺ (1 / a)) + f t * Real.log (a / t)) :=
      setIntegral_mono_on hf_log_int ((hf_int.mul_const _).add hlog_div_int) measurableSet_Ioo
        fun t ht ↦ by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hposLog_bnd t ht) (hf_nn t ht.1)
    rw [integral_add (hf_int.mul_const _) hlog_div_int, integral_mul_const, hlog_div_eq'] at h1
    have h2 : (∫ t in Ioo 0 a, f t) * (log⁺ K + log⁺ (1 / a)) ≤ K * (log⁺ K + log⁺ (1 / a)) :=
      mul_le_mul_of_nonneg_right hf_int_le_K (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)
    linarith
  have hK_bnd := self_le_exp_one_mul_one_add_mul_posLog hK_nn
  calc ∫ t in Ioo 0 a, f t * log⁺ (f t)
      ≤ K * log⁺ K + (1 + log⁺ (1 / a)) * K := by linarith
    _ ≤ (1 + K * log⁺ K) + (1 + log⁺ (1 / a)) * (Real.exp 1 * (1 + K * log⁺ K)) :=
        add_le_add (le_add_of_nonneg_left zero_le_one)
          (mul_le_mul_of_nonneg_left hK_bnd (add_nonneg zero_le_one Real.posLog_nonneg))
    _ = (1 + Real.exp 1 * (1 + log⁺ (1 / a))) * (1 + K * log⁺ K) := by ring

/-- **Repaired Hardy–Littlewood local $L \log^+ L$ theorem, part (ii)**:
for every `a > 0`, there exists `C > 0` (depending on `a`) such that for every nonnegative
antitone function `f` on `(0, ∞)` satisfying `∫⁻ x in Ioo 0 a, eHardyAvgOp ... x < ⊤`, we have
`f * log⁺ f ∈ L^1(0, a)` and `∫ x in (0, a), f x * log⁺ (f x) ≤ C * (1 + K * log⁺ K)`
where `K = ∫ x in (0, a), hardyAvgOp f x`. -/
theorem exists_const_integral_mul_posLog_Ioo_le {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ {f : ℝ → ℝ}, (∀ x > 0, 0 ≤ f x) → AntitoneOn f (Ioi 0) →
      (∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤) →
      IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) ∧
        ∫ x in Ioo 0 a, f x * log⁺ (f x) ≤
          C * (1 + (∫ x in Ioo 0 a, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 a, hardyAvgOp f x)) :=
  ⟨1 + Real.exp 1 * (1 + log⁺ (1 / a)),
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (Real.exp_pos 1).le (add_nonneg zero_le_one Real.posLog_nonneg)),
    fun hf_nn hf_anti heQ ↦ integral_mul_posLog_Ioo_le_explicit ha hf_nn hf_anti heQ⟩

/-- Specialization of `exists_const_integral_mul_posLog_Ioo_le` for strictly positive `f`. -/
theorem exists_const_integral_mul_posLog_Ioo_le_of_pos {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ {f : ℝ → ℝ}, (∀ x > 0, 0 < f x) → AntitoneOn f (Ioi 0) →
      (∫⁻ x in Ioo 0 a, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤) →
      IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) ∧
        ∫ x in Ioo 0 a, f x * log⁺ (f x) ≤
          C * (1 + (∫ x in Ioo 0 a, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 a, hardyAvgOp f x)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_integral_mul_posLog_Ioo_le ha
  exact ⟨C, hC, fun {f} hf_pos hf_anti heQ ↦ hbound (fun x hx ↦ (hf_pos x hx).le) hf_anti heQ⟩

/-- Convenience specialization of `exists_const_integral_mul_posLog_Ioo_le` using Bochner
integrability of `f` and `hardyAvgOp f` on `(0, a)` in place of finiteness of the
extended-nonnegative Hardy average integral. -/
theorem exists_const_integral_mul_posLog_Ioo_le_of_integrableOn {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ {f : ℝ → ℝ}, (∀ x > 0, 0 ≤ f x) → AntitoneOn f (Ioi 0) →
      IntegrableOn f (Ioo 0 a) → IntegrableOn (hardyAvgOp f) (Ioo 0 a) →
      IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 a) ∧
        ∫ x in Ioo 0 a, f x * log⁺ (f x) ≤
          C * (1 + (∫ x in Ioo 0 a, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 a, hardyAvgOp f x)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_integral_mul_posLog_Ioo_le ha
  exact ⟨C, hC, fun {f} hf_nn hf_anti hf_int hQ_int ↦ hbound hf_nn hf_anti
    ((lintegral_eHardyAvgOp_Ioo_lt_top_iff_integrableOn_of_antitoneOn ha hf_nn hf_anti).mpr
      ⟨hf_int, hQ_int⟩)⟩

/-- Universal-constant local $L \log^+ L$ converse bound on `(0, 1)`. -/
theorem integral_mul_posLog_Ioo_unit_le {f : ℝ → ℝ}
    (hf_nonneg : ∀ x > 0, 0 ≤ f x) (hf_anti : AntitoneOn f (Ioi 0))
    (heQ : ∫⁻ x in Ioo 0 1, eHardyAvgOp (fun t ↦ ENNReal.ofReal (f t)) x < ⊤) :
    IntegrableOn (fun x ↦ f x * log⁺ (f x)) (Ioo 0 1) ∧
      ∫ x in Ioo 0 1, f x * log⁺ (f x) ≤
        (1 + Real.exp 1) *
          (1 + (∫ x in Ioo 0 1, hardyAvgOp f x) * log⁺ (∫ x in Ioo 0 1, hardyAvgOp f x)) := by
  simpa using integral_mul_posLog_Ioo_le_explicit zero_lt_one hf_nonneg hf_anti heQ

end Papers.arxiv_2603_21252
