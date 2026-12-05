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

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuous $L^p$ Hardy Inequality, Endpoint Failure, and Mean-Zero Necessity

This module formalizes under standard Lean axioms the classical $L^p(0,\infty)$ ($1 < p$) Hardy
inequality for `hardyAvgOp` with the sharp constant $(p / (p - 1))^p$, the endpoint $L^1(0,\infty)$
counterexample `hardyEndpointCounterexample`, the necessity of mean zero for
`IntegrableOn (hardyAvgOp f) (Ioi 0)` (together with the consequence that no non-null nonnegative
function in $L^1(0,\infty)$ has an integrable Hardy average), and the mean-zero $L^1(0,\infty)$
counterexample `hardyMeanZeroCounterexample`.

## Main declarations

- Classical $L^p(0,\infty)$ Hardy inequality and sharpness (`1 < p`):
  `integral_abs_hardyAvgOp_rpow_le`, `integral_hardyAvgOp_rpow_le`, `memLp_hardyAvgOp_of_memLp`,
  `eLpNorm_hardyAvgOp_le`, `sharp_const_hardyAvgOp_rpow_le`
- Endpoint $L^1(0,\infty)$ counterexample: `hardyEndpointCounterexample`,
  `hardyEndpointCounterexample_def`, `integrableOn_hardyEndpointCounterexample`,
  `hardyAvgOp_hardyEndpointCounterexample_Ioc_zero_one`,
  `hardyAvgOp_hardyEndpointCounterexample_Ioc_one_two`,
  `hardyAvgOp_hardyEndpointCounterexample_Ioc_two_three`,
  `hardyAvgOp_hardyEndpointCounterexample_Ioc_three_four`,
  `hardyAvgOp_hardyEndpointCounterexample_Ioi_four`,
  `not_integrableOn_hardyAvgOp_hardyEndpointCounterexample`
- Mean-zero necessity and counterexample:
  `integral_Ioi_eq_zero_of_integrableOn_hardyAvgOp`,
  `integrableOn_hardyAvgOp_iff_ae_eq_zero_of_nonneg`, `hardyMeanZeroCounterexample`,
  `hardyMeanZeroCounterexample_def`, `integrableOn_hardyMeanZeroCounterexample`,
  `integral_hardyMeanZeroCounterexample_eq_zero`,
  `hardyAvgOp_hardyMeanZeroCounterexample_Ioc_exp_neg_one`,
  `hardyAvgOp_hardyMeanZeroCounterexample_Ioo_exp_neg_one_exp_one`,
  `hardyAvgOp_hardyMeanZeroCounterexample_Ioi_exp_one`,
  `not_integrableOn_hardyAvgOp_hardyMeanZeroCounterexample`
-/

public section

namespace Papers.arxiv_2603_21252

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

/-! ### Classical $L^p(0,\infty)$ Hardy Inequality and Sharpness ($1 < p$) -/

private lemma lintegral_Ioi_ofReal_rpow_neg {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (s ^ (-p)) = ENNReal.ofReal (t ^ (1 - p) / (p - 1)) := by
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-p)) (Ioi t) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ht
  have heval : ∫ s in Ioi t, s ^ (-p) = t ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) ht, show -p + 1 = 1 - p by ring,
      ← neg_div_neg_eq, neg_neg, show -(1 - p) = p - 1 by ring]
  rw [← heval, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ Real.rpow_nonneg (ht.trans hs).le _)]

private lemma hardyBradleyConst_rpow_neg_one_le {p : ℝ} (hp : 1 < p) :
    hardyBradleyConst p p (fun t ↦ ENNReal.ofReal (t ^ (-p))) 1 ≤
      ENNReal.ofReal ((p - 1) ^ (-(1 / p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [hardyBradleyConst_le_iff]
  intro t ht
  rw [lintegral_Ioi_ofReal_rpow_neg hp ht, show ∫⁻ s in Ioo (0 : ℝ) t,
      dualPowerWeightENNReal p (1 : ℝ → ℝ≥0∞) s = ENNReal.ofReal t by
    simp [dualPowerWeightENNReal_def, Real.volume_Ioo]]
  have hp_pos : 0 < t ^ (1 - p) / (p - 1) := div_pos (Real.rpow_pos_of_pos ht _) hp1
  rw [ENNReal.ofReal_rpow_of_pos hp_pos, ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hp_pos.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.div_rpow (Real.rpow_nonneg ht.le _) hp1.le, ← Real.rpow_mul ht.le, div_eq_mul_inv,
    mul_right_comm, ← Real.rpow_add ht,
    show (1 - p) * (1 / p) + (1 - 1 / p) = 0 by field_simp [hp0.ne']; ring,
    Real.rpow_zero, one_mul, Real.rpow_neg hp1.le]

private lemma lintegral_rpow_enorm_eq_ofReal {p : ℝ} (hp0 : 0 ≤ p) {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun x ↦ |g x| ^ p) (Ioi 0)) :
    ∫⁻ x in Ioi (0 : ℝ), ‖g x‖ₑ ^ p = ENNReal.ofReal (∫ x in Ioi (0 : ℝ), |g x| ^ p) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg_int
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]

private lemma integrableOn_abs_rpow_of_memLp {p : ℝ} (hp0 : 0 < p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioi 0))) :
    IntegrableOn (fun x ↦ |f x| ^ p) (Ioi 0) := by
  refine ⟨(hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ x in Ioi (0 : ℝ), ‖|f x| ^ p‖ₑ = ∫⁻ x in Ioi (0 : ℝ), ‖f x‖ₑ ^ p :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _), Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [hcongr]
  have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rwa [ENNReal.toReal_ofReal hp0.le] at hlt

private lemma integrableOn_Ioo_of_integrableOn_rpow {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ p) (Ioi 0)) (x : ℝ) :
    IntegrableOn f (Ioo 0 x) := by
  have hp0 := zero_lt_one.trans hp
  have hmem : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo 0 x)) := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (hf.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)),
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le ?_
    have hlt : ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p < ⊤ := by
      rw [lintegral_rpow_enorm_eq_ofReal hp0.le hf_int]; exact ENNReal.ofReal_lt_top
    exact ((lintegral_mono_set Ioo_subset_Ioi_self).trans_lt hlt).ne
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) x)) := ⟨by simp [Real.volume_Ioo]⟩
  exact hmem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)

/-- **Classical continuous $L^p(0,\infty)$ Hardy inequality** for `1 < p`:
`∫ x in (0, ∞), |hardyAvgOp f x| ^ p ≤ (p / (p - 1)) ^ p * ∫ x in (0, ∞), |f x| ^ p`. -/
theorem integral_abs_hardyAvgOp_rpow_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ p) (Ioi 0)) :
    IntegrableOn (fun x ↦ |hardyAvgOp f x| ^ p) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), |hardyAvgOp f x| ^ p ≤
        (p / (p - 1)) ^ p * ∫ x in Ioi (0 : ℝ), |f x| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hh : AEMeasurable (fun t : ℝ ↦ t ^ (-p)) (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const (-p)).aemeasurable
  have hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), (0 : ℝ) ≤ t ^ (-p) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ Real.rpow_nonneg ht.le _
  have hB_le : hardyBradleyConst p p (fun t ↦ ENNReal.ofReal (t ^ (-p)))
      (fun _ ↦ ENNReal.ofReal (1 : ℝ)) ≤ ENNReal.ofReal ((p - 1) ^ (-(1 / p))) := by
    rw [show (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = (1 : ℝ → ℝ≥0∞) from by ext; simp]
    exact hardyBradleyConst_rpow_neg_one_le hp
  have hmeas_H : AEMeasurable (hardyOp f) (volume.restrict (Ioi 0)) := by
    have hQ := continuousOn_hardyAvgOp_Ioi fun x _ ↦
      integrableOn_Ioo_of_integrableOn_rpow hp hf hf_int x
    exact (((continuousOn_id.mul hQ).congr fun x hx ↦
      (mul_hardyAvgOp_eq_hardyOp f hx).symm).aestronglyMeasurable measurableSet_Ioi).aemeasurable
  have hBr := integral_abs_hardyOp_rpow_mul_le hp le_rfl hh hh0 aemeasurable_const
    (ae_of_all _ fun _ ↦ zero_le_one) hf (by simpa using hf_int)
    (hB_le.trans_lt ENNReal.ofReal_lt_top) hmeas_H
  have hEq : (fun t ↦ |hardyAvgOp f t| ^ p) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ |hardyOp f t| ^ p * t ^ (-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [hardyAvgOp_def, abs_mul, abs_inv, abs_of_pos ht, Real.mul_rpow (inv_nonneg.mpr ht.le)
      (abs_nonneg _), mul_comm, Real.rpow_neg ht.le, Real.inv_rpow ht.le]
  refine ⟨hBr.1.congr_fun_ae hEq.symm, ?_⟩
  rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp hEq)]
  have hI_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), |hardyOp f t| ^ p * t ^ (-p) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg ht.le _)
  have hF_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), |f s| ^ p :=
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hBr2 := hBr.2
  rw [show ∫ s in Ioi (0 : ℝ), |f s| ^ p * (1 : ℝ) = ∫ s in Ioi (0 : ℝ), |f s| ^ p by simp] at hBr2
  have hconst_le : p ^ (1 / p) * (p / (p - 1)) ^ (1 - 1 / p) *
      (hardyBradleyConst p p (fun t ↦ ENNReal.ofReal (t ^ (-p)))
        (fun _ ↦ ENNReal.ofReal (1 : ℝ))).toReal ≤ p / (p - 1) := by
    have hB_toReal : (hardyBradleyConst p p (fun t ↦ ENNReal.ofReal (t ^ (-p)))
        (fun _ ↦ ENNReal.ofReal (1 : ℝ))).toReal ≤ (p - 1) ^ (-(1 / p)) := by
      rw [← ENNReal.toReal_ofReal (Real.rpow_nonneg hp1.le _)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le
    calc p ^ (1 / p) * (p / (p - 1)) ^ (1 - 1 / p) *
          (hardyBradleyConst p p (fun t ↦ ENNReal.ofReal (t ^ (-p)))
            (fun _ ↦ ENNReal.ofReal (1 : ℝ))).toReal
        ≤ p ^ (1 / p) * (p / (p - 1)) ^ (1 - 1 / p) * (p - 1) ^ (-(1 / p)) := by gcongr
      _ = p / (p - 1) := by
          rw [Real.div_rpow hp0.le hp1.le, Real.rpow_neg hp1.le]
          have h1 : p ^ (1 / p) * p ^ (1 - 1 / p) = p := by
            rw [← Real.rpow_add hp0, add_sub_cancel, Real.rpow_one]
          have h2 : (p - 1) ^ (1 - 1 / p) * (p - 1) ^ (1 / p) = p - 1 := by
            rw [← Real.rpow_add hp1, sub_add_cancel, Real.rpow_one]
          calc p ^ (1 / p) * (p ^ (1 - 1 / p) / (p - 1) ^ (1 - 1 / p)) * ((p - 1) ^ (1 / p))⁻¹
              = (p ^ (1 / p) * p ^ (1 - 1 / p)) / ((p - 1) ^ (1 - 1 / p) * (p - 1) ^ (1 / p)) := by
                ring
            _ = p / (p - 1) := by rw [h1, h2]
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _)
    (hBr2.trans (mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hF_nn _))) hp0.le
  rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (div_pos hp0 hp1).le (Real.rpow_nonneg hF_nn _),
    ← Real.rpow_mul hF_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  exact hpow

/-- **Classical continuous $L^p(0,\infty)$ Hardy inequality** for nonnegative `f : ℝ → ℝ`
(`1 < p`). -/
theorem integral_hardyAvgOp_rpow_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hf_nonneg : ∀ x > 0, 0 ≤ f x)
    (hf_int : IntegrableOn (fun x ↦ (f x) ^ p) (Ioi 0)) :
    IntegrableOn (fun x ↦ (hardyAvgOp f x) ^ p) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (hardyAvgOp f x) ^ p ≤
        (p / (p - 1)) ^ p * ∫ x in Ioi (0 : ℝ), (f x) ^ p := by
  have hcongr_f : IntegrableOn (fun x ↦ |f x| ^ p) (Ioi 0) :=
    hf_int.congr_fun (fun x hx ↦ by rw [abs_of_nonneg (hf_nonneg x hx)]) measurableSet_Ioi
  obtain ⟨hQ_int, hle⟩ := integral_abs_hardyAvgOp_rpow_le hp hf hcongr_f
  have hQ_nn : ∀ x ∈ Ioi (0 : ℝ), |hardyAvgOp f x| ^ p = (hardyAvgOp f x) ^ p := fun x _ ↦ by
    rw [abs_of_nonneg (hardyAvgOp_nonneg hf_nonneg x)]
  refine ⟨hQ_int.congr_fun hQ_nn measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hQ_nn,
    ← setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      show |f x| ^ p = (f x) ^ p by rw [abs_of_nonneg (hf_nonneg x hx)]]
  exact hle

/-- `MemLp` version of the classical continuous Hardy inequality on `(0, ∞)` (`1 < p`). -/
theorem memLp_hardyAvgOp_of_memLp {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioi 0))) :
    MemLp (hardyAvgOp f) (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := by
  have hp0 := zero_lt_one.trans hp
  have hf_int := integrableOn_abs_rpow_of_memLp hp0 hf
  have hQ := (integral_abs_hardyAvgOp_rpow_le hp hf.aestronglyMeasurable hf_int).1
  have hQ_meas := aestronglyMeasurable_hardyAvgOp_Ioi fun x _ ↦
    integrableOn_Ioo_of_integrableOn_rpow hp hf.aestronglyMeasurable hf_int x
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hQ_meas, ENNReal.toReal_ofReal hp0.le,
    lintegral_rpow_enorm_eq_ofReal hp0.le hQ]
  exact ENNReal.ofReal_lt_top

/-- `eLpNorm` norm bound for the continuous averaging Hardy operator on `L^p(0, ∞)` (`1 < p`). -/
theorem eLpNorm_hardyAvgOp_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ} :
    eLpNorm (hardyAvgOp f) (ENNReal.ofReal p) (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioi 0))
  · have hQ_mem := memLp_hardyAvgOp_of_memLp hp hf
    have hf_int := integrableOn_abs_rpow_of_memLp hp0 hf
    have ⟨hQ_int, hle⟩ := integral_abs_hardyAvgOp_rpow_le hp hf.aestronglyMeasurable hf_int
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hQ_mem.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, lintegral_rpow_enorm_eq_ofReal hp0.le hQ_int,
      lintegral_rpow_enorm_eq_ofReal hp0.le hf_int]
    have hQ_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), |hardyAvgOp f x| ^ p :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hf_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), |f x| ^ p :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [ENNReal.ofReal_rpow_of_nonneg hQ_nn (one_div_pos.mpr hp0).le,
      ENNReal.ofReal_rpow_of_nonneg hf_nn (one_div_pos.mpr hp0).le,
      ← ENNReal.ofReal_mul (div_pos hp0 hp1).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow := Real.rpow_le_rpow hQ_nn hle (one_div_pos.mpr hp0).le
    rwa [Real.mul_rpow (Real.rpow_nonneg (div_pos hp0 hp1).le _) hf_nn,
      ← Real.rpow_mul (div_pos hp0 hp1).le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  · rw [MemLp, not_lt_top_iff] at hf
    rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos hp0 hp1)).ne']
    exact le_top

/-- **Sharpness of the continuous $L^p(0,\infty)$ Hardy constant `(p / (p - 1)) ^ p`**:
for every `p > 1` and `C < (p / (p - 1)) ^ p`, there exists a measurable nonnegative function `f` on
`(0, ∞)` with `0 < ∫ x in (0, ∞), f x ^ p < ∞` such that
`C * ∫ x in (0, ∞), f x ^ p < ∫ x in (0, ∞), (hardyAvgOp f x) ^ p`. -/
theorem sharp_const_hardyAvgOp_rpow_le {p C : ℝ} (hp : 1 < p) (hC : C < (p / (p - 1)) ^ p) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x > 0, 0 ≤ f x) ∧
      IntegrableOn (fun x ↦ (f x) ^ p) (Ioi 0) ∧
      0 < ∫ x in Ioi (0 : ℝ), (f x) ^ p ∧
      C * ∫ x in Ioi (0 : ℝ), (f x) ^ p < ∫ x in Ioi (0 : ℝ), (hardyAvgOp f x) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have htend :
      Tendsto (fun ε : ℝ ↦ (p / (p - 1 + p * ε)) ^ p) (𝓝[>] 0) (𝓝 ((p / (p - 1)) ^ p)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ p / (p - 1 + p * ε)) (𝓝[>] 0) (𝓝 (p / (p - 1 + p * 0))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id))
          (by linarith)).mono_right le_rfl)
    rw [mul_zero, add_zero] at h1
    exact ((continuousAt_rpow_const _ _ (Or.inl (div_pos hp0 hp1).ne')).tendsto).comp h1
  obtain ⟨ε, hC_lt, hε0⟩ := ((htend.eventually (lt_mem_nhds hC)).and self_mem_nhdsWithin).exists
  have hε_pos : 0 < ε := hε0
  let α : ℝ := -1 / p + ε
  have hα_gt : -1 < α := by
    have hlt : -1 < -1 / p := by rw [neg_div, neg_lt_neg_iff, div_lt_one hp0]; exact hp
    linarith
  have hα1 : 0 < α + 1 := by linarith
  have hα1_eq : α + 1 = (p - 1 + p * ε) / p := by simp only [α]; field_simp [hp0.ne']; ring
  let f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun t ↦ t ^ α)
  have hf_meas : Measurable f := (measurable_id.pow_const α).indicator measurableSet_Ioo
  have hf_nn : ∀ x > 0, 0 ≤ f x := fun x _ ↦ by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp only [f, indicator_of_mem hx]; exact Real.rpow_nonneg hx.1.le _
    · simp [f, indicator_of_notMem hx]
  have hpα_gt : -1 < p * α := by
    have hpα_eq : p * α = -1 + p * ε := by simp only [α]; field_simp [hp0.ne']
    linarith [mul_pos hp0 hε_pos]
  have hf_rpow_eq : ∀ x, (f x) ^ p =
      (Ioo (0 : ℝ) 1).indicator (fun t ↦ t ^ (p * α)) x := fun x ↦ by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp only [f, indicator_of_mem hx]; rw [← Real.rpow_mul hx.1.le, mul_comm α p]
    · simp [f, indicator_of_notMem hx, Real.zero_rpow hp0.ne']
  have hIoo_int : IntegrableOn (fun t : ℝ ↦ t ^ (p * α)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hpα_gt
  have hf_int : IntegrableOn (fun x ↦ (f x) ^ p) (Ioi 0) := by
    rw [funext hf_rpow_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    exact hIoo_int.mono_measure Measure.restrict_le_self
  have hF_eq : ∫ x in Ioi (0 : ℝ), (f x) ^ p = ∫ t in (0 : ℝ)..1, t ^ (p * α) := by
    rw [funext hf_rpow_eq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hF_pos : 0 < ∫ x in Ioi (0 : ℝ), (f x) ^ p := by
    rw [hF_eq, integral_rpow (Or.inl hpα_gt), Real.zero_rpow (by linarith), Real.one_rpow,
      sub_zero, show p * α + 1 = p * ε by simp only [α]; field_simp [hp0.ne']; ring, one_div]
    exact inv_pos.mpr (mul_pos hp0 hε_pos)
  have hQ_on_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, hardyAvgOp f x = (p / (p - 1 + p * ε)) * f x := by
    intro x hx
    have hf_sub : ∀ s ∈ Ioo 0 x, f s = s ^ α := fun s hs ↦
      indicator_of_mem (⟨hs.1, hs.2.trans hx.2⟩ : s ∈ Ioo (0 : ℝ) 1) _
    have hHx : hardyOp f x = x ^ (α + 1) / (α + 1) := by
      rw [hardyOp_def, setIntegral_congr_fun measurableSet_Ioo hf_sub,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.1.le,
        integral_rpow (Or.inl hα_gt), Real.zero_rpow hα1.ne', sub_zero]
    rw [hardyAvgOp_def, hHx, show f x = x ^ α from indicator_of_mem hx _, div_eq_mul_inv,
      mul_left_comm, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hx.1, add_neg_cancel_right,
      hα1_eq, inv_div, div_eq_mul_inv, mul_comm (x ^ α)]
  have hQ_ge : ∫ x in Ioo (0 : ℝ) 1, (hardyAvgOp f x) ^ p =
      (p / (p - 1 + p * ε)) ^ p * ∫ x in Ioi (0 : ℝ), (f x) ^ p := by
    have hcongr : ∀ x ∈ Ioo (0 : ℝ) 1,
        (hardyAvgOp f x) ^ p = (p / (p - 1 + p * ε)) ^ p * (f x) ^ p := fun x hx ↦ by
      rw [hQ_on_Ioo x hx, Real.mul_rpow (div_pos hp0 (by linarith [mul_pos hp0 hε_pos])).le
        (hf_nn x hx.1)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [hf_rpow_eq x, indicator_of_mem hx],
      hF_eq, intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hQ_mono : ∫ x in Ioo (0 : ℝ) 1, (hardyAvgOp f x) ^ p ≤
      ∫ x in Ioi (0 : ℝ), (hardyAvgOp f x) ^ p :=
    setIntegral_mono_set
      (integral_hardyAvgOp_rpow_le hp hf_meas.aestronglyMeasurable hf_nn hf_int).1
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hardyAvgOp_nonneg hf_nn x) _)
      Ioo_subset_Ioi_self.eventuallySubset
  refine ⟨f, hf_meas, hf_nn, hf_int, hF_pos, ?_⟩
  calc C * ∫ x in Ioi (0 : ℝ), (f x) ^ p
      < (p / (p - 1 + p * ε)) ^ p * ∫ x in Ioi (0 : ℝ), (f x) ^ p :=
        mul_lt_mul_of_pos_right hC_lt hF_pos
    _ = ∫ x in Ioo (0 : ℝ) 1, (hardyAvgOp f x) ^ p := hQ_ge.symm
    _ ≤ ∫ x in Ioi (0 : ℝ), (hardyAvgOp f x) ^ p := hQ_mono

/-! ### Endpoint $L^1(0,\infty)$ Counterexample -/

/-- The endpoint `L^1(0, ∞)` counterexample
`f₀(x) = (χ_{[1,2]}(x) - χ_{[3,4]}(x)) / x`. -/
noncomputable def hardyEndpointCounterexample (x : ℝ) : ℝ :=
  ((Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x -
    (Icc (3 : ℝ) 4).indicator (fun _ ↦ (1 : ℝ)) x) / x

theorem hardyEndpointCounterexample_def (x : ℝ) :
    hardyEndpointCounterexample x =
      ((Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x -
        (Icc (3 : ℝ) 4).indicator (fun _ ↦ (1 : ℝ)) x) / x := by rfl

private lemma integrableOn_inv_Icc_indicator {a b : ℝ} (ha : 0 < a) (s : Set ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) x / x) s := by
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Icc a b) :=
    (continuousOn_inv₀.mono fun x (hx : x ∈ Icc a b) ↦
      ne_of_gt (ha.trans_le hx.1)).integrableOn_compact isCompact_Icc
  have heq : (fun x : ℝ ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) x / x) =
      (Icc a b).indicator (fun x ↦ x⁻¹) := by
    ext x; by_cases hx : x ∈ Icc a b <;> simp [hx, div_eq_mul_inv]
  rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Icc]
  exact hinv.mono_measure Measure.restrict_le_self

/-- The endpoint counterexample `f₀` belongs to `L^1(0, ∞)`. -/
theorem integrableOn_hardyEndpointCounterexample :
    IntegrableOn hardyEndpointCounterexample (Ioi 0) := by
  have hsub : hardyEndpointCounterexample = fun x ↦
      (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x / x -
        (Icc (3 : ℝ) 4).indicator (fun _ ↦ (1 : ℝ)) x / x := by
    ext x; rw [hardyEndpointCounterexample_def, sub_div]
  rw [hsub]
  exact (integrableOn_inv_Icc_indicator zero_lt_one (Ioi 0)).sub
    (integrableOn_inv_Icc_indicator (by norm_num) (Ioi 0))

private lemma integral_Ioo_inv_Icc_indicator (a b x : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Ioo 0 x, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t / t =
      if x ≤ a then 0 else if x ≤ b then Real.log x - Real.log a else Real.log b - Real.log a := by
  have heq : (fun t ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t / t) =
      (Icc a b).indicator (fun t ↦ t⁻¹) := by
    ext t; by_cases ht : t ∈ Icc a b <;> simp [ht, div_eq_mul_inv]
  rw [heq, setIntegral_indicator measurableSet_Icc]
  split_ifs with hxa hxb
  · have hemp : Ioo 0 x ∩ Icc a b = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith [h1.2, h2]
    simp [hemp]
  · push Not at hxa
    have hinter : Ioo 0 x ∩ Icc a b = Ico a x := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_Ico]
      exact ⟨fun ⟨⟨_, ht2⟩, ⟨ht3, _⟩⟩ ↦ ⟨ht3, ht2⟩,
        fun ⟨ht1, ht2⟩ ↦ ⟨⟨ha.trans_le ht1, ht2⟩, ⟨ht1, ht2.le.trans hxb⟩⟩⟩
    rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ico.symm, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hxa.le,
      integral_inv_of_pos ha (ha.trans hxa), Real.log_div (ha.trans hxa).ne' ha.ne']
  · push Not at hxb
    have hinter : Ioo 0 x ∩ Icc a b = Icc a b := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Icc, and_iff_right_iff_imp]
      intro ht; exact ⟨ha.trans_le ht.1, ht.2.trans_lt hxb⟩
    rw [hinter, setIntegral_congr_set Ioo_ae_eq_Icc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab),
      Real.log_div (ha.trans_le hab).ne' ha.ne']

private lemma hardyOp_hardyEndpointCounterexample_eq (x : ℝ) :
    hardyOp hardyEndpointCounterexample x =
      (if x ≤ 1 then 0 else if x ≤ 2 then Real.log x else Real.log 2) -
      (if x ≤ 3 then 0 else if x ≤ 4 then Real.log x - Real.log 3
        else Real.log 4 - Real.log 3) := by
  have hf_sub : hardyEndpointCounterexample = fun t ↦
      (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) t / t -
        (Icc (3 : ℝ) 4).indicator (fun _ ↦ (1 : ℝ)) t / t := by
    ext t; rw [hardyEndpointCounterexample_def, sub_div]
  rw [hardyOp_def, hf_sub, integral_sub (integrableOn_inv_Icc_indicator zero_lt_one (Ioo 0 x))
      (integrableOn_inv_Icc_indicator (by norm_num) (Ioo 0 x)),
    integral_Ioo_inv_Icc_indicator 1 2 x zero_lt_one (by norm_num),
    integral_Ioo_inv_Icc_indicator 3 4 x (by norm_num) (by norm_num),
    Real.log_one, sub_zero, sub_zero]

/-- On `(0, 1]`, `hardyAvgOp hardyEndpointCounterexample x = 0`. -/
theorem hardyAvgOp_hardyEndpointCounterexample_Ioc_zero_one {x : ℝ} (hx : x ∈ Ioc 0 1) :
    hardyAvgOp hardyEndpointCounterexample x = 0 := by
  rw [hardyAvgOp_def, hardyOp_hardyEndpointCounterexample_eq x,
    ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h,
    ite_eq_left_iff.mpr fun h ↦ absurd (hx.2.trans (by norm_num)) h, sub_self, mul_zero]

/-- On `(1, 2]`, `hardyAvgOp hardyEndpointCounterexample x = Real.log x / x`. -/
theorem hardyAvgOp_hardyEndpointCounterexample_Ioc_one_two {x : ℝ} (hx : x ∈ Ioc 1 2) :
    hardyAvgOp hardyEndpointCounterexample x = Real.log x / x := by
  rw [hardyAvgOp_def, hardyOp_hardyEndpointCounterexample_eq x,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx.1.not_ge, ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h,
    ite_eq_left_iff.mpr fun h ↦ absurd (hx.2.trans (by norm_num)) h, sub_zero, mul_comm,
    div_eq_mul_inv]

/-- On `(2, 3]`, `hardyAvgOp hardyEndpointCounterexample x = Real.log 2 / x`. -/
theorem hardyAvgOp_hardyEndpointCounterexample_Ioc_two_three {x : ℝ} (hx : x ∈ Ioc 2 3) :
    hardyAvgOp hardyEndpointCounterexample x = Real.log 2 / x := by
  rw [hardyAvgOp_def, hardyOp_hardyEndpointCounterexample_eq x,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hx.1]),
    ite_eq_right_iff.mpr fun h ↦ absurd h hx.1.not_ge,
    ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h, sub_zero, mul_comm, div_eq_mul_inv]

/-- On `(3, 4]`, `hardyAvgOp hardyEndpointCounterexample x = (Real.log 6 - Real.log x) / x`. -/
theorem hardyAvgOp_hardyEndpointCounterexample_Ioc_three_four {x : ℝ} (hx : x ∈ Ioc 3 4) :
    hardyAvgOp hardyEndpointCounterexample x = (Real.log 6 - Real.log x) / x := by
  rw [hardyAvgOp_def, hardyOp_hardyEndpointCounterexample_eq x,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hx.1]),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hx.1]),
    ite_eq_right_iff.mpr fun h ↦ absurd h hx.1.not_ge, ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h,
    show Real.log 2 - (Real.log x - Real.log 3) = Real.log 6 - Real.log x by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]; linarith,
    mul_comm, div_eq_mul_inv]

/-- On `(4, ∞)`, `hardyAvgOp hardyEndpointCounterexample x = Real.log (3 / 2) / x`. -/
theorem hardyAvgOp_hardyEndpointCounterexample_Ioi_four {x : ℝ} (hx : 4 < x) :
    hardyAvgOp hardyEndpointCounterexample x = Real.log (3 / 2) / x := by
  rw [hardyAvgOp_def, hardyOp_hardyEndpointCounterexample_eq x,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]
  have hlog : Real.log (3 / 2) = Real.log 2 - (Real.log 4 - Real.log 3) := by
    rw [Real.log_div (by norm_num) two_ne_zero, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul two_ne_zero two_ne_zero]; ring
  rw [← hlog, mul_comm, ← div_eq_mul_inv]

/-- The image of `hardyEndpointCounterexample` under `hardyAvgOp` does not lie in `L^1(0, ∞)`. -/
theorem not_integrableOn_hardyAvgOp_hardyEndpointCounterexample :
    ¬ IntegrableOn (hardyAvgOp hardyEndpointCounterexample) (Ioi 0) := by
  intro hint
  have heq : IntegrableOn (fun x : ℝ ↦ Real.log (3 / 2) * x⁻¹) (Ioi 4) :=
    (hint.mono (Ioi_subset_Ioi (by norm_num)) le_rfl).congr_fun
      (fun x hx ↦ by rw [hardyAvgOp_hardyEndpointCounterexample_Ioi_four hx, div_eq_mul_inv])
      measurableSet_Ioi
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi 4) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ (Real.log (3 / 2))⁻¹ * (Real.log (3 / 2) * x⁻¹))
        (Ioi 4) := heq.const_mul (Real.log (3 / 2))⁻¹
    exact h1.congr_fun (fun x _ ↦ by
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (Real.log_pos (by norm_num)).ne', one_mul]) measurableSet_Ioi
  exact not_integrableOn_Ioi_inv hinv

/-! ### Necessity of Mean Zero for $L^1(0,\infty)$ Integrability of $\mathcal{Q} f$ -/

/-- If `f ∈ L^1(0, ∞)` and `hardyAvgOp f ∈ L^1(0, ∞)`, then `∫ t in Ioi (0 : ℝ), f t = 0`. -/
theorem integral_Ioi_eq_zero_of_integrableOn_hardyAvgOp {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hQf : IntegrableOn (hardyAvgOp f) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), f t = 0 := by
  by_contra hne
  set L : ℝ := |∫ t in Ioi (0 : ℝ), f t|
  have hL : 0 < L := abs_pos.mpr hne
  have htend : Tendsto (fun x : ℝ ↦ hardyOp f x) atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
    refine (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hf tendsto_id).congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    rw [show (∫ t in (0 : ℝ)..id x, f t) = ∫ t in (0 : ℝ)..x, f t from rfl,
      intervalIntegral.integral_of_le hx, hardyOp_def, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (((continuous_abs.tendsto _).comp htend).eventually (Ioi_mem_nhds (by linarith : L / 2 < L)))
  let M' : ℝ := max 1 M
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQ_lb : ∀ x ∈ Ioi M', (L / 2) * x⁻¹ ≤ ‖hardyAvgOp f x‖ := fun x hx ↦ by
    have hx_pos : 0 < x := hM'_pos.trans hx
    have hMx : L / 2 < |hardyOp f x| := hM x ((le_max_right 1 M).trans hx.le)
    rw [← mul_hardyAvgOp_eq_hardyOp f hx_pos, abs_mul, abs_of_pos hx_pos] at hMx
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, div_le_iff₀' hx_pos]; exact hMx.le
  have hinv_tail : IntegrableOn (fun x : ℝ ↦ (L / 2) * x⁻¹) (Ioi M') :=
    (hQf.mono_set (Ioi_subset_Ioi hM'_pos.le)).norm.mono'
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun x (hx : x ∈ Ioi M') ↦
        (hM'_pos.trans hx).ne')).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (hM'_pos.trans hx).le)),
          Real.norm_eq_abs]
        exact hQ_lb x hx)
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi M') := by
    have h1 : IntegrableOn (fun x : ℝ ↦ (L / 2)⁻¹ * ((L / 2) * x⁻¹)) (Ioi M') :=
      hinv_tail.const_mul (L / 2)⁻¹
    exact h1.congr_fun (fun x _ ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (by linarith : 0 < L / 2).ne', one_mul])
      measurableSet_Ioi
  exact not_integrableOn_Ioi_inv hinv

/-- For a nonnegative integrable function `f` on `(0, ∞)`, `hardyAvgOp f` is integrable on
`(0, ∞)` if and only if `f` vanishes almost everywhere on `(0, ∞)`. -/
theorem integrableOn_hardyAvgOp_iff_ae_eq_zero_of_nonneg {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hf_nn : ∀ t > 0, 0 ≤ f t) :
    IntegrableOn (hardyAvgOp f) (Ioi 0) ↔ f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  refine ⟨fun hQf ↦ ?_, fun hf0 ↦ ?_⟩
  · have hf_nn_ae : 0 ≤ᵐ[volume.restrict (Ioi 0)] f :=
      ae_restrict_of_forall_mem measurableSet_Ioi hf_nn
    exact (integral_eq_zero_iff_of_nonneg_ae hf_nn_ae hf).mp
      (integral_Ioi_eq_zero_of_integrableOn_hardyAvgOp hf hQf)
  · have hzero : hardyAvgOp f = 0 := by
      ext x
      have hIoo : f =ᵐ[volume.restrict (Ioo 0 x)] 0 :=
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf0
      rw [Pi.zero_apply, hardyAvgOp_def, hardyOp_def, integral_congr_ae hIoo]
      simp only [Pi.zero_apply, integral_zero, mul_zero]
    rw [hzero]
    exact integrableOn_zero

/-! ### Mean-Zero $L^1(0,\infty)$ Counterexample -/

/-- The mean-zero `L^1(0, ∞)` counterexample
`f_e(t) = (χ_{(0, e⁻¹)}(t) - χ_{(e, ∞)}(t)) / (t (ln t)^2)`. -/
noncomputable def hardyMeanZeroCounterexample (t : ℝ) : ℝ :=
  ((Ioo (0 : ℝ) (Real.exp (-1))).indicator (fun _ ↦ (1 : ℝ)) t -
    (Ioi (Real.exp 1)).indicator (fun _ ↦ (1 : ℝ)) t) / (t * (Real.log t) ^ 2)

theorem hardyMeanZeroCounterexample_def (t : ℝ) :
    hardyMeanZeroCounterexample t =
      ((Ioo (0 : ℝ) (Real.exp (-1))).indicator (fun _ ↦ (1 : ℝ)) t -
        (Ioi (Real.exp 1)).indicator (fun _ ↦ (1 : ℝ)) t) / (t * (Real.log t) ^ 2) := by rfl

private lemma integrableOn_inv_mul_log_sq_Ioi_gt_one {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Ioi c) ∧
      ∫ t in Ioi c, (t * (Real.log t) ^ 2)⁻¹ = (Real.log c)⁻¹ := by
  have heq : (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) = (fun t : ℝ ↦ t⁻¹ / (Real.log t) ^ 2) := by
    ext t; rw [mul_inv, div_eq_mul_inv]
  rw [heq]; exact ⟨integrableOn_inv_div_log_sq_Ioi hc, integral_inv_div_log_sq_Ioi hc⟩

private lemma inv_mul_log_sq_eq_Ioi_exp_one :
    IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Ioi (Real.exp 1)) ∧
      ∫ t in Ioi (Real.exp 1), (t * (Real.log t) ^ 2)⁻¹ = 1 := by
  obtain ⟨h1, h2⟩ := integrableOn_inv_mul_log_sq_Ioi_gt_one (one_lt_exp_iff.mpr zero_lt_one)
  exact ⟨h1, by rw [h2, Real.log_exp, inv_one]⟩

private lemma inv_mul_log_sq_Ioo_zero_eq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Ioo 0 b) ∧
      ∫ t in Ioo 0 b, (t * (Real.log t) ^ 2)⁻¹ = -(Real.log b)⁻¹ := by
  have hb_inv_gt : 1 < b⁻¹ := (one_lt_inv₀ hb0).mpr hb1
  obtain ⟨hint_tail, heval_tail⟩ := integrableOn_inv_mul_log_sq_Ioi_gt_one hb_inv_gt
  have hcomp_eq : ∀ t ∈ Ioi b⁻¹,
      (t ^ 2)⁻¹ * ((t⁻¹ * (Real.log t⁻¹) ^ 2)⁻¹) = (t * (Real.log t) ^ 2)⁻¹ := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans (hb_inv_gt.trans ht)
    rw [Real.log_inv, neg_sq]; field_simp [ht_pos.ne']
  have himg : (fun t : ℝ ↦ t⁻¹) '' Ioi b⁻¹ = Ioo (0 : ℝ) b := by
    ext u; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨inv_pos.mpr (zero_lt_one.trans (hb_inv_gt.trans ht)),
      inv_lt_of_inv_lt₀ hb0 ht⟩,
      fun ⟨hu0, hub⟩ ↦ ⟨u⁻¹, lt_inv_of_lt_inv₀ hu0 (by simpa using hub), inv_inv u⟩⟩
  have hderiv : ∀ t ∈ Ioi b⁻¹, HasDerivWithinAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) (Ioi b⁻¹) t :=
    fun t ht ↦ (hasDerivAt_inv (zero_lt_one.trans (hb_inv_gt.trans ht)).ne').hasDerivWithinAt
  have heq_int : ∫ t in Ioo 0 b, (t * (Real.log t) ^ 2)⁻¹ =
      ∫ t in Ioi b⁻¹, (t * (Real.log t) ^ 2)⁻¹ := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
      inv_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos
      (zero_lt_one.trans (hb_inv_gt.trans ht))))]; exact hcomp_eq t ht
  have hint_Ioo : IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Ioo 0 b) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
      inv_injective.injOn]
    refine hint_tail.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos
      (zero_lt_one.trans (hb_inv_gt.trans ht))))]; exact (hcomp_eq t ht).symm
  exact ⟨hint_Ioo, by rw [heq_int, heval_tail, Real.log_inv, inv_neg]⟩

private lemma integrableOn_inv_mul_log_sq_Ioo_exp_neg_one :
    IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Ioo 0 (Real.exp (-1))) ∧
      ∫ t in Ioo 0 (Real.exp (-1)), (t * (Real.log t) ^ 2)⁻¹ = 1 := by
  obtain ⟨hint, heval⟩ := inv_mul_log_sq_Ioo_zero_eq (Real.exp_pos (-1))
    (Real.exp_lt_one_iff.mpr (by norm_num))
  exact ⟨hint, by rw [heval, Real.log_exp]; norm_num⟩

private lemma meanZero_left_eq :
    (fun t ↦ (Ioo (0 : ℝ) (Real.exp (-1))).indicator (fun _ ↦ (1 : ℝ)) t /
      (t * (Real.log t) ^ 2)) =
    (Ioo (0 : ℝ) (Real.exp (-1))).indicator (fun t ↦ (t * (Real.log t) ^ 2)⁻¹) := by
  ext t; by_cases ht : t ∈ Ioo (0 : ℝ) (Real.exp (-1)) <;> simp [ht, div_eq_mul_inv]

private lemma meanZero_right_eq :
    (fun t ↦ (Ioi (Real.exp 1)).indicator (fun _ ↦ (1 : ℝ)) t / (t * (Real.log t) ^ 2)) =
    (Ioi (Real.exp 1)).indicator (fun t ↦ (t * (Real.log t) ^ 2)⁻¹) := by
  ext t; by_cases ht : t ∈ Ioi (Real.exp 1) <;> simp [ht, div_eq_mul_inv]

private lemma integrableOn_meanZero_left (s : Set ℝ) :
    IntegrableOn (fun t ↦ (Ioo (0 : ℝ) (Real.exp (-1))).indicator (fun _ ↦ (1 : ℝ)) t /
      (t * (Real.log t) ^ 2)) s := by
  rw [meanZero_left_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_inv_mul_log_sq_Ioo_exp_neg_one.1.mono_measure Measure.restrict_le_self

private lemma integrableOn_meanZero_right (s : Set ℝ) :
    IntegrableOn (fun t ↦ (Ioi (Real.exp 1)).indicator (fun _ ↦ (1 : ℝ)) t /
      (t * (Real.log t) ^ 2)) s := by
  rw [meanZero_right_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ioi]
  exact inv_mul_log_sq_eq_Ioi_exp_one.1.mono_measure Measure.restrict_le_self

private lemma hardyMeanZeroCounterexample_eq_sub :
    hardyMeanZeroCounterexample = fun t ↦
      (Ioo (0 : ℝ) (Real.exp (-1))).indicator (fun _ ↦ (1 : ℝ)) t / (t * (Real.log t) ^ 2) -
        (Ioi (Real.exp 1)).indicator (fun _ ↦ (1 : ℝ)) t / (t * (Real.log t) ^ 2) := by
  ext t; rw [hardyMeanZeroCounterexample_def, sub_div]

/-- The mean-zero counterexample `f_e` belongs to `L^1(0, ∞)`. -/
theorem integrableOn_hardyMeanZeroCounterexample :
    IntegrableOn hardyMeanZeroCounterexample (Ioi 0) := by
  rw [hardyMeanZeroCounterexample_eq_sub]
  exact (integrableOn_meanZero_left (Ioi 0)).sub (integrableOn_meanZero_right (Ioi 0))

/-- The mean-zero counterexample `f_e` has total integral `0` on `(0, ∞)`. -/
theorem integral_hardyMeanZeroCounterexample_eq_zero :
    ∫ t in Ioi (0 : ℝ), hardyMeanZeroCounterexample t = 0 := by
  rw [hardyMeanZeroCounterexample_eq_sub,
    integral_sub (integrableOn_meanZero_left (Ioi 0)) (integrableOn_meanZero_right (Ioi 0)),
    meanZero_left_eq, meanZero_right_eq, setIntegral_indicator measurableSet_Ioo,
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr Ioo_subset_Ioi_self,
    inter_eq_right.mpr (Ioi_subset_Ioi (Real.exp_pos 1).le),
    integrableOn_inv_mul_log_sq_Ioo_exp_neg_one.2, inv_mul_log_sq_eq_Ioi_exp_one.2, sub_self]

/-- On `(0, exp(-1)]`, `hardyAvgOp hardyMeanZeroCounterexample x = -(1 / (x * Real.log x))`. -/
theorem hardyAvgOp_hardyMeanZeroCounterexample_Ioc_exp_neg_one {x : ℝ}
    (hx : x ∈ Ioc 0 (Real.exp (-1))) :
    hardyAvgOp hardyMeanZeroCounterexample x = -(1 / (x * Real.log x)) := by
  have hx1 : x < 1 := hx.2.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsub : ∀ t ∈ Ioo (0 : ℝ) x,
      hardyMeanZeroCounterexample t = (t * (Real.log t) ^ 2)⁻¹ := fun t ht ↦ by
    have ht1 : t ∈ Ioo (0 : ℝ) (Real.exp (-1)) := ⟨ht.1, ht.2.trans_le hx.2⟩
    have ht2 : t ∉ Ioi (Real.exp 1) := by
      simp only [mem_Ioi, not_lt]
      exact (ht.2.trans_le hx.2).le.trans
        ((Real.exp_lt_one_iff.mpr (by norm_num)).le.trans (one_le_exp zero_le_one))
    rw [hardyMeanZeroCounterexample_def, indicator_of_mem ht1, indicator_of_notMem ht2,
      sub_zero, one_div]
  rw [hardyAvgOp_def, hardyOp_def, setIntegral_congr_fun measurableSet_Ioo hsub,
    (inv_mul_log_sq_Ioo_zero_eq hx.1 hx1).2]; ring

/-- On `(exp(-1), exp 1)`, `hardyAvgOp hardyMeanZeroCounterexample x = 1 / x`. -/
theorem hardyAvgOp_hardyMeanZeroCounterexample_Ioo_exp_neg_one_exp_one {x : ℝ}
    (hx : x ∈ Ioo (Real.exp (-1)) (Real.exp 1)) :
    hardyAvgOp hardyMeanZeroCounterexample x = 1 / x := by
  have hsub : ∀ t ∈ Ioo (0 : ℝ) x,
      hardyMeanZeroCounterexample t =
        (Ioo (0 : ℝ) (Real.exp (-1))).indicator (fun t ↦ (t * (Real.log t) ^ 2)⁻¹) t :=
    fun t ht ↦ by
      have ht2 : t ∉ Ioi (Real.exp 1) := by
        simp only [mem_Ioi, not_lt]; exact (ht.2.trans hx.2).le
      rw [hardyMeanZeroCounterexample_def, indicator_of_notMem ht2, sub_zero]
      by_cases ht1 : t ∈ Ioo (0 : ℝ) (Real.exp (-1))
      · simp [ht1, div_eq_mul_inv]
      · simp [ht1]
  rw [hardyAvgOp_def, hardyOp_def, setIntegral_congr_fun measurableSet_Ioo hsub,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right hx.1.le),
    integrableOn_inv_mul_log_sq_Ioo_exp_neg_one.2, mul_one, one_div]

/-- On `(exp 1, ∞)`, `hardyAvgOp hardyMeanZeroCounterexample x = 1 / (x * Real.log x)`. -/
theorem hardyAvgOp_hardyMeanZeroCounterexample_Ioi_exp_one {x : ℝ} (hx : Real.exp 1 < x) :
    hardyAvgOp hardyMeanZeroCounterexample x = 1 / (x * Real.log x) := by
  have he1 : 1 < Real.exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hx1 : 1 < x := he1.trans hx
  have hsub_e : Real.exp (-1) ≤ x :=
    ((Real.exp_lt_one_iff.mpr (by norm_num)).le.trans (one_le_exp zero_le_one)).trans hx.le
  have hI1 : ∫ t in Ioo 0 x, (Ioo (0 : ℝ) (Real.exp (-1))).indicator (fun _ ↦ (1 : ℝ)) t /
      (t * (Real.log t) ^ 2) = 1 := by
    rw [meanZero_left_eq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_right hsub_e)]
    exact integrableOn_inv_mul_log_sq_Ioo_exp_neg_one.2
  have hI2 : ∫ t in Ioo 0 x, (Ioi (Real.exp 1)).indicator (fun _ ↦ (1 : ℝ)) t /
      (t * (Real.log t) ^ 2) = 1 - (Real.log x)⁻¹ := by
    have hinter : Ioo 0 x ∩ Ioi (Real.exp 1) = Ioo (Real.exp 1) x := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨(Real.exp_pos 1).trans h1, h2⟩, h1⟩⟩
    rw [meanZero_right_eq, setIntegral_indicator measurableSet_Ioi, hinter,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
      show (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) = (fun t : ℝ ↦ t⁻¹ / (Real.log t) ^ 2) by
        ext t; rw [mul_inv, div_eq_mul_inv],
      integral_inv_div_log_sq he1 hx1, Real.log_exp, inv_one]
  rw [hardyAvgOp_def, hardyOp_def, hardyMeanZeroCounterexample_eq_sub,
    integral_sub (integrableOn_meanZero_left (Ioo 0 x)) (integrableOn_meanZero_right (Ioo 0 x)),
    hI1, hI2]
  field_simp [(zero_lt_one.trans hx1).ne', (Real.log_pos hx1).ne']; ring

/-- The image of `hardyMeanZeroCounterexample` under `hardyAvgOp` does not lie in `L^1(0, ∞)`. -/
theorem not_integrableOn_hardyAvgOp_hardyMeanZeroCounterexample :
    ¬ IntegrableOn (hardyAvgOp hardyMeanZeroCounterexample) (Ioi 0) := by
  intro hint
  have heq : IntegrableOn (fun x : ℝ ↦ (x * Real.log x)⁻¹) (Ioi (Real.exp 1)) :=
    (hint.mono_set (Ioi_subset_Ioi (Real.exp_pos 1).le)).congr_fun
      (fun x hx ↦ by rw [hardyAvgOp_hardyMeanZeroCounterexample_Ioi_exp_one hx, one_div])
      measurableSet_Ioi
  have hexp_ge : 1 < Real.exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hderiv : ∀ᶠ x in atTop, DifferentiableAt ℝ (fun t ↦ Real.log (Real.log t)) x := by
    filter_upwards [Ioi_mem_atTop (Real.exp 1)] with x hx
    exact (Real.differentiableAt_log (Real.log_pos (hexp_ge.trans hx)).ne').comp x
      (Real.differentiableAt_log ((Real.exp_pos 1).trans hx).ne')
  have hbigO : deriv (fun t ↦ Real.log (Real.log t)) =O[atTop]
      (fun x : ℝ ↦ (x * Real.log x)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioi_mem_atTop (Real.exp 1)] with x hx
    have h1 : HasDerivAt (Real.log ∘ Real.log) ((Real.log x)⁻¹ * x⁻¹) x :=
      (Real.hasDerivAt_log (Real.log_pos (hexp_ge.trans hx)).ne').comp x
        (Real.hasDerivAt_log ((Real.exp_pos 1).trans hx).ne')
    have hda : HasDerivAt (fun t ↦ Real.log (Real.log t)) (x * Real.log x)⁻¹ x := by
      simpa only [Function.comp_def, mul_inv_rev] using h1
    rw [hda.deriv, one_mul]
  exact not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter atTop
    (Ioi_mem_atTop (Real.exp 1)) hderiv
    (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
    hbigO heq

end Papers.arxiv_2603_21252
