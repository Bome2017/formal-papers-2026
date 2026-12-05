module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "A Critical-Scale
   Extension of Zhizhiashvili's Theorem for Rectangular Fourier Series", arXiv:2606.21637,
   https://arxiv.org/abs/2606.21637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Oscillation Estimate for Trigonometric Multipliers

This module formalizes Lemma `\label{lem:oscillation}` of Ushangi Goginava,
*A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular Fourier Series*
(`arXiv:2606.21637`, lines 166–189 of `MRL_Zhizhiashvili_endpoint.tex`), together with the
`AddCircle (2 * Real.pi)` rewrite identity connecting `fourier` to complex exponentials.

All proofs rest on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2606_21637.norm_fourier_sub_one_eq`: identifies
  `‖fourier m (t : AddCircle (2 * Real.pi)) - 1‖` with
  `‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖`.
* `Papers.arxiv_2606_21637.integrableOn_oscillation_weight`: proves integrability on `(0, η)` of
  `‖Complex.exp (Complex.I * m * t) - 1‖ ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t`.
* `Papers.arxiv_2606_21637.integral_oscillation_weight_ge`: proves the lower bound
  `c * (Real.log (|m| + 2)) ^ d ≤ ∫ t in Ioo 0 η, ...` uniformly for `1 ≤ |m|`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21637

open Function MeasureTheory Set

/-! ### 1. Fourier multiplier identities and trigonometric bounds -/

/-- On `AddCircle (2 * Real.pi)`, `fourier m (t : AddCircle (2 * Real.pi))` evaluates to
`Complex.exp (Complex.I * m * t)`. -/
theorem fourier_coe_two_pi (m : ℤ) (t : ℝ) :
    _root_.fourier m (t : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- The norm of `fourier m t - 1` on `AddCircle (2 * Real.pi)` equals
`‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖`. -/
theorem norm_fourier_sub_one_eq (m : ℤ) (t : ℝ) :
    ‖_root_.fourier m (t : AddCircle (2 * Real.pi)) - 1‖ =
      ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ := by
  rw [fourier_coe_two_pi]

private lemma norm_exp_I_mul_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hz : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcs := Real.cos_sq_add_sin_sq θ
  linarith [sq (Real.cos θ - 1)]

private lemma norm_exp_I_mul_sub_one_sq_eq_four_sin_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [norm_exp_I_mul_sub_one_sq, Real.sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring]
  ring

private lemma norm_exp_I_mul_sub_one_sq_le_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
  rw [norm_exp_I_mul_sub_one_sq_eq_four_sin_sq]
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
    sq_le_sq.mpr (Real.abs_sin_le_abs (x := θ / 2))
  linarith

private lemma norm_exp_I_mul_neg_int_sub_one_sq (m : ℤ) (t : ℝ) :
    ‖Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 =
      ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ ^ 2 := by
  have h1 : Complex.I * ((-m : ℤ) : ℂ) * (t : ℂ) =
      Complex.I * (((-(m : ℝ) * t : ℝ) : ℂ)) := by
    push_cast; ring
  have h2 : Complex.I * (m : ℂ) * (t : ℂ) = Complex.I * (((m : ℝ) * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, norm_exp_I_mul_sub_one_sq, norm_exp_I_mul_sub_one_sq, neg_mul, Real.cos_neg]

private lemma two_le_norm_exp_I_mul_sub_one_sq {N q : ℕ} {t : ℝ} (hN : 0 < N)
    (ht1 : ((2 * (q : ℝ) + 1) * Real.pi - Real.pi / 4) / (N : ℝ) < t)
    (ht2 : t < ((2 * (q : ℝ) + 1) * Real.pi + Real.pi / 4) / (N : ℝ)) :
    (2 : ℝ) ≤ ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNt1 : (2 * (q : ℝ) + 1) * Real.pi - Real.pi / 4 < (N : ℝ) * t :=
    (div_lt_iff₀ hNr).mp ht1 |>.trans_eq (by ring)
  have hNt2 : (N : ℝ) * t < (2 * (q : ℝ) + 1) * Real.pi + Real.pi / 4 :=
    (lt_div_iff₀ hNr).mp ht2 |>.trans_eq' (by ring)
  set δ : ℝ := (N : ℝ) * t - (2 * (q : ℝ) + 1) * Real.pi
  have hδ : δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_nonneg : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc hδ
  have hNt_eq : (N : ℝ) * t = (δ + Real.pi) + (q : ℕ) * (2 * Real.pi) := by
    simp only [δ]; ring
  have hcos_le : Real.cos ((N : ℝ) * t) ≤ 0 := by
    rw [hNt_eq, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    linarith
  have hC : Complex.I * ((N : ℤ) : ℂ) * (t : ℂ) = Complex.I * (((N : ℝ) * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [hC, norm_exp_I_mul_sub_one_sq]
  linarith

/-! ### 2. Integrability of the weighted oscillation kernel -/

private lemma exp_one_gt_one : (1 : ℝ) < Real.exp 1 := by
  simp

private lemma oscillation_weight_nonneg {d : ℕ} {η t : ℝ} (hη1 : η < 1)
    (ht : t ∈ Set.Ioo 0 η) (m : ℤ) :
    0 ≤ ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
      (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
  have ht0 : 0 < t := ht.1
  have h1t : 1 < Real.exp 1 / t :=
    (one_lt_div ht0).mpr (lt_trans ht.2 (lt_trans hη1 exp_one_gt_one))
  have hlog : 0 ≤ Real.log (Real.exp 1 / t) := (Real.log_pos h1t).le
  positivity

/-- For `d : ℕ`, `η < 1`, and `m : ℤ`, the logarithmic oscillation integrand is integrable
on `(0, η)`. -/
theorem integrableOn_oscillation_weight {d : ℕ} {η : ℝ} (hη1 : η < 1) (m : ℤ) :
    IntegrableOn
      (fun t : ℝ ↦ ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
        (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (Set.Ioo 0 η) volume := by
  let f : ℝ → ℝ := fun t ↦
    ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
      (Real.log (Real.exp 1 / t)) ^ (d - 1) / t
  have hmble : Measurable f := by
    refine Measurable.div ?_ measurable_id
    refine Measurable.mul ?_ ((Measurable.log (measurable_const.div measurable_id)).pow_const _)
    refine (continuous_norm.measurable.comp ?_).pow_const 2
    refine Measurable.sub ?_ measurable_const
    exact Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.continuous_ofReal.measurable))
  refine Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne hmble.aestronglyMeasurable
    (M := (m : ℝ) ^ 2 * Real.exp 1 * ((d - 1).factorial : ℝ)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht ↦ ?_)
  have ht0 : 0 < t := ht.1
  have hnn : 0 ≤ f t := oscillation_weight_nonneg hη1 ht m
  rw [Real.norm_of_nonneg hnn]
  have hC : Complex.I * (m : ℂ) * (t : ℂ) = Complex.I * (((m : ℝ) * t : ℝ) : ℂ) := by
    push_cast; ring
  have htrig : ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ ^ 2 ≤ ((m : ℝ) * t) ^ 2 := by
    rw [hC]; exact norm_exp_I_mul_sub_one_sq_le_sq ((m : ℝ) * t)
  set u : ℝ := Real.log (Real.exp 1 / t)
  have h1t : 1 < Real.exp 1 / t :=
    (one_lt_div ht0).mpr (lt_trans ht.2 (lt_trans hη1 exp_one_gt_one))
  have hu0 : 0 < u := Real.log_pos h1t
  have hexp_u : Real.exp u = Real.exp 1 / t := Real.exp_log (zero_lt_one.trans h1t)
  have ht_eq : t = Real.exp 1 / Real.exp u := by
    rw [hexp_u, div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']
  have hfact_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (d - 1))
  have hpow_le : u ^ (d - 1) / Real.exp u ≤ ((d - 1).factorial : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (x := u) hu0.le (d - 1)
    rw [div_le_iff₀ (Real.exp_pos u)]
    have := (div_le_iff₀ hfact_pos).mp hpow
    linarith
  have htu : t * u ^ (d - 1) ≤ Real.exp 1 * ((d - 1).factorial : ℝ) := by
    calc
      t * u ^ (d - 1) = Real.exp 1 * (u ^ (d - 1) / Real.exp u) := by rw [ht_eq]; ring
      _ ≤ Real.exp 1 * ((d - 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos 1).le
  calc
    f t ≤ ((m : ℝ) * t) ^ 2 * u ^ (d - 1) / t := by
      dsimp only [f]; gcongr
    _ = (m : ℝ) ^ 2 * (t * u ^ (d - 1)) := by field_simp [ht0.ne']
    _ ≤ (m : ℝ) ^ 2 * (Real.exp 1 * ((d - 1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left htu (sq_nonneg _)
    _ = (m : ℝ) ^ 2 * Real.exp 1 * ((d - 1).factorial : ℝ) := by ring

/-! ### 3. Strict positivity for each fixed `N ≥ 1` -/

private lemma integral_oscillation_weight_pos {d N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    0 < ∫ t in Set.Ioo 0 η,
      ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
        (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
  let f : ℝ → ℝ := fun t ↦
    ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
      (Real.log (Real.exp 1 / t)) ^ (d - 1) / t
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let a : ℝ := min (η / 2) (Real.pi / (2 * (N : ℝ)))
  let b : ℝ := min η (Real.pi / (N : ℝ))
  have ha0 : 0 < a := lt_min (by linarith) (div_pos Real.pi_pos (by positivity))
  have hab : a < b := lt_min
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) (by
      rw [div_lt_div_iff₀ (by positivity) hNr]; nlinarith [Real.pi_pos]))
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 η := fun t ht ↦
    ⟨lt_trans ha0 ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  let cN : ℝ := 4 * ((N : ℝ) * a / Real.pi) ^ 2 / η
  have hcN : 0 < cN := by positivity
  have hf_int : IntegrableOn f (Set.Ioo 0 η) volume :=
    integrableOn_oscillation_weight hη1 N
  have hbound : ∀ t ∈ Set.Ioo a b, cN ≤ f t := fun t ht ↦ by
    have ht0 : 0 < t := lt_trans ha0 ht.1
    have htη : t < η := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have htpi : t < Real.pi / (N : ℝ) := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hx0 : 0 ≤ (N : ℝ) * t / 2 := by positivity
    have hxpi : (N : ℝ) * t / 2 ≤ Real.pi / 2 := by
      have hNt : (N : ℝ) * t < Real.pi := (lt_div_iff₀ hNr).mp htpi |>.trans_eq' (by ring)
      linarith
    have hsin : (N : ℝ) * a / Real.pi ≤ Real.sin ((N : ℝ) * t / 2) := by
      calc
        (N : ℝ) * a / Real.pi = (2 / Real.pi) * ((N : ℝ) * a / 2) := by ring
        _ ≤ (2 / Real.pi) * ((N : ℝ) * t / 2) := by
          gcongr; exact ht.1.le
        _ ≤ Real.sin ((N : ℝ) * t / 2) := Real.mul_le_sin hx0 hxpi
    have htrig : 4 * ((N : ℝ) * a / Real.pi) ^ 2 ≤
        ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 := by
      have hC : Complex.I * ((N : ℤ) : ℂ) * (t : ℂ) = Complex.I * (((N : ℝ) * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [hC, norm_exp_I_mul_sub_one_sq_eq_four_sin_sq]
      gcongr
    have hlog1 : 1 ≤ Real.log (Real.exp 1 / t) := by
      have hle : Real.exp 1 ≤ Real.exp 1 / t :=
        le_div_iff₀ ht0 |>.mpr (mul_le_of_le_one_right (Real.exp_pos 1).le (htη.le.trans hη1.le))
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 / t) := Real.log_le_log (Real.exp_pos 1) hle
    have hpow1 : (1 : ℝ) ≤ (Real.log (Real.exp 1 / t)) ^ (d - 1) := one_le_pow₀ hlog1
    have hinv : 1 / η ≤ 1 / t := one_div_le_one_div_of_le ht0 htη.le
    calc
      cN = 4 * ((N : ℝ) * a / Real.pi) ^ 2 * 1 * (1 / η) := by ring
      _ ≤ ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) * (1 / t) := by
        gcongr
      _ = f t := by simp only [f]; ring
  have hpos_const : 0 < ∫ _ in Set.Ioo a b, cN := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
    exact mul_pos (sub_pos.mpr hab) hcN
  have h1 : (∫ _ in Set.Ioo a b, cN) ≤ ∫ t in Set.Ioo a b, f t := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hf_int.mono_set hsub) measurableSet_Ioo hbound
  have h2 : (∫ t in Set.Ioo a b, f t) ≤ ∫ t in Set.Ioo 0 η, f t := by
    refine setIntegral_mono_set hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht ↦ oscillation_weight_nonneg hη1 ht N))
      (Filter.Eventually.of_forall hsub)
  exact hpos_const.trans_le (h1.trans h2)

/-! ### 4. Large-`N` lower bound via disjoint intervals and comparison with an integral -/

private def oscThreshold (η : ℝ) : ℕ :=
  Nat.ceil (max (max (2 * Real.pi / (1 - η)) (2 * Real.pi / η))
    (max (max 2 (2 * (2 * Real.pi / Real.exp 1) ^ 2)) ((Real.exp 1 / η) ^ 4)))

private def oscInterval (N q : ℕ) : Set ℝ :=
  Set.Ioo (((2 * (q : ℝ) + 1) * Real.pi - Real.pi / 4) / (N : ℝ))
    (((2 * (q : ℝ) + 1) * Real.pi + Real.pi / 4) / (N : ℝ))

private lemma oscInterval_endpoints_lt {N q : ℕ} (hN : 0 < N) :
    ((2 * (q : ℝ) + 1) * Real.pi - Real.pi / 4) / (N : ℝ) <
      ((2 * (q : ℝ) + 1) * Real.pi + Real.pi / 4) / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_lt_div_iff_of_pos_right hNr]
  linarith [Real.pi_pos]

private lemma oscInterval_volume_real {N q : ℕ} (hN : 0 < N) :
    volume.real (oscInterval N q) = Real.pi / (2 * (N : ℝ)) := by
  rw [oscInterval, Real.volume_real_Ioo_of_le (oscInterval_endpoints_lt hN).le]
  have hNr : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp [hNr]
  ring

private lemma oscInterval_subset_Ioo {N q Q : ℕ} (hN : 0 < N) {η : ℝ}
    (hQ : (Q : ℝ) ≤ (N : ℝ) * η / (2 * Real.pi)) (hq : q < Q) :
    oscInterval N q ⊆ Set.Ioo 0 η := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq1 : (q : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hq
  intro t ht
  refine ⟨lt_trans ?_ ht.1, lt_of_lt_of_le ht.2 ?_⟩
  · refine div_pos ?_ hNr
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith [Real.pi_pos]
  · calc
      ((2 * (q : ℝ) + 1) * Real.pi + Real.pi / 4) / (N : ℝ)
          ≤ (2 * Real.pi * ((q : ℝ) + 1)) / (N : ℝ) := by
        gcongr; linarith [Real.pi_pos]
      _ ≤ (2 * Real.pi * ((N : ℝ) * η / (2 * Real.pi))) / (N : ℝ) := by
        gcongr; exact hq1.trans hQ
      _ = η := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hNr.ne', hpi]

private lemma oscInterval_pairwise_disjoint (N : ℕ) (hN : 0 < N) :
    Pairwise (Disjoint on oscInterval N) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmono : ∀ {q₁ q₂ : ℕ}, q₁ < q₂ → Disjoint (oscInterval N q₁) (oscInterval N q₂) := by
    intro q₁ q₂ hlt
    rw [oscInterval, oscInterval, Set.disjoint_left]
    intro t ht1 ht2
    have h12 : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast hlt
    have hb : ((2 * (q₁ : ℝ) + 1) * Real.pi + Real.pi / 4) / (N : ℝ) ≤
        ((2 * (q₂ : ℝ) + 1) * Real.pi - Real.pi / 4) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hNr.le
    linarith [ht1.2, ht2.1]
  intro q₁ q₂ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hmono h
  · exact (hmono h).symm

private lemma oscInterval_integral_ge {d N q : ℕ} (hN : 0 < N) {η : ℝ}
    (hη1 : η < 1) (hQ : (q : ℝ) + 1 ≤ (N : ℝ) * η / (2 * Real.pi)) :
    (1 / 2 : ℝ) *
        ((Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1)))) ^ (d - 1) /
          ((q : ℝ) + 1)) ≤
      ∫ t in oscInterval N q,
        ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  let Lq : ℝ := Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1)))
  have harg_ge : Real.exp 1 ≤ Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1)) := by
    have h2piq : 2 * Real.pi * ((q : ℝ) + 1) ≤ (N : ℝ) * η := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hQ
      linarith
    have hN1 : 2 * Real.pi * ((q : ℝ) + 1) ≤ (N : ℝ) := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hN1 (Real.exp_pos 1).le
  have hLq1 : 1 ≤ Lq := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Lq := Real.log_le_log (Real.exp_pos 1) harg_ge
  let c_q : ℝ := 2 * Lq ^ (d - 1) * ((N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1)))
  have hsub : oscInterval N q ⊆ Set.Ioo 0 η := by
    intro t ht
    refine ⟨lt_trans ?_ ht.1, lt_of_lt_of_le ht.2 ?_⟩
    · refine div_pos ?_ hNr
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith [Real.pi_pos]
    · calc
        ((2 * (q : ℝ) + 1) * Real.pi + Real.pi / 4) / (N : ℝ)
            ≤ (2 * Real.pi * ((q : ℝ) + 1)) / (N : ℝ) := by
          gcongr; linarith [Real.pi_pos]
        _ ≤ ((N : ℝ) * η) / (N : ℝ) := by
          have h2piq : 2 * Real.pi * ((q : ℝ) + 1) ≤ (N : ℝ) * η := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hQ
            linarith
          gcongr
        _ = η := mul_div_cancel_left₀ η hNr.ne'
  have hint_f : IntegrableOn
      (fun t : ℝ ↦ ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
        (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (oscInterval N q) volume :=
    (integrableOn_oscillation_weight hη1 N).mono_set hsub
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c_q) (oscInterval N q) volume := by
    refine integrableOn_const (hs := ?_)
    rw [oscInterval]; exact measure_Ioo_lt_top.ne
  have hmono : (∫ _ in oscInterval N q, c_q) ≤
      ∫ t in oscInterval N q,
        ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
    refine setIntegral_mono_on hint_c hint_f measurableSet_Ioo (fun t ht ↦ ?_)
    have ht0 : 0 < t := (hsub ht).1
    have htrig : 2 ≤ ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 :=
      two_le_norm_exp_I_mul_sub_one_sq hN ht.1 ht.2
    have ht_ub : t ≤ 2 * Real.pi * ((q : ℝ) + 1) / (N : ℝ) := by
      calc
        t ≤ ((2 * (q : ℝ) + 1) * Real.pi + Real.pi / 4) / (N : ℝ) := ht.2.le
        _ ≤ 2 * Real.pi * ((q : ℝ) + 1) / (N : ℝ) := by gcongr; linarith [Real.pi_pos]
    have hinv : (N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1)) ≤ 1 / t := by
      rw [div_le_div_iff₀ (by positivity) ht0, one_mul]
      linarith [(le_div_iff₀ hNr).mp ht_ub]
    have hlog_le : Lq ≤ Real.log (Real.exp 1 / t) := by
      refine Real.log_le_log (by positivity) ?_
      calc
        Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1))
            = Real.exp 1 * ((N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1))) := by ring
        _ ≤ Real.exp 1 * (1 / t) := mul_le_mul_of_nonneg_left hinv (Real.exp_pos 1).le
        _ = Real.exp 1 / t := by ring
    have hpow_le : Lq ^ (d - 1) ≤ (Real.log (Real.exp 1 / t)) ^ (d - 1) :=
      pow_le_pow_left₀ (by linarith) hlog_le (d - 1)
    have hLq_pow_nn : 0 ≤ Lq ^ (d - 1) := pow_nonneg (by linarith) (d - 1)
    have hprod1 : 2 * Lq ^ (d - 1) ≤
        ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) := by
      gcongr
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / t) :=
      le_trans (by norm_num) (hLq1.trans hlog_le)
    calc
      c_q = 2 * Lq ^ (d - 1) * ((N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1))) := rfl
      _ ≤ ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) * (1 / t) :=
        mul_le_mul hprod1 hinv (by positivity)
          (mul_nonneg (sq_nonneg _) (pow_nonneg hlog_nn _))
      _ = ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by ring
  have hconst_eq : (∫ _ in oscInterval N q, c_q) =
      (1 / 2 : ℝ) * (Lq ^ (d - 1) / ((q : ℝ) + 1)) := by
    rw [setIntegral_const, smul_eq_mul, oscInterval_volume_real hN]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [c_q]
    field_simp [hNr.ne', hpi, hq1_pos.ne']
  exact hconst_eq ▸ hmono

private lemma sum_log_inv_ge_integral {d N Q : ℕ} (hN : 0 < N)
    (hQN : (Q : ℝ) + 1 ≤ (N : ℝ) / (2 * Real.pi)) :
    (∫ u in (1 : ℝ)..((Q : ℝ) + 1),
        (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u))) ^ (d - 1) / u) ≤
      ∑ q ∈ Finset.range Q,
        (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1)))) ^ (d - 1) /
          ((q : ℝ) + 1) := by
  let g : ℝ → ℝ := fun u ↦
    (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u))) ^ (d - 1) / u
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hg_cont : ContinuousOn g (Set.Icc 1 ((Q : ℝ) + 1)) := by
    intro u hu
    have hu0_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hu0 : u ≠ 0 := hu0_pos.ne'
    have harg0 : Real.exp 1 * (N : ℝ) / (2 * Real.pi * u) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div ?_ continuousAt_id hu0
    exact (ContinuousAt.log (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu0)) harg0).pow (d - 1)
  have hg_anti : ∀ ⦃u₁ u₂ : ℝ⦄, 1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ (Q : ℝ) + 1 → g u₂ ≤ g u₁ := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le zero_lt_one hu₁
    have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hu₁₂
    have harg₂_ge : Real.exp 1 ≤ Real.exp 1 * (N : ℝ) / (2 * Real.pi * u₂) := by
      have h2piu : 2 * Real.pi * u₂ ≤ (N : ℝ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp (hu₂.trans hQN)
        linarith
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h2piu (Real.exp_pos 1).le
    have hlog₂_nn : 0 ≤ Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u₂)) := by
      have := Real.log_le_log (Real.exp_pos 1) harg₂_ge
      rw [Real.log_exp] at this
      linarith
    have hlog_le : Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u₂)) ≤
        Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u₁)) := by
      refine Real.log_le_log (by positivity) ?_
      gcongr
    have hpow_le : (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u₂))) ^ (d - 1) ≤
        (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u₁))) ^ (d - 1) :=
      pow_le_pow_left₀ hlog₂_nn hlog_le (d - 1)
    exact div_le_div₀ (pow_nonneg (hlog₂_nn.trans hlog_le) _) hpow_le hu₁_pos hu₁₂
  have hstep : ∀ q ∈ Finset.range Q,
      (∫ u in ((q : ℝ) + 1)..((q : ℝ) + 2), g u) ≤ g ((q : ℝ) + 1) := by
    intro q hq
    have hq_lt : q < Q := Finset.mem_range.mp hq
    have hq2_le : (q : ℝ) + 2 ≤ (Q : ℝ) + 1 := by
      have : (q : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hq_lt
      linarith
    have hsub : Set.Icc ((q : ℝ) + 1) ((q : ℝ) + 2) ⊆ Set.Icc 1 ((Q : ℝ) + 1) := fun u hu ↦
      ⟨by linarith [hu.1, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)], hu.2.trans hq2_le⟩
    have hint_g : IntervalIntegrable g volume ((q : ℝ) + 1) ((q : ℝ) + 2) :=
      (hg_cont.mono hsub).intervalIntegrable_of_Icc (by linarith)
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_g
      intervalIntegrable_const (fun u hu ↦ hg_anti
        (by linarith [hu.1, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]) hu.1 (hu.2.trans hq2_le))
    rwa [intervalIntegral.integral_const, smul_eq_mul,
      show ((q : ℝ) + 2 - ((q : ℝ) + 1)) = 1 by ring, one_mul] at hmono
  have hint_adj : ∀ k < Q, IntervalIntegrable g volume ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1) := by
    intro k hk
    have hk2 : ((k + 1 : ℕ) : ℝ) + 1 ≤ (Q : ℝ) + 1 := by
      have : k + 1 ≤ Q := hk
      have : ((k + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast this
      linarith
    have hsub : Set.Icc ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1) ⊆ Set.Icc 1 ((Q : ℝ) + 1) :=
      fun u hu ↦ ⟨by linarith [hu.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hu.2.trans hk2⟩
    refine (hg_cont.mono hsub).intervalIntegrable_of_Icc ?_
    push_cast; linarith
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ) + 1) (n := Q) hint_adj
  simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at hsum_adj
  calc
    (∫ u in (1 : ℝ)..((Q : ℝ) + 1), g u)
        = ∑ q ∈ Finset.range Q, ∫ u in ((q : ℝ) + 1)..((q : ℝ) + 2), g u := by
      rw [← hsum_adj]
      refine Finset.sum_congr rfl (fun q _ ↦ ?_)
      rw [show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring]
    _ ≤ ∑ q ∈ Finset.range Q, g ((q : ℝ) + 1) := Finset.sum_le_sum hstep

private lemma integral_log_pow_div_eq {d N Q : ℕ} (hd : 1 ≤ d) (hN : 0 < N) :
    (∫ u in (1 : ℝ)..((Q : ℝ) + 1),
        (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u))) ^ (d - 1) / u) =
      ((Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi))) ^ d -
        (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((Q : ℝ) + 1)))) ^ d) / (d : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let c : ℝ := Real.exp 1 * (N : ℝ) / (2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  let L : ℝ → ℝ := fun u ↦ Real.log (c / u)
  let F : ℝ → ℝ := fun u ↦ -(L u ^ d / (d : ℝ))
  let g : ℝ → ℝ := fun u ↦
    (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u))) ^ (d - 1) / u
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) ((Q : ℝ) + 1), HasDerivAt F (g u) u := by
    intro u hu
    have hu1 : 1 ≤ u := by
      rw [Set.uIcc_of_le (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])] at hu
      exact hu.1
    have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu1).ne'
    have hcu : HasDerivAt (fun x : ℝ ↦ c / x) (c * (-(u ^ 2)⁻¹)) u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hu0).const_mul c
    have hL : HasDerivAt L (-u⁻¹) u := by
      have h1 := hcu.log (div_ne_zero hc_pos.ne' hu0)
      have hslope : c * (-(u ^ 2)⁻¹) / (c / u) = -u⁻¹ := by
        field_simp [hc_pos.ne', hu0]
      rwa [hslope] at h1
    have hF := ((hL.pow d).div_const (d : ℝ)).neg
    have hg_eq : -(↑d * L u ^ (d - 1) * -u⁻¹ / ↑d) = g u := by
      have harg : c / u = Real.exp 1 * (N : ℝ) / (2 * Real.pi * u) := by
        simp only [c]; ring
      simp only [g, L, harg]
      field_simp [hd_pos.ne', hu0]
    rwa [hg_eq] at hF
  have hint : IntervalIntegrable g volume 1 ((Q : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])
      (fun u hu ↦ ?_)
    have hu0_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hu0 : u ≠ 0 := hu0_pos.ne'
    have harg0 : Real.exp 1 * (N : ℝ) / (2 * Real.pi * u) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div ?_ continuousAt_id hu0
    exact (ContinuousAt.log (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu0)) harg0).pow (d - 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, L, c]
  have h1 : Real.exp 1 * (N : ℝ) / (2 * Real.pi) / 1 = Real.exp 1 * (N : ℝ) / (2 * Real.pi) :=
    div_one _
  have h2 : Real.exp 1 * (N : ℝ) / (2 * Real.pi) / ((Q : ℝ) + 1) =
      Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((Q : ℝ) + 1)) := by
    field_simp
  rw [h1, h2]
  ring

private lemma integral_oscillation_weight_large_ge {d N : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hN : oscThreshold η ≤ N) :
    (1 / ((d : ℝ) * 2 ^ (d + 2))) * (Real.log ((N : ℝ) + 2)) ^ d ≤
      ∫ t in Set.Ioo 0 η,
        ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
  have hN_ge : max (max (2 * Real.pi / (1 - η)) (2 * Real.pi / η))
      (max (max 2 (2 * (2 * Real.pi / Real.exp 1) ^ 2)) ((Real.exp 1 / η) ^ 4)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
  have hN1_η : 2 * Real.pi / (1 - η) ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN_η : 2 * Real.pi / η ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN_2 : (2 : ℝ) ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN_ge
  have hN_sq : 2 * (2 * Real.pi / Real.exp 1) ^ 2 ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN_ge
  have hN_pow4 : (Real.exp 1 / η) ^ 4 ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_two hN_2
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set Q : ℕ := Nat.floor ((N : ℝ) * η / (2 * Real.pi))
  have hQ_le : (Q : ℝ) ≤ (N : ℝ) * η / (2 * Real.pi) := Nat.floor_le (by positivity)
  have hQN : (Q : ℝ) + 1 ≤ (N : ℝ) / (2 * Real.pi) := by
    have h1 : 2 * Real.pi ≤ (N : ℝ) * (1 - η) := (div_le_iff₀ (sub_pos.mpr hη1)).mp hN1_η
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2 : (N : ℝ) * η / (2 * Real.pi) + 1 ≤ (N : ℝ) / (2 * Real.pi) := by
      rw [← sub_nonneg]
      have heq : (N : ℝ) / (2 * Real.pi) - ((N : ℝ) * η / (2 * Real.pi) + 1) =
          ((N : ℝ) * (1 - η) - 2 * Real.pi) / (2 * Real.pi) := by
        field_simp [h2pi.ne']; ring
      rw [heq]
      exact div_nonneg (sub_nonneg.mpr h1) h2pi.le
    linarith [hQ_le]
  let f : ℝ → ℝ := fun t ↦
    ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
      (Real.log (Real.exp 1 / t)) ^ (d - 1) / t
  have hf_int : IntegrableOn f (Set.Ioo 0 η) volume :=
    integrableOn_oscillation_weight hη1 N
  have hsub_union : (⋃ q ∈ Finset.range Q, oscInterval N q) ⊆ Set.Ioo 0 η := by
    simp only [Set.iUnion_subset_iff, Finset.mem_range]
    intro q hq
    exact oscInterval_subset_Ioo hN_pos hQ_le hq
  have hbiUnion : (∑ q ∈ Finset.range Q, ∫ t in oscInterval N q, f t) =
      ∫ t in ⋃ q ∈ Finset.range Q, oscInterval N q, f t := by
    refine (integral_biUnion_finset (Finset.range Q) (fun _ _ ↦ measurableSet_Ioo)
      ((oscInterval_pairwise_disjoint N hN_pos).set_pairwise _)
      (fun q hq ↦ hf_int.mono_set (oscInterval_subset_Ioo hN_pos hQ_le
        (Finset.mem_range.mp hq)))).symm
  have hint_le : (∫ t in ⋃ q ∈ Finset.range Q, oscInterval N q, f t) ≤ ∫ t in Set.Ioo 0 η, f t :=
    setIntegral_mono_set hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht ↦ oscillation_weight_nonneg hη1 ht N))
      (Filter.Eventually.of_forall hsub_union)
  have hsum_term : (1 / 2 : ℝ) *
      ∑ q ∈ Finset.range Q,
        (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1)))) ^ (d - 1) /
          ((q : ℝ) + 1) ≤
      ∑ q ∈ Finset.range Q, ∫ t in oscInterval N q, f t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun q hq ↦ ?_)
    have hq_le : (q : ℝ) + 1 ≤ (N : ℝ) * η / (2 * Real.pi) := by
      have : (q : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast Finset.mem_range.mp hq
      exact this.trans hQ_le
    exact oscInterval_integral_ge hN_pos hη1 hq_le
  have hL1_ge : (1 / 2 : ℝ) * Real.log ((N : ℝ) + 2) ≤
      Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi)) := by
    have hN2_le : (N : ℝ) + 2 ≤ (Real.exp 1 * (N : ℝ) / (2 * Real.pi)) ^ 2 := by
      have h1 : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
      have h2 : 2 ≤ (N : ℝ) * (Real.exp 1 / (2 * Real.pi)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hN_sq
          (by positivity : 0 ≤ (Real.exp 1 / (2 * Real.pi)) ^ 2)
        have heq : 2 * (2 * Real.pi / Real.exp 1) ^ 2 * (Real.exp 1 / (2 * Real.pi)) ^ 2 = 2 := by
          field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']
        linarith
      calc
        (N : ℝ) + 2 ≤ (N : ℝ) * 2 := by linarith
        _ ≤ (N : ℝ) * ((N : ℝ) * (Real.exp 1 / (2 * Real.pi)) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hNr.le
        _ = (Real.exp 1 * (N : ℝ) / (2 * Real.pi)) ^ 2 := by ring
    have hlog := Real.log_le_log (by positivity) hN2_le
    rw [Real.log_pow] at hlog
    linarith
  have hLQ_ub : Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((Q : ℝ) + 1))) ≤
      Real.log (Real.exp 1 / η) := by
    have hlt : (N : ℝ) * η / (2 * Real.pi) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : (N : ℝ) * η < 2 * Real.pi * ((Q : ℝ) + 1) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hlt |>.trans_eq (by ring)
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) hη0]
    nlinarith [Real.exp_pos 1]
  have hLQ_nn : 0 ≤ Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((Q : ℝ) + 1))) := by
    have harg : Real.exp 1 ≤ Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((Q : ℝ) + 1)) := by
      have h2piQ : 2 * Real.pi * ((Q : ℝ) + 1) ≤ (N : ℝ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hQN
        linarith
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h2piQ (Real.exp_pos 1).le
    have := Real.log_le_log (Real.exp_pos 1) harg
    rw [Real.log_exp] at this
    linarith
  have hLη_pos : 0 < Real.log (Real.exp 1 / η) :=
    Real.log_pos ((one_lt_div hη0).mpr (lt_trans hη1 exp_one_gt_one))
  have hL1_ge_Lη : 2 * Real.log (Real.exp 1 / η) ≤
      Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi)) := by
    have hlog4 : 4 * Real.log (Real.exp 1 / η) ≤ Real.log ((N : ℝ) + 2) := by
      calc
        4 * Real.log (Real.exp 1 / η) = Real.log ((Real.exp 1 / η) ^ 4) := by
          rw [Real.log_pow]; ring
        _ ≤ Real.log ((N : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hpow_diff : (1 / 2 : ℝ) * (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi))) ^ d ≤
      (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi))) ^ d -
        (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((Q : ℝ) + 1)))) ^ d := by
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := by gcongr; norm_num
      simpa using this
    have hpow_LQ : (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((Q : ℝ) + 1)))) ^ d ≤
        (Real.log (Real.exp 1 / η)) ^ d := pow_le_pow_left₀ hLQ_nn hLQ_ub d
    have hpow_L1 : 2 * (Real.log (Real.exp 1 / η)) ^ d ≤
        (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi))) ^ d := by
      calc
        2 * (Real.log (Real.exp 1 / η)) ^ d ≤ 2 ^ d * (Real.log (Real.exp 1 / η)) ^ d := by
          gcongr
        _ = (2 * Real.log (Real.exp 1 / η)) ^ d := by ring
        _ ≤ (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi))) ^ d :=
          pow_le_pow_left₀ (by positivity) hL1_ge_Lη d
    linarith
  have hL1_pow : ((1 / 2 : ℝ) ^ d) * (Real.log ((N : ℝ) + 2)) ^ d ≤
      (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi))) ^ d := by
    calc
      ((1 / 2 : ℝ) ^ d) * (Real.log ((N : ℝ) + 2)) ^ d
          = ((1 / 2 : ℝ) * Real.log ((N : ℝ) + 2)) ^ d := by ring
      _ ≤ (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi))) ^ d :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hL1_ge d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  calc
    (1 / ((d : ℝ) * 2 ^ (d + 2))) * (Real.log ((N : ℝ) + 2)) ^ d
        = (1 / 2 : ℝ) * (((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d * (Real.log ((N : ℝ) + 2)) ^ d)) /
            (d : ℝ)) := by
      simp only [one_div, pow_add, inv_pow]; ring
    _ ≤ (1 / 2 : ℝ) *
        (((Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi))) ^ d -
           (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((Q : ℝ) + 1)))) ^ d) / (d : ℝ)) := by
      gcongr; linarith
    _ = (1 / 2 : ℝ) *
        ∫ u in (1 : ℝ)..((Q : ℝ) + 1),
          (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * u))) ^ (d - 1) / u := by
      rw [integral_log_pow_div_eq hd hN_pos]
    _ ≤ (1 / 2 : ℝ) *
        ∑ q ∈ Finset.range Q,
          (Real.log (Real.exp 1 * (N : ℝ) / (2 * Real.pi * ((q : ℝ) + 1)))) ^ (d - 1) /
            ((q : ℝ) + 1) := by
      gcongr; exact sum_log_inv_ge_integral hN_pos hQN
    _ ≤ ∑ q ∈ Finset.range Q, ∫ t in oscInterval N q, f t := hsum_term
    _ = ∫ t in ⋃ q ∈ Finset.range Q, oscInterval N q, f t := hbiUnion
    _ ≤ ∫ t in Set.Ioo 0 η, f t := hint_le

/-! ### 5. Main theorem: uniform weighted oscillation lower bound -/

/-- For `1 ≤ d` and `0 < η < 1`, there exists `c > 0` depending only on `d` and `η` such that
`c * (Real.log (|m| + 2)) ^ d ≤ ∫ t in Ioo 0 η, ‖exp(i m t) - 1‖ ^ 2 * (log(e / t)) ^ (d - 1) / t`
for every integer `m` with `1 ≤ |m|`. -/
theorem integral_oscillation_weight_ge {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ m : ℤ, 1 ≤ |m| →
        c * (Real.log (|(m : ℝ)| + 2)) ^ d ≤
          ∫ t in Set.Ioo 0 η,
            ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
              (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
  let N₀ : ℕ := oscThreshold η
  let c₀ : ℝ := 1 / ((d : ℝ) * 2 ^ (d + 2))
  have hc₀ : 0 < c₀ := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  let Ival : ℕ → ℝ := fun N ↦
    ∫ t in Set.Ioo 0 η,
      ‖Complex.exp (Complex.I * ((N : ℤ) : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
        (Real.log (Real.exp 1 / t)) ^ (d - 1) / t
  let ratio : ℕ → ℝ := fun N ↦ Ival N / (Real.log ((N : ℝ) + 2)) ^ d
  let S : Finset ℕ := Finset.Ico 1 N₀
  let c : ℝ := if hS : S.Nonempty then min c₀ (S.inf' hS ratio) else c₀
  have hc_pos : 0 < c := by
    by_cases hS : S.Nonempty
    · dsimp only [c]; split_ifs
      refine lt_min hc₀ ((Finset.lt_inf'_iff hS).mpr (fun N hN ↦ ?_))
      have hN1 : 1 ≤ N := (Finset.mem_Ico.mp hN).1
      have hIpos : 0 < Ival N := integral_oscillation_weight_pos hN1 hη0 hη1
      have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
      exact div_pos hIpos (pow_pos hlog_pos d)
    · dsimp only [c]; split_ifs; exact hc₀
  refine ⟨c, hc_pos, fun m hm ↦ ?_⟩
  let N : ℕ := m.natAbs
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr (by intro h0; simp [h0] at hm)
  have hm_abs : |(m : ℝ)| = (N : ℝ) := by
    simp [N]
  have hI_eq : (∫ t in Set.Ioo 0 η,
      ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) - 1‖ ^ 2 *
        (Real.log (Real.exp 1 / t)) ^ (d - 1) / t) = Ival N := by
    rcases Int.natAbs_eq m with hpos | hneg
    · rw [hpos]
    · rw [hneg]
      refine setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ ?_)
      exact norm_exp_I_mul_neg_int_sub_one_sq N t ▸ rfl
  rw [hm_abs, hI_eq]
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  by_cases hlt : N < N₀
  · have hNS : N ∈ S := Finset.mem_Ico.mpr ⟨hN1, hlt⟩
    have hS : S.Nonempty := ⟨N, hNS⟩
    have hc_le : c ≤ ratio N := by
      dsimp only [c]; split_ifs
      exact (min_le_right _ _).trans (Finset.inf'_le ratio hNS)
    calc
      c * (Real.log ((N : ℝ) + 2)) ^ d ≤ ratio N * (Real.log ((N : ℝ) + 2)) ^ d :=
        mul_le_mul_of_nonneg_right hc_le (pow_pos hlog_pos d).le
      _ = Ival N := div_mul_cancel₀ _ (pow_pos hlog_pos d).ne'
  · have hge : N₀ ≤ N := Nat.le_of_not_lt hlt
    have hc_le : c ≤ c₀ := by
      dsimp only [c]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    calc
      c * (Real.log ((N : ℝ) + 2)) ^ d ≤ c₀ * (Real.log ((N : ℝ) + 2)) ^ d :=
        mul_le_mul_of_nonneg_right hc_le (pow_pos hlog_pos d).le
      _ ≤ Ival N := integral_oscillation_weight_large_ge hd hη0 hη1 hge

end Papers.arxiv_2606_21637
