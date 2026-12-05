module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni J. Takalo, "Prime-Weighted
   Interference Patterns Inspired by the Euler Product", arXiv:2602.21719,
   https://arxiv.org/abs/2602.21719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21719.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Continuous Prime-Density Integral and Abel Summation for the Budget

This module formalizes the continuous prime-density integral approximation
`sqAmplitudeIntegral P x = ∫ t in 2..P, t ^ (-2x) / log t` for the squared-amplitude budget
`sqAmplitudeBudget P x`, its exact evaluation at `x = 1 / 2`, its high-energy asymptotics for
`x < 1 / 2`, and the Abel-summation error estimate comparing `sqAmplitudeBudget P x` against
`sqAmplitudeIntegral P x` from Jouni J. Takalo, *Prime-Weighted Interference Patterns Inspired
by the Euler Product* (`arXiv:2602.21719`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_21719.sqAmplitudeIntegral`: the heuristic prime-density integral
  `∫ t in (2 : ℝ)..P, t ^ (-(2 * x)) / Real.log t`.
* `Papers.arxiv_2602_21719.sqAmplitudeIntegral_half` and
  `Papers.arxiv_2602_21719.isEquivalent_sqAmplitudeIntegral_half_log_log`: exact evaluation and
  `log (log P)` asymptotic equivalence at `x = 1 / 2`.
* `Papers.arxiv_2602_21719.tendsto_sqAmplitudeIntegral_div_rpow_div_log` and
  `Papers.arxiv_2602_21719.isEquivalent_sqAmplitudeIntegral_high_energy`: high-energy
  asymptotics for `x < 1 / 2`.
* `Papers.arxiv_2602_21719.tendsto_budget_sub_integral_div_rpow_div_log`: Abel-summation and
  Prime Number Theorem error bound showing `(B_P(x) - ∫_2^P t^{-2x} / log t dt) /
  (P^{1 - 2x} / ((1 - 2x) log P)) → 0` for `x < 1 / 2`.

## Source correspondence

* Squared-amplitude integral heuristic (`sqAmplitudeIntegral` and Abel-summation comparison):
  `Manuscript_1.tex`, Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2602_21719

section IntegralModel

/-- Continuous prime-density integral approximation `∫ t in 2..P, t ^ (-2x) / log t` for the
squared-amplitude budget `sqAmplitudeBudget P x`. -/
noncomputable def sqAmplitudeIntegral (P x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..P, t ^ (-(2 * x)) / Real.log t

/-- Definitional unfolding of `sqAmplitudeIntegral`. -/
theorem sqAmplitudeIntegral_def (P x : ℝ) :
    sqAmplitudeIntegral P x = ∫ t in (2 : ℝ)..P, t ^ (-(2 * x)) / Real.log t :=
  rfl

/-- At the lower cutoff `P = 2`, `sqAmplitudeIntegral 2 x` vanishes. -/
@[simp, grind =]
theorem sqAmplitudeIntegral_two (x : ℝ) : sqAmplitudeIntegral 2 x = 0 := by
  rw [sqAmplitudeIntegral_def, intervalIntegral.integral_same]

/-- For `P ≥ 2`, `sqAmplitudeIntegral P x` is nonnegative. -/
theorem sqAmplitudeIntegral_nonneg {P : ℝ} (hP : 2 ≤ P) (x : ℝ) :
    0 ≤ sqAmplitudeIntegral P x := by
  rw [sqAmplitudeIntegral_def]
  refine intervalIntegral.integral_nonneg hP fun t ht ↦ ?_
  have ht0 : 0 < t := by linarith [ht.1]
  have hlog : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  exact div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le

private lemma continuousOn_inv_mul_log {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := (zero_lt_one.trans (ha.trans_le ht.1)).ne'
  have hlog : Real.log t ≠ 0 := (Real.log_pos (ha.trans_le ht.1)).ne'
  exact ((continuousAt_inv₀ ht0).div (Real.continuousAt_log ht0) hlog).continuousWithinAt

/-- Closed-form evaluation of the integral heuristic at `x = 1 / 2` for `P ≥ 2`. -/
theorem sqAmplitudeIntegral_half {P : ℝ} (hP : 2 ≤ P) :
    sqAmplitudeIntegral P (1 / 2) = Real.log (Real.log P) - Real.log (Real.log 2) := by
  rw [sqAmplitudeIntegral_def]
  have heq :
      ∫ t in (2 : ℝ)..P, t ^ (-(2 * (1 / 2 : ℝ))) / Real.log t =
        ∫ t in (2 : ℝ)..P, t⁻¹ / Real.log t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show -(2 * (1 / 2 : ℝ)) = -1 by ring, Real.rpow_neg_one]
  rw [heq]
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) P,
      HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (t⁻¹ / Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hP] at ht
    have ht2 : 2 ≤ t := ht.1
    exact Real.hasDerivAt_log_log (by linarith) (by linarith) (by linarith)
  have hint : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ / Real.log t) volume 2 P := by
    refine (continuousOn_inv_mul_log (a := 2) (b := P) one_lt_two).mono ?_ |>.intervalIntegrable
    rw [Set.uIcc_of_le hP]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- At the balance exponent `x = 1 / 2`, `sqAmplitudeIntegral P (1 / 2) ~ log (log P)` as
`P → ∞`. -/
theorem isEquivalent_sqAmplitudeIntegral_half_log_log :
    (fun P : ℝ ↦ sqAmplitudeIntegral P (1 / 2)) ~[atTop] (fun P : ℝ ↦ Real.log (Real.log P)) := by
  have hloglog : Tendsto (fun P : ℝ ↦ Real.log (Real.log P)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hsub :
      Tendsto (fun P : ℝ ↦ 1 - Real.log (Real.log 2) / Real.log (Real.log P)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun P : ℝ ↦ Real.log (Real.log 2) / Real.log (Real.log P)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hloglog
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ), hloglog.eventually_gt_atTop 0] with P hP2 hPll
  rw [Pi.div_apply, sqAmplitudeIntegral_half hP2, sub_div, div_self hPll.ne']

end IntegralModel

section IntegralAsymptoticsAndAbel

private noncomputable def sqAmplitudeIntegrandDeriv (x t : ℝ) : ℝ :=
  -((2 * x) * t ^ (-(2 * x) - 1) / Real.log t + t ^ (-(2 * x) - 1) / (Real.log t) ^ 2)

private lemma hasDerivAt_sqAmplitudeIntegrand {x t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ (-(2 * x)) / Real.log u)
      (sqAmplitudeIntegrandDeriv x t) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (-(2 * x)))
      (-(2 * x) * t ^ (-(2 * x) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  refine (hpow.div hlog hlogt.ne').congr_deriv ?_
  have hexp : t ^ (-(2 * x)) * t⁻¹ = t ^ (-(2 * x) - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, sub_eq_add_neg]
  rw [hexp]
  have hlogne : Real.log t ≠ 0 := hlogt.ne'
  dsimp only [sqAmplitudeIntegrandDeriv]
  field_simp
  ring

private lemma continuousOn_rpow_div_log {r a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ t ^ r / Real.log t) (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := (zero_lt_one.trans (ha.trans_le ht.1)).ne'
  have hlog : Real.log t ≠ 0 := (Real.log_pos (ha.trans_le ht.1)).ne'
  exact ((Real.hasDerivAt_rpow_const (Or.inl ht0)).continuousAt.div
    (Real.continuousAt_log ht0) hlog).continuousWithinAt

private lemma continuousOn_rpow_div_log_sq {r a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ t ^ r / (Real.log t) ^ 2) (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := (zero_lt_one.trans (ha.trans_le ht.1)).ne'
  have hlog : Real.log t ≠ 0 := (Real.log_pos (ha.trans_le ht.1)).ne'
  exact ((Real.hasDerivAt_rpow_const (Or.inl ht0)).continuousAt.div
    ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hlog)).continuousWithinAt

private lemma continuousOn_sqAmplitudeIntegrandDeriv {x a b : ℝ} (ha : 1 < a) :
    ContinuousOn (sqAmplitudeIntegrandDeriv x) (Set.Icc a b) := by
  have h1 := (continuousOn_rpow_div_log (r := -(2 * x) - 1) (b := b) ha).const_mul (2 * x)
  have h2 := continuousOn_rpow_div_log_sq (r := -(2 * x) - 1) (b := b) ha
  refine (h1.add h2).neg.congr fun t _ ↦ ?_
  dsimp only [sqAmplitudeIntegrandDeriv, Pi.neg_apply, Pi.add_apply]
  ring

private lemma sqAmplitudeBudget_sub_sqAmplitudeIntegral_eq {x P : ℝ} (hP : 2 ≤ P) :
    sqAmplitudeBudget P x - sqAmplitudeIntegral P x =
      (P ^ (-(2 * x)) / Real.log P) * (Chebyshev.theta P - P) +
        2 * ((2 : ℝ) ^ (-(2 * x)) / Real.log 2) -
        ∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun u ↦ u ^ (-(2 * x)) / Real.log u
  have hc0 : c 0 = 0 := ite_eq_right Nat.not_prime_zero
  have hc1 : c 1 = 0 := ite_eq_right Nat.not_prime_one
  have hc_sum (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) P, HasDerivAt f (sqAmplitudeIntegrandDeriv x t) t :=
    fun t ht ↦ hasDerivAt_sqAmplitudeIntegrand (one_lt_two.trans_le ht.1)
  have hf'_cont : ContinuousOn (sqAmplitudeIntegrandDeriv x) (Set.Icc 2 P) :=
    continuousOn_sqAmplitudeIntegrandDeriv one_lt_two
  have hf'_int : IntegrableOn (deriv f) (Set.Icc 2 P) :=
    hf'_cont.integrableOn_Icc.congr_fun (fun t ht ↦ (hf_deriv t ht).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 P
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf'_int
  have hbudget_eq : ∑ k ∈ Icc 0 ⌊P⌋₊, f k * c k = sqAmplitudeBudget P x := by
    rw [sqAmplitudeBudget_def, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c, f]
    split_ifs with hk
    · have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      rw [div_mul_cancel₀ _ hlogk]
    · rw [mul_zero]
  have hint_theta_eq :
      ∫ t in Set.Ioc (2 : ℝ) P, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
        ∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * Chebyshev.theta t := by
    rw [← intervalIntegral.integral_of_le hP]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hP] at ht
    rw [(hf_deriv t ht).deriv, hc_sum]
  have hint_f : IntervalIntegrable f volume 2 P := by
    refine ((continuousOn_rpow_div_log (r := -(2 * x)) (a := 2) (b := P)
      one_lt_two).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hP]
  have hint_f't : IntervalIntegrable (fun t : ℝ ↦ sqAmplitudeIntegrandDeriv x t * t)
      volume 2 P := by
    refine ((hf'_cont.mul continuousOn_id).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hP]
  have hderiv_prod : ∀ t ∈ Set.uIcc (2 : ℝ) P,
      HasDerivAt (fun u : ℝ ↦ u * f u) (f t + sqAmplitudeIntegrandDeriv x t * t) t := by
    intro t ht
    rw [Set.uIcc_of_le hP] at ht
    exact ((hasDerivAt_id t).mul (hf_deriv t ht)).congr_deriv (by simp only [id_eq]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod (hint_f.add hint_f't)
  rw [intervalIntegral.integral_add hint_f hint_f't] at hftc
  have hint_f'θ : IntervalIntegrable (fun t : ℝ ↦ sqAmplitudeIntegrandDeriv x t * Chebyshev.theta t)
      volume 2 P := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hP]
    have hmul_int := integrableOn_mul_sum_Icc (m := 0) c zero_le_two hf'_int
    refine (hmul_int.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioc
    dsimp only
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
  have hint_sub :
      (∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * Chebyshev.theta t) -
          (∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * t) =
        ∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t) := by
    rw [← intervalIntegral.integral_sub hint_f'θ hint_f't]
    refine intervalIntegral.integral_congr fun t _ ↦ (mul_sub _ _ _).symm
  rw [hbudget_eq, hc_sum, hint_theta_eq] at habel
  rw [sqAmplitudeIntegral_def]
  change sqAmplitudeBudget P x - ∫ t in (2 : ℝ)..P, f t =
    f P * (Chebyshev.theta P - P) + 2 * f 2 -
      ∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)
  linarith [habel, hftc, hint_sub]

private lemma intervalIntegrable_rpow {r a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
  exact (Real.hasDerivAt_rpow_const (Or.inl ht0)).continuousAt.continuousWithinAt

private lemma integral_rpow_sub_one_le {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (β - 1) ≤ b ^ β / β := by
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ ↦ u ^ β / β) (t ^ (β - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    refine ((Real.hasDerivAt_rpow_const (Or.inl ht0)).div_const β).congr_deriv ?_
    exact mul_div_cancel_left₀ _ hβ.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_rpow ha hab)]
  have ha_nn : 0 ≤ a ^ β / β := div_nonneg (Real.rpow_nonneg ha.le β) hβ.le
  linarith [sub_div (b ^ β) (a ^ β) β]

private lemma intervalIntegrable_rpow_div_log_sq {r a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ r / (Real.log t) ^ 2) volume a b := by
  refine ((continuousOn_rpow_div_log_sq (r := r) (a := a) (b := b) ha).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le hab]

private lemma sqAmplitudeIntegral_eq_of_lt_half {x P : ℝ} (hx : x < 1 / 2) (hP : 2 ≤ P) :
    sqAmplitudeIntegral P x =
      P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P) -
        (2 : ℝ) ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log 2) +
        (1 - 2 * x)⁻¹ * ∫ t in (2 : ℝ)..P, t ^ ((1 - 2 * x) - 1) / (Real.log t) ^ 2 := by
  set β : ℝ := 1 - 2 * x
  have hβ : 0 < β := sub_pos.mpr (by linarith)
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) P,
      HasDerivAt (fun u : ℝ ↦ u ^ β / (β * Real.log u))
        (t ^ (-(2 * x)) / Real.log t - β⁻¹ * (t ^ (β - 1) / (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hP] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ β) (β * t ^ (β - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have hden : HasDerivAt (fun u : ℝ ↦ β * Real.log u) (β * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul β
    refine (hpow.div hden (mul_pos hβ hlogt).ne').congr_deriv ?_
    have hexp : t ^ β * t⁻¹ = t ^ (β - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, sub_eq_add_neg]
    have hpow_eq : t ^ (-(2 * x)) = t ^ (β - 1) := by
      dsimp only [β]
      ring_nf
    have hβne : β ≠ 0 := hβ.ne'
    have hlogne : Real.log t ≠ 0 := hlogt.ne'
    rw [hpow_eq, mul_left_comm (t ^ β) β t⁻¹, hexp]
    field_simp
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(2 * x)) / Real.log t) volume 2 P := by
    refine ((continuousOn_rpow_div_log (r := -(2 * x)) (a := 2) (b := P)
      one_lt_two).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hP]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ β⁻¹ * (t ^ (β - 1) / (Real.log t) ^ 2))
      volume 2 P :=
    (intervalIntegrable_rpow_div_log_sq (r := β - 1) one_lt_two hP).const_mul β⁻¹
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  rw [sqAmplitudeIntegral_def]
  linarith

private lemma integral_rpow_sub_one_div_log_sq_le {β P : ℝ} (hβ : 0 < β) (hP : 4 ≤ P) :
    ∫ t in (2 : ℝ)..P, t ^ (β - 1) / (Real.log t) ^ 2 ≤
      P ^ (β / 2) / (β * (Real.log 2) ^ 2) + 4 * P ^ β / (β * (Real.log P) ^ 2) := by
  have hP0 : 0 < P := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have h2_sqrt : 2 ≤ √P := by
    have h4 : √(4 : ℝ) ≤ √P := Real.sqrt_le_sqrt hP
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h4
  have hsqrt_le : √P ≤ P := by
    rw [Real.sqrt_le_self_iff]
    exact Or.inr (by linarith)
  have hsqrt_pos : 0 < √P := Real.sqrt_pos.mpr hP0
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (β - 1) / (Real.log t) ^ 2) volume 2 √P :=
    intervalIntegrable_rpow_div_log_sq (r := β - 1) one_lt_two h2_sqrt
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (β - 1) / (Real.log t) ^ 2) volume √P P :=
    intervalIntegrable_rpow_div_log_sq (r := β - 1) (one_lt_two.trans_le h2_sqrt) hsqrt_le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hb1 : ∫ t in (2 : ℝ)..√P, t ^ (β - 1) / (Real.log t) ^ 2 ≤
      P ^ (β / 2) / (β * (Real.log 2) ^ 2) := by
    have hmono : ∫ t in (2 : ℝ)..√P, t ^ (β - 1) / (Real.log t) ^ 2 ≤
        ∫ t in (2 : ℝ)..√P, (Real.log 2)⁻¹ ^ 2 * t ^ (β - 1) := by
      refine intervalIntegral.integral_mono_on h2_sqrt hint1
        ((intervalIntegrable_rpow (by norm_num) h2_sqrt).const_mul _) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      rw [div_eq_mul_inv, mul_comm, inv_pow]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hlog2) (pow_le_pow_left₀ hlog2.le hlogt 2))
        (Real.rpow_nonneg ht0 _)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsqrt_pow : (√P) ^ β = P ^ (β / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP0.le]
      congr 1
      ring
    calc ∫ t in (2 : ℝ)..√P, t ^ (β - 1) / (Real.log t) ^ 2
        ≤ (Real.log 2)⁻¹ ^ 2 * ∫ t in (2 : ℝ)..√P, t ^ (β - 1) := hmono
      _ ≤ (Real.log 2)⁻¹ ^ 2 * ((√P) ^ β / β) :=
          mul_le_mul_of_nonneg_left (integral_rpow_sub_one_le hβ (by norm_num) h2_sqrt)
            (by positivity)
      _ = P ^ (β / 2) / (β * (Real.log 2) ^ 2) := by
          rw [hsqrt_pow, inv_pow]; ring
  have hb2 : ∫ t in √P..P, t ^ (β - 1) / (Real.log t) ^ 2 ≤
      4 * P ^ β / (β * (Real.log P) ^ 2) := by
    have hlog_sqrt : Real.log √P = Real.log P / 2 := Real.log_sqrt hP0.le
    have hlog_sqrt_pos : 0 < Real.log √P := Real.log_pos (one_lt_two.trans_le h2_sqrt)
    have hmono : ∫ t in √P..P, t ^ (β - 1) / (Real.log t) ^ 2 ≤
        ∫ t in √P..P, (4 / (Real.log P) ^ 2) * t ^ (β - 1) := by
      refine intervalIntegral.integral_mono_on hsqrt_le hint2
        ((intervalIntegrable_rpow hsqrt_pos hsqrt_le).const_mul _) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := hsqrt_pos.le.trans ht.1
      have hlogt : Real.log √P ≤ Real.log t := Real.log_le_log hsqrt_pos ht.1
      have hsq : (Real.log P) ^ 2 / 4 ≤ (Real.log t) ^ 2 := by
        have h1 := pow_le_pow_left₀ hlog_sqrt_pos.le hlogt 2
        rw [hlog_sqrt, div_pow] at h1
        linarith
      rw [div_eq_mul_inv, mul_comm (4 / (Real.log P) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0 _)
      rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos (hlog_sqrt_pos.trans_le hlogt))
        (sq_pos_of_pos hlogP)]
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    calc ∫ t in √P..P, t ^ (β - 1) / (Real.log t) ^ 2
        ≤ (4 / (Real.log P) ^ 2) * ∫ t in √P..P, t ^ (β - 1) := hmono
      _ ≤ (4 / (Real.log P) ^ 2) * (P ^ β / β) :=
          mul_le_mul_of_nonneg_left (integral_rpow_sub_one_le hβ hsqrt_pos hsqrt_le) (by positivity)
      _ = 4 * P ^ β / (β * (Real.log P) ^ 2) := by ring
  linarith

private lemma tendsto_integral_rpow_sub_one_div_log_sq_div_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto
      (fun P : ℝ ↦
        (∫ t in (2 : ℝ)..P, t ^ (β - 1) / (Real.log t) ^ 2) / (P ^ β / (β * Real.log P)))
      atTop (𝓝 0) := by
  have h1 : Tendsto
      (fun P : ℝ ↦ ((Real.log 2) ^ 2)⁻¹ * (Real.log P / P ^ (β / 2))) atTop (𝓝 0) := by
    have hlog := (isLittleO_log_rpow_atTop (r := β / 2) (half_pos hβ)).tendsto_div_nhds_zero
    simpa only [mul_zero] using hlog.const_mul ((Real.log 2) ^ 2)⁻¹
  have h2 : Tendsto (fun P : ℝ ↦ (4 : ℝ) / Real.log P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hsum : Tendsto
      (fun P : ℝ ↦ ((Real.log 2) ^ 2)⁻¹ * (Real.log P / P ^ (β / 2)) + 4 / Real.log P)
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with P hP
    have hP0 : 0 < P := by linarith
    have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
    have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..P, t ^ (β - 1) / (Real.log t) ^ 2 := by
      refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
      exact div_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (sq_nonneg _)
    positivity
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with P hP
    have hP0 : 0 < P := by linarith
    have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
    have hM_pos : 0 < P ^ β / (β * Real.log P) := by positivity
    have hhalf : P ^ (β / 2) * P ^ (β / 2) = P ^ β := by
      rw [← Real.rpow_add hP0, add_halves]
    have hle := integral_rpow_sub_one_div_log_sq_le hβ hP
    calc (∫ t in (2 : ℝ)..P, t ^ (β - 1) / (Real.log t) ^ 2) / (P ^ β / (β * Real.log P))
        ≤ (P ^ (β / 2) / (β * (Real.log 2) ^ 2) + 4 * P ^ β / (β * (Real.log P) ^ 2)) /
            (P ^ β / (β * Real.log P)) :=
          div_le_div_of_nonneg_right hle hM_pos.le
      _ = ((Real.log 2) ^ 2)⁻¹ * (Real.log P / P ^ (β / 2)) + 4 / Real.log P := by
          have hPβ : P ^ β ≠ 0 := (Real.rpow_pos_of_pos hP0 β).ne'
          have hPβ2 : P ^ (β / 2) ≠ 0 := (Real.rpow_pos_of_pos hP0 (β / 2)).ne'
          have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
          have hlogPne : Real.log P ≠ 0 := hlogP.ne'
          have hβne : β ≠ 0 := hβ.ne'
          rw [← hhalf]
          field_simp

/-- In the high-energy regime `x < 1 / 2`, the continuous integral heuristic satisfies
`sqAmplitudeIntegral P x / (P ^ (1 - 2 * x) / ((1 - 2 * x) * log P)) → 1` as `P → ∞`. -/
theorem tendsto_sqAmplitudeIntegral_div_rpow_div_log {x : ℝ} (hx : x < 1 / 2) :
    Tendsto
      (fun P : ℝ ↦ sqAmplitudeIntegral P x / (P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)))
      atTop (𝓝 1) := by
  set β : ℝ := 1 - 2 * x
  have hβ : 0 < β := sub_pos.mpr (by linarith)
  have hconst : Tendsto
      (fun P : ℝ ↦ ((2 : ℝ) ^ β / Real.log 2) * (Real.log P / P ^ β)) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
    simpa only [mul_zero] using h0.const_mul ((2 : ℝ) ^ β / Real.log 2)
  have hint := (tendsto_integral_rpow_sub_one_div_log_sq_div_atTop hβ).const_mul β⁻¹
  rw [mul_zero] at hint
  have hdiff : Tendsto
      (fun P : ℝ ↦
        1 - ((2 : ℝ) ^ β / Real.log 2) * (Real.log P / P ^ β) +
          β⁻¹ * ((∫ t in (2 : ℝ)..P, t ^ (β - 1) / (Real.log t) ^ 2) /
            (P ^ β / (β * Real.log P))))
      atTop (𝓝 1) := by
    simpa only [sub_zero, add_zero] using (tendsto_const_nhds.sub hconst).add hint
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with P hP
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hPβ : P ^ β ≠ 0 := (Real.rpow_pos_of_pos hP0 β).ne'
  have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogPne : Real.log P ≠ 0 := hlogP.ne'
  have hβne : β ≠ 0 := hβ.ne'
  rw [sqAmplitudeIntegral_eq_of_lt_half hx (by linarith)]
  dsimp only [β] at *
  field_simp

/-- In the high-energy regime `x < 1 / 2`,
`sqAmplitudeIntegral P x ~ P ^ (1 - 2 * x) / ((1 - 2 * x) * log P)` as `P → ∞`. -/
theorem isEquivalent_sqAmplitudeIntegral_high_energy {x : ℝ} (hx : x < 1 / 2) :
    (fun P : ℝ ↦ sqAmplitudeIntegral P x) ~[atTop]
      (fun P : ℝ ↦ P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_sqAmplitudeIntegral_div_rpow_div_log hx)

section HighEnergyRegimeHelper
open scoped NumberField

private lemma image_natGenerator_primesLE_rat (x : ℝ) :
    (TauCeti.primesLE ℚ x).image Rat.HeightOneSpectrum.natGenerator = Nat.primesLE ⌊x⌋₊ := by
  ext p
  simp only [Finset.mem_image, TauCeti.mem_normLE, Nat.mem_primesLE]
  refine ⟨fun ⟨v, hv, hgen⟩ ↦ ?_, fun ⟨hp_le, hp⟩ ↦ ?_⟩
  · subst hgen
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    exact ⟨Nat.le_floor hv, Rat.HeightOneSpectrum.prime_natGenerator v⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hx0 : 0 ≤ x := by
      by_contra hneg
      push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at hp_le
      omega
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    exact ⟨v, hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hx0),
      Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ hv⟩

private lemma primeTheta_rat_eq_chebyshev_theta (x : ℝ) :
    TauCeti.primeTheta ℚ Set.univ x = Chebyshev.theta x := by
  have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) :=
    fun v w h ↦ IsDedekindDomain.HeightOneSpectrum.ext <| by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
  rw [TauCeti.primeTheta_apply, Chebyshev.theta_eq_sum_primesLE,
    ← image_natGenerator_primesLE_rat x, Finset.sum_image fun v _ w _ h ↦ hinj h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [Rat.HeightOneSpectrum.absNorm_asIdeal]

end HighEnergyRegimeHelper

private lemma chebyshev_theta_isEquivalent_id :
    Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x) := by
  refine (TauCeti.primeIdealTheorem ℚ).2.1.congr_left (Eventually.of_forall ?_)
  exact primeTheta_rat_eq_chebyshev_theta

private lemma intervalIntegrable_sqAmplitudeIntegrandDeriv_mul_theta_sub_id {x a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t))
      volume a b := by
  have hf'_cont : ContinuousOn (sqAmplitudeIntegrandDeriv x) (Set.Icc a b) :=
    continuousOn_sqAmplitudeIntegrandDeriv (one_lt_two.trans_le ha)
  have hf'_int : IntegrableOn (sqAmplitudeIntegrandDeriv x) (Set.Icc a b) :=
    hf'_cont.integrableOn_Icc
  have hint_θ : IntervalIntegrable
      (fun t : ℝ ↦ sqAmplitudeIntegrandDeriv x t * Chebyshev.theta t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
    have hc_sum (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
      rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    have hmul := integrableOn_mul_sum_Icc (m := 0) c (zero_le_two.trans ha) hf'_int
    refine (hmul.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by dsimp only; rw [hc_sum]) measurableSet_Ioc
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ sqAmplitudeIntegrandDeriv x t * t) volume a b := by
    refine ((hf'_cont.mul continuousOn_id).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab]
  rw [show (fun t : ℝ ↦ sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)) =
      fun t ↦ sqAmplitudeIntegrandDeriv x t * Chebyshev.theta t -
        sqAmplitudeIntegrandDeriv x t * t from funext fun t ↦ mul_sub _ _ _]
  exact hint_θ.sub hint_t

private lemma abs_sqAmplitudeIntegrandDeriv_le {x t : ℝ} (ht : 2 ≤ t) :
    |sqAmplitudeIntegrandDeriv x t| ≤
      (|2 * x| + (Real.log 2)⁻¹) * t ^ (-(2 * x) - 1) / Real.log t := by
  have ht0 : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htpow_nn : 0 ≤ t ^ (-(2 * x) - 1) := Real.rpow_nonneg ht0.le _
  dsimp only [sqAmplitudeIntegrandDeriv]
  rw [abs_neg]
  have h1 : |(2 * x) * t ^ (-(2 * x) - 1) / Real.log t| =
      |2 * x| * t ^ (-(2 * x) - 1) / Real.log t := by
    rw [abs_div, abs_mul, abs_of_nonneg htpow_nn, abs_of_pos hlogt]
  have h2 : |t ^ (-(2 * x) - 1) / (Real.log t) ^ 2| ≤
      (Real.log 2)⁻¹ * t ^ (-(2 * x) - 1) / Real.log t := by
    rw [abs_of_nonneg (div_nonneg htpow_nn (sq_nonneg _))]
    calc t ^ (-(2 * x) - 1) / (Real.log t) ^ 2
        = (Real.log t)⁻¹ * t ^ (-(2 * x) - 1) / Real.log t := by ring
      _ ≤ (Real.log 2)⁻¹ * t ^ (-(2 * x) - 1) / Real.log t := by gcongr
  calc |(2 * x) * t ^ (-(2 * x) - 1) / Real.log t + t ^ (-(2 * x) - 1) / (Real.log t) ^ 2|
      ≤ |(2 * x) * t ^ (-(2 * x) - 1) / Real.log t| +
          |t ^ (-(2 * x) - 1) / (Real.log t) ^ 2| := abs_add_le _ _
    _ ≤ |2 * x| * t ^ (-(2 * x) - 1) / Real.log t +
          (Real.log 2)⁻¹ * t ^ (-(2 * x) - 1) / Real.log t := add_le_add (le_of_eq h1) h2
    _ = (|2 * x| + (Real.log 2)⁻¹) * t ^ (-(2 * x) - 1) / Real.log t := by ring

private lemma tendsto_integral_sqAmplitudeIntegrandDeriv_mul_theta_sub_id {x : ℝ} (hx : x < 1 / 2) :
    Tendsto
      (fun P : ℝ ↦
        (∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)) /
          (P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)))
      atTop (𝓝 0) := by
  set β : ℝ := 1 - 2 * x
  have hβ : 0 < β := sub_pos.mpr (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := |2 * x| + (Real.log 2)⁻¹
  have hA : 0 < A := add_pos_of_nonneg_of_pos (abs_nonneg _) (inv_pos.mpr hlog2)
  set δ : ℝ := ε / (4 * A)
  have hδ : 0 < δ := by positivity
  have h_littleO : (fun t : ℝ ↦ Chebyshev.theta t - t) =o[atTop] (fun t : ℝ ↦ t) :=
    chebyshev_theta_isEquivalent_id.isLittleO
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 : ℝ)).and (h_littleO.bound hδ))
  have hT2 : 2 ≤ T := (hT T le_rfl).1
  have hθ_bd : ∀ t : ℝ, T ≤ t → |Chebyshev.theta t - t| ≤ δ * t := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht0] using (hT t ht).2
  set C_T : ℝ := |∫ t in (2 : ℝ)..T, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)|
  have h_int_bd : ∀ᶠ P : ℝ in atTop,
      sqAmplitudeIntegral P x / (P ^ β / (β * Real.log P)) ≤ 2 :=
    (tendsto_sqAmplitudeIntegral_div_rpow_div_log hx).eventually (Iic_mem_nhds (by norm_num))
  have hC_lim : Tendsto (fun P : ℝ ↦ C_T / (P ^ β / (β * Real.log P))) atTop (𝓝 0) := by
    have h0 := ((isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero).const_mul (C_T * β)
    rw [mul_zero] at h0
    refine h0.congr fun P ↦ ?_
    simp only [div_div_eq_mul_div]
    ring
  have hC_bd : ∀ᶠ P : ℝ in atTop, C_T / (P ^ β / (β * Real.log P)) ≤ ε / 4 :=
    hC_lim.eventually (Iic_mem_nhds (by positivity))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (max T 4)).and (h_int_bd.and hC_bd))
  refine ⟨P₀, fun P hP ↦ ?_⟩
  obtain ⟨hPmax, hP_int, hP_C⟩ := hP₀ P hP
  have hTP : T ≤ P := (le_max_left _ _).trans hPmax
  have hP4 : 4 ≤ P := (le_max_right _ _).trans hPmax
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hM_pos : 0 < P ^ β / (β * Real.log P) := by positivity
  have hint_2T := intervalIntegrable_sqAmplitudeIntegrandDeriv_mul_theta_sub_id (x := x) le_rfl hT2
  have hint_TP := intervalIntegrable_sqAmplitudeIntegrandDeriv_mul_theta_sub_id (x := x) hT2 hTP
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_2T hint_TP
  have hI_TP : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(2 * x)) / Real.log t) volume T P := by
    refine ((continuousOn_rpow_div_log (r := -(2 * x)) (a := T) (b := P)
      (one_lt_two.trans_le hT2)).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hTP]
  have hI_2T : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(2 * x)) / Real.log t) volume 2 T := by
    refine ((continuousOn_rpow_div_log (r := -(2 * x)) (a := 2) (b := T)
      one_lt_two).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hT2]
  have htail_bd : |∫ t in T..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)| ≤
      (δ * A) * sqAmplitudeIntegral P x := by
    have hpt : ∀ t ∈ Set.Icc T P,
        |sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)| ≤
          (δ * A) * (t ^ (-(2 * x)) / Real.log t) := by
      intro t ht
      have ht2 : 2 ≤ t := hT2.trans ht.1
      have ht0 : 0 < t := by linarith
      have ht_pow : t ^ (-(2 * x) - 1) * t = t ^ (-(2 * x)) := by
        rw [show t ^ (-(2 * x) - 1) * t = t ^ (-(2 * x) - 1) * t ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add ht0]
        congr 1
        ring
      rw [abs_mul]
      calc |sqAmplitudeIntegrandDeriv x t| * |Chebyshev.theta t - t|
          ≤ (A * t ^ (-(2 * x) - 1) / Real.log t) * (δ * t) :=
            mul_le_mul (abs_sqAmplitudeIntegrandDeriv_le ht2) (hθ_bd t ht.1)
              (abs_nonneg _)
              (div_nonneg (mul_nonneg hA.le (Real.rpow_nonneg ht0.le _))
                (Real.log_pos (by linarith)).le)
        _ = (δ * A) * (t ^ (-(2 * x) - 1) * t / Real.log t) := by ring
        _ = (δ * A) * (t ^ (-(2 * x)) / Real.log t) := by rw [ht_pow]
    have hmono : |∫ t in T..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)| ≤
        (δ * A) * ∫ t in T..P, t ^ (-(2 * x)) / Real.log t := by
      calc |∫ t in T..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)|
          ≤ ∫ t in T..P, |sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)| :=
            intervalIntegral.abs_integral_le_integral_abs hTP
        _ ≤ ∫ t in T..P, (δ * A) * (t ^ (-(2 * x)) / Real.log t) :=
            intervalIntegral.integral_mono_on hTP hint_TP.abs (hI_TP.const_mul (δ * A)) hpt
        _ = (δ * A) * ∫ t in T..P, t ^ (-(2 * x)) / Real.log t :=
            intervalIntegral.integral_const_mul _ _
    have hsplit_I : (∫ t in (2 : ℝ)..T, t ^ (-(2 * x)) / Real.log t) +
        ∫ t in T..P, t ^ (-(2 * x)) / Real.log t = sqAmplitudeIntegral P x := by
      rw [sqAmplitudeIntegral_def]
      exact intervalIntegral.integral_add_adjacent_intervals hI_2T hI_TP
    have h2T_nn : 0 ≤ ∫ t in (2 : ℝ)..T, t ^ (-(2 * x)) / Real.log t :=
      sqAmplitudeIntegral_nonneg hT2 x
    have hle_I : ∫ t in T..P, t ^ (-(2 * x)) / Real.log t ≤ sqAmplitudeIntegral P x := by
      linarith
    exact hmono.trans (mul_le_mul_of_nonneg_left hle_I (by positivity))
  have hfull_bd : |∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)| ≤
      C_T + (δ * A) * sqAmplitudeIntegral P x := by
    rw [← hsplit]
    exact (abs_add_le _ _).trans (add_le_add le_rfl htail_bd)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hM_pos]
  calc |∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)| /
          (P ^ β / (β * Real.log P))
      ≤ (C_T + (δ * A) * sqAmplitudeIntegral P x) / (P ^ β / (β * Real.log P)) :=
        div_le_div_of_nonneg_right hfull_bd hM_pos.le
    _ = C_T / (P ^ β / (β * Real.log P)) +
          (δ * A) * (sqAmplitudeIntegral P x / (P ^ β / (β * Real.log P))) := by ring
    _ ≤ ε / 4 + (δ * A) * 2 := by
        gcongr
    _ = 3 * ε / 4 := by
        dsimp only [δ]
        field_simp
        ring
    _ < ε := by linarith

/-- In the high-energy regime `x < 1 / 2`, the normalized difference between the discrete prime
budget `sqAmplitudeBudget P x` and the continuous integral `sqAmplitudeIntegral P x` tends to `0`
as `P → ∞`. -/
theorem tendsto_budget_sub_integral_div_rpow_div_log {x : ℝ} (hx : x < 1 / 2) :
    Tendsto
      (fun P : ℝ ↦
        (sqAmplitudeBudget P x - sqAmplitudeIntegral P x) /
          (P ^ (1 - 2 * x) / ((1 - 2 * x) * Real.log P)))
      atTop (𝓝 0) := by
  set β : ℝ := 1 - 2 * x
  have hβ : 0 < β := sub_pos.mpr (by linarith)
  have h_theta_lim : Tendsto (fun P : ℝ ↦ (Chebyshev.theta P - P) / P) atTop (𝓝 0) :=
    chebyshev_theta_isEquivalent_id.isLittleO.tendsto_div_nhds_zero
  have ht1 : Tendsto
      (fun P : ℝ ↦
        (P ^ (-(2 * x)) / Real.log P) * (Chebyshev.theta P - P) / (P ^ β / (β * Real.log P)))
      atTop (𝓝 0) := by
    have hmul := h_theta_lim.const_mul β
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
    have hP0 : 0 < P := by linarith
    have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
    have hPβ : P ^ β = P ^ (-(2 * x)) * P := by
      conv_lhs => rw [show β = -(2 * x) + 1 by dsimp only [β]; ring]
      rw [Real.rpow_add hP0, Real.rpow_one]
    have hPpow : P ^ (-(2 * x)) ≠ 0 := (Real.rpow_pos_of_pos hP0 _).ne'
    have hPne : P ≠ 0 := hP0.ne'
    have hlogne : Real.log P ≠ 0 := hlogP.ne'
    rw [hPβ]
    field_simp
  have ht2 : Tendsto
      (fun P : ℝ ↦ 2 * ((2 : ℝ) ^ (-(2 * x)) / Real.log 2) / (P ^ β / (β * Real.log P)))
      atTop (𝓝 0) := by
    have h0 := ((isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero).const_mul
      (2 * ((2 : ℝ) ^ (-(2 * x)) / Real.log 2) * β)
    rw [mul_zero] at h0
    refine h0.congr fun P ↦ ?_
    simp only [div_div_eq_mul_div]
    ring
  have ht3 := tendsto_integral_sqAmplitudeIntegrandDeriv_mul_theta_sub_id hx
  have hcomb : Tendsto
      (fun P : ℝ ↦
        (P ^ (-(2 * x)) / Real.log P) * (Chebyshev.theta P - P) / (P ^ β / (β * Real.log P)) +
          2 * ((2 : ℝ) ^ (-(2 * x)) / Real.log 2) / (P ^ β / (β * Real.log P)) -
          (∫ t in (2 : ℝ)..P, sqAmplitudeIntegrandDeriv x t * (Chebyshev.theta t - t)) /
            (P ^ β / (β * Real.log P)))
      atTop (𝓝 0) := by
    simpa only [add_zero, sub_zero] using (ht1.add ht2).sub ht3
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
  rw [sqAmplitudeBudget_sub_sqAmplitudeIntegral_eq hP]
  ring

end IntegralAsymptoticsAndAbel

end Papers.arxiv_2602_21719
