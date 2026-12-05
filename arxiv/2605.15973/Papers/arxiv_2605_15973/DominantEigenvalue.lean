module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.DeltaAsymptotics
public import Papers.arxiv_2605_15973.ResolventBound

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Sharp Riccati Lower Bound `-M₀ < λ₀`, Lemma 4.4, and Dominant Eigenvalue Theory

Sharp Riccati lower bound `-M₀ v R P < μ` for cone eigenfunctions, Lemma 4.4 lower bound
`ε^p(Q^p) ≤ gelfandRadius ((I - A)⁻¹)` for `Q^p > Q₀`, identification of the Krein–Rutman
eigenvalue `λ₀` as the largest real eigenvalue of `tmbOperatorReal v R P`, exact formula
`gelfandRadius ((s I - A)⁻¹) = (s - λ₀)⁻¹` for all `s > 0`, and spectral dominance `Re(λ) ≤ λ₀`
over all complex eigenvalues of `tmbOperatorComplex v R P` (`arXiv:2605.15973`, Section 4).

## Main declarations

* `strict_neg_M₀_lt_cone_eigenvalue`: every real eigenvalue admitting a nonzero cone eigenfunction
  satisfies `-M₀ v R P < μ` in the dissipative port regime.
* `εp_lt_gelfandRadius_resolvent_one`, `εp_le_gelfandRadius_resolvent_one`: Lemma 4.4 lower bound
  `εp v R P Qp ≤ gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) 1)` for `Qp > Q₀`.
* `exists_dominant_eigenpair_nonStrict`, `exists_dominant_eigenpair`: existence of the dominant
  real eigenvalue `λ₀`, `IsGreatest` of the real eigenvalues, `-R < -M₀ v R P < λ₀` (with
  `λ₀ < 0` under `IsAnyStrictDissipative v`), complex spectral dominance `Re(λ) ≤ λ₀`, resolvent
  radius formula `(s - λ₀)⁻¹` for all `s > 0`, and strictly positive eigenfunction `(c₀, q₀)`.

## Source correspondence

* Section 4.1 (`\label{lem:specrad}`, `\eqref{Mp}`, `\eqref{M0}`):
  `strict_neg_M₀_lt_cone_eigenvalue`, `εp_lt_gelfandRadius_resolvent_one`,
  `εp_le_gelfandRadius_resolvent_one`.
* Section 4.2 (`\label{sec:eigenvalues}`): `exists_dominant_eigenpair_nonStrict`,
  `exists_dominant_eigenpair`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### 1. Sharp Logarithmic/Cauchy–Schwarz Lower Bound `-M₀ v R P < μ` -/

private lemma two_mul_log_le_sq_sub_one_div {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.log t ≤ (t ^ 2 - 1) / t := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let f : ℝ → ℝ := fun x ↦ x - x⁻¹ - 2 * Real.log x
  let df : ℝ → ℝ := fun x ↦ ((x - 1) / x) ^ 2
  have hdf_cont : ContinuousOn df (Set.uIcc 1 t) := by
    rw [Set.uIcc_of_le ht]
    refine ((continuousOn_id.sub continuousOn_const).div continuousOn_id fun x hx ↦ ?_).pow 2
    dsimp only [id]; linarith [hx.1]
  have hf_der : ∀ x ∈ Set.uIcc 1 t, HasDerivAt f (df x) x := fun x hx ↦ by
    rw [Set.uIcc_of_le ht] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1 := ((hasDerivAt_id x).sub (hasDerivAt_inv hx0)).sub
      ((Real.hasDerivAt_log hx0).const_mul 2)
    refine h1.congr_deriv ?_
    dsimp only [df]
    field_simp [hx0]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_der hdf_cont.intervalIntegrable
  have hnn : 0 ≤ ∫ x in (1 : ℝ)..t, df x :=
    intervalIntegral.integral_nonneg ht fun x _ ↦ sq_nonneg _
  have hf1 : f 1 = 0 := by simp [f]
  have hft : 0 ≤ f t := by linarith
  dsimp only [f] at hft
  have heq : t - t⁻¹ = (t ^ 2 - 1) / t := by field_simp [ht_pos.ne']
  linarith

private lemma four_var_log_bound_poly {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    8 * a * d ^ 2 * b * (c ^ 2 - a ^ 2) + 8 * a ^ 2 * d * c * (d ^ 2 - b ^ 2) ≤
      (a + b + c + d) ^ 2 * (d ^ 2 - a ^ 2) * b * c := by
  set d1 := b - a
  set d2 := c - b
  set d3 := d - c
  have hd1 : 0 ≤ d1 := sub_nonneg.mpr hab
  have hd2 : 0 ≤ d2 := sub_nonneg.mpr hbc
  have hd3 : 0 ≤ d3 := sub_nonneg.mpr hcd
  have hb_eq : b = a + d1 := by dsimp only [d1]; ring
  have hc_eq : c = a + d1 + d2 := by dsimp only [d1, d2]; ring
  have hd_eq : d = a + d1 + d2 + d3 := by dsimp only [d1, d2, d3]; ring
  let p0 :=
    d1 * d2 * d3 ^ 4 + 6 * d1 * d2 ^ 2 * d3 ^ 3 + 13 * d1 * d2 ^ 3 * d3 ^ 2 +
      12 * d1 * d2 ^ 4 * d3 + 4 * d1 * d2 ^ 5 + d1 ^ 2 * d3 ^ 4 +
      14 * d1 ^ 2 * d2 * d3 ^ 3 + 47 * d1 ^ 2 * d2 ^ 2 * d3 ^ 2 +
      58 * d1 ^ 2 * d2 ^ 3 * d3 + 24 * d1 ^ 2 * d2 ^ 4 + 8 * d1 ^ 3 * d3 ^ 3 +
      56 * d1 ^ 3 * d2 * d3 ^ 2 + 104 * d1 ^ 3 * d2 ^ 2 * d3 + 57 * d1 ^ 3 * d2 ^ 3 +
      22 * d1 ^ 4 * d3 ^ 2 + 82 * d1 ^ 4 * d2 * d3 + 67 * d1 ^ 4 * d2 ^ 2 + 24 * d1 ^ 5 * d3
  let p1 :=
    39 * d1 ^ 5 * d2 + 9 * d1 ^ 6 + a * d2 * d3 ^ 4 + 6 * a * d2 ^ 2 * d3 ^ 3 +
      13 * a * d2 ^ 3 * d3 ^ 2 + 12 * a * d2 ^ 4 * d3 + 4 * a * d2 ^ 5 +
      2 * a * d1 * d3 ^ 4 + 30 * a * d1 * d2 * d3 ^ 3 + 94 * a * d1 * d2 ^ 2 * d3 ^ 2 +
      110 * a * d1 * d2 ^ 3 * d3 + 44 * a * d1 * d2 ^ 4 + 26 * a * d1 ^ 2 * d3 ^ 3 +
      170 * a * d1 ^ 2 * d2 * d3 ^ 2 + 298 * a * d1 ^ 2 * d2 ^ 2 * d3 +
      157 * a * d1 ^ 2 * d2 ^ 3 + 90 * a * d1 ^ 3 * d3 ^ 2 + 318 * a * d1 ^ 3 * d2 * d3
  let p2 :=
    250 * a * d1 ^ 3 * d2 ^ 2 + 118 * a * d1 ^ 4 * d3 + 185 * a * d1 ^ 4 * d2 +
      52 * a * d1 ^ 5 + a ^ 2 * d3 ^ 4 + 8 * a ^ 2 * d2 * d3 ^ 3 +
      23 * a ^ 2 * d2 ^ 2 * d3 ^ 2 + 28 * a ^ 2 * d2 ^ 3 * d3 + 12 * a ^ 2 * d2 ^ 4 +
      20 * a ^ 2 * d1 * d3 ^ 3 + 124 * a ^ 2 * d1 * d2 * d3 ^ 2 +
      210 * a ^ 2 * d1 * d2 ^ 2 * d3 + 108 * a ^ 2 * d1 * d2 ^ 3 +
      114 * a ^ 2 * d1 ^ 2 * d3 ^ 2 + 392 * a ^ 2 * d1 ^ 2 * d2 * d3 +
      295 * a ^ 2 * d1 ^ 2 * d2 ^ 2 + 212 * a ^ 2 * d1 ^ 3 * d3 + 316 * a ^ 2 * d1 ^ 3 * d2
  let p3 :=
    117 * a ^ 2 * d1 ^ 4 + 2 * a ^ 3 * d3 ^ 3 + 10 * a ^ 3 * d2 * d3 ^ 2 +
      16 * a ^ 3 * d2 ^ 2 * d3 + 8 * a ^ 3 * d2 ^ 3 + 54 * a ^ 3 * d1 * d3 ^ 2 +
      172 * a ^ 3 * d1 * d2 * d3 + 112 * a ^ 3 * d1 * d2 ^ 2 + 182 * a ^ 3 * d1 ^ 2 * d3 +
      234 * a ^ 3 * d1 ^ 2 * d2 + 130 * a ^ 3 * d1 ^ 3 + 8 * a ^ 4 * d3 ^ 2 +
      16 * a ^ 4 * d2 * d3 + 80 * a ^ 4 * d1 * d3 + 64 * a ^ 4 * d1 * d2 +
      72 * a ^ 4 * d1 ^ 2 + 16 * a ^ 5 * d3 + 16 * a ^ 5 * d1
  have hp0 : 0 ≤ p0 := by dsimp only [p0]; positivity
  have hp1 : 0 ≤ p1 := by dsimp only [p1]; positivity
  have hp2 : 0 ≤ p2 := by dsimp only [p2]; positivity
  have hp3 : 0 ≤ p3 := by dsimp only [p3]; positivity
  have hid : (a + b + c + d) ^ 2 * (d ^ 2 - a ^ 2) * b * c -
      (8 * a * d ^ 2 * b * (c ^ 2 - a ^ 2) + 8 * a ^ 2 * d * c * (d ^ 2 - b ^ 2)) =
      p0 + p1 + p2 + p3 := by
    rw [hb_eq, hc_eq, hd_eq]
    dsimp only [p0, p1, p2, p3]
    ring
  linarith

private lemma four_var_sum_sq_le_mul_div {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤ (a + b + c + d) ^ 2 * (d ^ 2 / a ^ 2) := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  have hd : 0 < d := hc.trans_le hcd
  have h1 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) * d := by nlinarith
  have h2 : 4 * a ^ 2 ≤ (a + b + c + d) * d := by nlinarith
  have hmul : (4 * a ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤
      ((a + b + c + d) * d) * ((a + b + c + d) * d) :=
    mul_le_mul h2 h1 (by positivity) (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos ha 2)]
  nlinarith

private lemma log_plus_sum_inv_lt_denom_M₀ {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v) :
    4 * (Real.log ((v 0 * v 2) / (v 1 * v 3)) + R * P ^ 2 * ∑ i : Fin 4, (1 / v i)) <
      (∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 *
        ((vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1)) / vMin v) := by
  obtain ⟨hv10, hv12, hv32, hv30⟩ := hv
  have hvMin_eq : vMin v = min (v 1) (v 3) := by
    apply le_antisymm (le_min (vMin_le v 1) (vMin_le v 3))
    rw [vMin_def]
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · exact (min_le_left _ _).trans hv10
    · exact min_le_left _ _
    · exact (min_le_left _ _).trans hv12
    · exact min_le_right _ _
  have hvMax_eq : vMax v = max (v 0) (v 2) := by
    apply le_antisymm _ (max_le (le_vMax v 0) (le_vMax v 2))
    rw [vMax_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact hv10.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact hv32.trans (le_max_right _ _)
  let x : Fin 4 → ℝ := fun i ↦ 1 / Real.sqrt (v i)
  have hx_pos : ∀ i, 0 < x i := fun i ↦ div_pos one_pos (Real.sqrt_pos.mpr (hv_pos i))
  have hx_sq : ∀ i, x i ^ 2 = 1 / v i := fun i ↦ by
    dsimp only [x]; rw [div_pow, one_pow, Real.sq_sqrt (hv_pos i).le]
  set a := min (x 0) (x 2)
  set b := max (x 0) (x 2)
  set c := min (x 1) (x 3)
  set d := max (x 1) (x 3)
  have ha_pos : 0 < a := lt_min (hx_pos 0) (hx_pos 2)
  have hab : a ≤ b := min_le_max
  have hbc : b ≤ c := by
    have h01 : x 0 ≤ x 1 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv_pos 1)) (Real.sqrt_le_sqrt hv10)
    have h21 : x 2 ≤ x 1 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv_pos 1)) (Real.sqrt_le_sqrt hv12)
    have h03 : x 0 ≤ x 3 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv_pos 3)) (Real.sqrt_le_sqrt hv30)
    have h23 : x 2 ≤ x 3 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv_pos 3)) (Real.sqrt_le_sqrt hv32)
    exact max_le (le_min h01 h03) (le_min h21 h23)
  have hcd : c ≤ d := min_le_max
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hc_pos : 0 < c := hb_pos.trans_le hbc
  have hd_pos : 0 < d := hc_pos.trans_le hcd
  have hsum_x : ∑ i : Fin 4, x i = a + b + c + d := by
    rw [Fin.sum_univ_four]
    have h02 : a + b = x 0 + x 2 := min_add_max (x 0) (x 2)
    have h13 : c + d = x 1 + x 3 := min_add_max (x 1) (x 3)
    linarith
  have hsum_inv : ∑ i : Fin 4, (1 / v i) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [Fin.sum_univ_four, ← hx_sq 0, ← hx_sq 1, ← hx_sq 2, ← hx_sq 3]
    have h02 : a ^ 2 + b ^ 2 = x 0 ^ 2 + x 2 ^ 2 := by
      dsimp only [a, b]
      rcases le_total (x 0) (x 2) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    have h13 : c ^ 2 + d ^ 2 = x 1 ^ 2 + x 3 ^ 2 := by
      dsimp only [c, d]
      rcases le_total (x 1) (x 3) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    linarith
  have hvMax_inv : vMax v = 1 / a ^ 2 := by
    rw [hvMax_eq]
    rcases le_total (v 0) (v 2) with h | h
    · have hx20 : x 2 ≤ x 0 :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv_pos 0)) (Real.sqrt_le_sqrt h)
      have ha_eq : a = x 2 := min_eq_right hx20
      rw [max_eq_right h, ha_eq, hx_sq 2, one_div_one_div]
    · have hx02 : x 0 ≤ x 2 :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv_pos 2)) (Real.sqrt_le_sqrt h)
      have ha_eq : a = x 0 := min_eq_left hx02
      rw [max_eq_left h, ha_eq, hx_sq 0, one_div_one_div]
  have hvMin_inv : vMin v = 1 / d ^ 2 := by
    rw [hvMin_eq]
    rcases le_total (v 1) (v 3) with h | h
    · have hx31 : x 3 ≤ x 1 :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv_pos 1)) (Real.sqrt_le_sqrt h)
      have hd_eq : d = x 1 := max_eq_left hx31
      rw [min_eq_left h, hd_eq, hx_sq 1, one_div_one_div]
    · have hx13 : x 1 ≤ x 3 :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hv_pos 3)) (Real.sqrt_le_sqrt h)
      have hd_eq : d = x 3 := max_eq_right hx13
      rw [min_eq_right h, hd_eq, hx_sq 3, one_div_one_div]
  have hlog_le : 4 * Real.log ((v 0 * v 2) / (v 1 * v 3)) ≤
      (a + b + c + d) ^ 2 * ((d ^ 2 - a ^ 2) / (2 * a ^ 2 * d ^ 2)) := by
    have hab_mul : a * b = x 0 * x 2 := min_mul_max (x 0) (x 2)
    have hcd_mul : c * d = x 1 * x 3 := min_mul_max (x 1) (x 3)
    have hratio : (v 0 * v 2) / (v 1 * v 3) = ((c / a) * (d / b)) ^ 2 := by
      have h1 : (a * b) ^ 2 = (1 / v 0) * (1 / v 2) := by
        rw [hab_mul, mul_pow, hx_sq 0, hx_sq 2]
      have h2 : (c * d) ^ 2 = (1 / v 1) * (1 / v 3) := by
        rw [hcd_mul, mul_pow, hx_sq 1, hx_sq 3]
      have h3 : ((c / a) * (d / b)) ^ 2 = (c * d) ^ 2 / (a * b) ^ 2 := by
        field_simp [ha_pos.ne', hb_pos.ne']
      rw [h3, h1, h2]
      field_simp [(hv_pos 0).ne', (hv_pos 1).ne', (hv_pos 2).ne', (hv_pos 3).ne']
    have hca_ge : 1 ≤ c / a := (one_le_div ha_pos).mpr (hab.trans hbc)
    have hdb_ge : 1 ≤ d / b := (one_le_div hb_pos).mpr (hbc.trans hcd)
    have hca_pos : 0 < c / a := div_pos hc_pos ha_pos
    have hdb_pos : 0 < d / b := div_pos hd_pos hb_pos
    have hlog_eq : Real.log ((v 0 * v 2) / (v 1 * v 3)) =
        2 * Real.log (c / a) + 2 * Real.log (d / b) := by
      rw [hratio, Real.log_pow, Real.log_mul hca_pos.ne' hdb_pos.ne']
      ring
    have hl1 : 2 * Real.log (c / a) ≤ (c ^ 2 - a ^ 2) / (a * c) := by
      refine (two_mul_log_le_sq_sub_one_div hca_ge).trans_eq ?_
      field_simp [ha_pos.ne', hc_pos.ne']
    have hl2 : 2 * Real.log (d / b) ≤ (d ^ 2 - b ^ 2) / (b * d) := by
      refine (two_mul_log_le_sq_sub_one_div hdb_ge).trans_eq ?_
      field_simp [hb_pos.ne', hd_pos.ne']
    have hpoly := four_var_log_bound_poly ha_pos hab hbc hcd
    have hdiv : 4 * ((c ^ 2 - a ^ 2) / (a * c) + (d ^ 2 - b ^ 2) / (b * d)) ≤
        (a + b + c + d) ^ 2 * ((d ^ 2 - a ^ 2) / (2 * a ^ 2 * d ^ 2)) := by
      have hden_pos : 0 < 2 * a ^ 2 * d ^ 2 * b * c := by positivity
      have hlhs : 2 * a ^ 2 * d ^ 2 * b * c *
          (4 * ((c ^ 2 - a ^ 2) / (a * c) + (d ^ 2 - b ^ 2) / (b * d))) =
          8 * a * d ^ 2 * b * (c ^ 2 - a ^ 2) + 8 * a ^ 2 * d * c * (d ^ 2 - b ^ 2) := by
        field_simp [ha_pos.ne', hb_pos.ne', hc_pos.ne', hd_pos.ne']; ring
      have hrhs : 2 * a ^ 2 * d ^ 2 * b * c *
          ((a + b + c + d) ^ 2 * ((d ^ 2 - a ^ 2) / (2 * a ^ 2 * d ^ 2))) =
          (a + b + c + d) ^ 2 * (d ^ 2 - a ^ 2) * b * c := by
        field_simp [ha_pos.ne', hd_pos.ne']
      have hmul : (2 * a ^ 2 * d ^ 2 * b * c) *
          (4 * ((c ^ 2 - a ^ 2) / (a * c) + (d ^ 2 - b ^ 2) / (b * d))) ≤
          (2 * a ^ 2 * d ^ 2 * b * c) *
            ((a + b + c + d) ^ 2 * ((d ^ 2 - a ^ 2) / (2 * a ^ 2 * d ^ 2))) := by
        rw [hlhs, hrhs]; exact hpoly
      exact le_of_mul_le_mul_left hmul hden_pos
    rw [hlog_eq]
    linarith
  have hquad_le := four_var_sum_sq_le_mul_div ha_pos hab hbc hcd
  have hextra_pos : 0 < (a + b + c + d) ^ 2 * (d ^ 2 / a ^ 2) := by positivity
  have hrhs_eq : (∑ i : Fin 4, x i) ^ 2 *
      ((vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1)) / vMin v) =
      (a + b + c + d) ^ 2 * ((d ^ 2 - a ^ 2) / (2 * a ^ 2 * d ^ 2)) +
        R * P ^ 2 * ((a + b + c + d) ^ 2 * (d ^ 2 / a ^ 2)) +
        (a + b + c + d) ^ 2 * (d ^ 2 / a ^ 2) := by
    rw [hsum_x, hvMax_inv, hvMin_inv]
    field_simp [ha_pos.ne', hd_pos.ne']; ring
  change 4 * (Real.log ((v 0 * v 2) / (v 1 * v 3)) + R * P ^ 2 * ∑ i : Fin 4, (1 / v i)) <
    (∑ i : Fin 4, x i) ^ 2 *
      ((vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1)) / vMin v)
  rw [hsum_inv, hrhs_eq]
  have hRP2_le : 4 * (R * P ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) ≤
      R * P ^ 2 * ((a + b + c + d) ^ 2 * (d ^ 2 / a ^ 2)) := by
    rw [show 4 * (R * P ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) =
      R * P ^ 2 * (4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left hquad_le (by positivity)
  linarith

/-- Every real eigenvalue `μ` of `tmbOperatorReal v R P` admitting a nonzero eigenfunction in
`tmbNonnegCone` satisfies the strict lower bound `-M₀ v R P < μ` throughout the dissipative port
regime `IsNonStrictDissipative v`. -/
theorem strict_neg_M₀_lt_cone_eigenvalue {v : Fin 4 → ℝ} {R P μ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v)
    {u : (tmbOperatorReal v R P).domain}
    (hu_cone : (u : TMBRealSpace) ∈ tmbNonnegCone)
    (hu_ne : (u : TMBRealSpace) ≠ 0)
    (heig : tmbOperatorReal v R P u = μ • (u : TMBRealSpace)) :
    -M₀ v R P < μ := by
  have hμ_le : μ ≤ 0 := real_eigenvalue_le_zero hv_pos hR hv hu_ne heig
  rcases eq_or_lt_of_le hμ_le with rfl | hμ_neg
  · linarith [M₀_pos hv_pos hR hP]
  · obtain ⟨hμR, hCQ_pos, ⟨m, hm_pos, hm_le⟩⟩ :=
      cone_eigenfunction_strict_pos hv_pos hR hP hu_cone hu_ne heig
    have hμR_pos : 0 < μ + R := by linarith
    have hRP : 0 < R * P := mul_pos hR hP
    let uR : tmbDomainReal v := u
    let C := fun i ↦ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal (cPieceReal uR) i)
    let Q := fun i ↦ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
      (zonePieceReal (qPieceReal uR) i)
    obtain ⟨c_ext, q_ext, hc_eq, hq_eq, hc_der, hq_der⟩ :=
      eigenpair_classical_primitives hv_pos u heig
    have hc_cont : ∀ i, Continuous (c_ext i) :=
      fun i ↦ continuous_iff_continuousAt.mpr fun t ↦ (hc_der i t).continuousAt
    have hq_cont : ∀ i, Continuous (q_ext i) :=
      fun i ↦ continuous_iff_continuousAt.mpr fun t ↦ (hq_der i t).continuousAt
    let I_int : Fin 4 → ℝ := fun i ↦ ∫ x in zoneLeft i..zoneRight i, c_ext i x / q_ext i x
    let J_int : Fin 4 → ℝ := fun i ↦ ∫ x in zoneLeft i..zoneRight i, q_ext i x / c_ext i x
    have hcq_cont : ∀ i, ContinuousOn (fun x ↦ c_ext i x / q_ext i x)
        (Set.uIcc (zoneLeft i) (zoneRight i)) := fun i ↦ by
      rw [Set.uIcc_of_le (zoneLeft_lt_zoneRight i).le]
      refine (hc_cont i).continuousOn.div (hq_cont i).continuousOn fun x hx ↦ ?_
      rw [hq_eq i x hx]; exact (hCQ_pos i ⟨x, hx⟩).2.ne'
    have hqc_cont : ∀ i, ContinuousOn (fun x ↦ q_ext i x / c_ext i x)
        (Set.uIcc (zoneLeft i) (zoneRight i)) := fun i ↦ by
      rw [Set.uIcc_of_le (zoneLeft_lt_zoneRight i).le]
      refine (hq_cont i).continuousOn.div (hc_cont i).continuousOn fun x hx ↦ ?_
      rw [hc_eq i x hx]; exact (hCQ_pos i ⟨x, hx⟩).1.ne'
    have hlog_q_zone : ∀ i : Fin 4,
        Real.log (q_ext i (zoneRight i)) - Real.log (q_ext i (zoneLeft i)) =
          (μ + R) - R * P * I_int i := fun i ↦ by
      let f := fun x ↦ Real.log (q_ext i x)
      let df := fun x ↦ (μ + R) - R * P * (c_ext i x / q_ext i x)
      have hdf_cont : ContinuousOn df (Set.uIcc (zoneLeft i) (zoneRight i)) :=
        continuousOn_const.sub ((hcq_cont i).const_mul _)
      have hf_der : ∀ x ∈ Set.uIcc (zoneLeft i) (zoneRight i), HasDerivAt f (df x) x :=
        fun x hx ↦ by
          rw [Set.uIcc_of_le (zoneLeft_lt_zoneRight i).le] at hx
          have hqx_pos : 0 < q_ext i x := by rw [hq_eq i x hx]; exact (hCQ_pos i ⟨x, hx⟩).2
          refine ((hq_der i x).log hqx_pos.ne').congr_deriv ?_
          dsimp only [df]
          rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le hx, ← hc_eq i x hx, ← hq_eq i x hx]
          field_simp [hqx_pos.ne']; ring
      have hint := (intervalIntegral.integral_eq_sub_of_hasDerivAt hf_der
        hdf_cont.intervalIntegrable).symm
      rw [hint]
      dsimp only [df, I_int]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((hcq_cont i).const_mul _).intervalIntegrable,
        intervalIntegral.integral_const, zoneRight_sub_zoneLeft i, one_smul,
        intervalIntegral.integral_const_mul]
    have hsum_log_q : ∑ i : Fin 4,
        (Real.log (q_ext i (zoneRight i)) - Real.log (q_ext i (zoneLeft i))) = 0 := by
      have hmatch : ∀ i : Fin 4, q_ext i (zoneRight i) = q_ext (i + 1) (zoneLeft (i + 1)) :=
        fun i ↦ by
          rw [hq_eq i _ (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le),
            hq_eq (i + 1) _ (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i + 1)).le)]
          have hR1 : Q i ⟨zoneRight i, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ =
              qTraceRightReal v uR i := by
            rw [qTraceRightReal_def, traceRightReal_def, TauCeti.W1p.intervalTraceL_apply]
          have hL1 : Q (i + 1)
              ⟨zoneLeft (i + 1), Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i + 1)).le⟩ =
              qTraceLeftReal v uR (i + 1) := by
            rw [qTraceLeftReal_def, traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
          rw [hR1, hL1, qTraceRightReal_eq_succ v uR i]
      have h0 : Real.log (q_ext 0 (zoneRight 0)) = Real.log (q_ext 1 (zoneLeft 1)) :=
        congrArg Real.log (hmatch 0)
      have h1 : Real.log (q_ext 1 (zoneRight 1)) = Real.log (q_ext 2 (zoneLeft 2)) :=
        congrArg Real.log (hmatch 1)
      have h2 : Real.log (q_ext 2 (zoneRight 2)) = Real.log (q_ext 3 (zoneLeft 3)) :=
        congrArg Real.log (hmatch 2)
      have h3 : Real.log (q_ext 3 (zoneRight 3)) = Real.log (q_ext 0 (zoneLeft 0)) :=
        congrArg Real.log (hmatch 3)
      rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
    have heq_I : 4 * (μ + R) = R * P * ∑ i : Fin 4, I_int i := by
      have h0 := hsum_log_q
      simp only [hlog_q_zone, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum] at h0
      linarith
    have hlog_c_zone : ∀ i : Fin 4,
        Real.log (c_ext i (zoneRight i)) - Real.log (c_ext i (zoneLeft i)) =
          -(μ + R * P ^ 2) * (1 / v i) + R * P * ((1 / v i) * J_int i) := fun i ↦ by
      let f := fun x ↦ Real.log (c_ext i x)
      let df := fun x ↦ -(μ + R * P ^ 2) / v i + (R * P / v i) * (q_ext i x / c_ext i x)
      have hdf_cont : ContinuousOn df (Set.uIcc (zoneLeft i) (zoneRight i)) :=
        continuousOn_const.add ((hqc_cont i).const_mul _)
      have hf_der : ∀ x ∈ Set.uIcc (zoneLeft i) (zoneRight i), HasDerivAt f (df x) x :=
        fun x hx ↦ by
          rw [Set.uIcc_of_le (zoneLeft_lt_zoneRight i).le] at hx
          have hcx_pos : 0 < c_ext i x := by rw [hc_eq i x hx]; exact (hCQ_pos i ⟨x, hx⟩).1
          refine ((hc_der i x).log hcx_pos.ne').congr_deriv ?_
          dsimp only [df]
          rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le hx, ← hc_eq i x hx, ← hq_eq i x hx]
          field_simp [hcx_pos.ne', (hv_pos i).ne']
      have hint := (intervalIntegral.integral_eq_sub_of_hasDerivAt hf_der
        hdf_cont.intervalIntegrable).symm
      rw [hint]
      dsimp only [df, J_int]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hqc_cont i).const_mul _).intervalIntegrable,
        intervalIntegral.integral_const, zoneRight_sub_zoneLeft i, one_smul,
        intervalIntegral.integral_const_mul]
      ring
    have hsum_log_c : ∑ i : Fin 4,
        (Real.log (c_ext i (zoneRight i)) - Real.log (c_ext i (zoneLeft i))) =
        Real.log ((v 0 * v 2) / (v 1 * v 3)) := by
      have htrL : ∀ k : Fin 4, c_ext k (zoneLeft k) = cTraceLeftReal v uR k := fun k ↦ by
        rw [hc_eq k _ (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight k).le),
          cTraceLeftReal_def, traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
      have htrR : ∀ k : Fin 4, c_ext k (zoneRight k) = cTraceRightReal v uR k := fun k ↦ by
        rw [hc_eq k _ (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight k).le),
          cTraceRightReal_def, traceRightReal_def, TauCeti.W1p.intervalTraceL_apply]
      have hL_pos : ∀ k : Fin 4, 0 < cTraceLeftReal v uR k := fun k ↦ by
        rw [← htrL k, hc_eq k _ (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight k).le)]
        exact (hCQ_pos k _).1
      have hR_pos : ∀ k : Fin 4, 0 < cTraceRightReal v uR k := fun k ↦ by
        rw [← htrR k, hc_eq k _ (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight k).le)]
        exact (hCQ_pos k _).1
      have h30 : Real.log (cTraceRightReal v uR 3) - Real.log (cTraceLeftReal v uR 0) =
          Real.log (v 0) - Real.log (v 3) := by
        have hbal := v_zero_mul_cTraceLeftReal_zero v uR
        have h1 := congrArg Real.log hbal
        rw [Real.log_mul (hv_pos 0).ne' (hL_pos 0).ne',
          Real.log_mul (hv_pos 3).ne' (hR_pos 3).ne'] at h1
        linarith
      have h12 : Real.log (cTraceRightReal v uR 1) - Real.log (cTraceLeftReal v uR 2) =
          Real.log (v 2) - Real.log (v 1) := by
        have hbal := v_two_mul_cTraceLeftReal_two v uR
        have h1 := congrArg Real.log hbal
        rw [Real.log_mul (hv_pos 2).ne' (hL_pos 2).ne',
          Real.log_mul (hv_pos 1).ne' (hR_pos 1).ne'] at h1
        linarith
      rw [Fin.sum_univ_four]
      simp only [htrL, htrR, cTraceRightReal_zero_eq v uR, cTraceRightReal_two_eq v uR]
      rw [Real.log_div (mul_pos (hv_pos 0) (hv_pos 2)).ne' (mul_pos (hv_pos 1) (hv_pos 3)).ne',
        Real.log_mul (hv_pos 0).ne' (hv_pos 2).ne',
        Real.log_mul (hv_pos 1).ne' (hv_pos 3).ne']
      linarith
    have heq_J : Real.log ((v 0 * v 2) / (v 1 * v 3)) +
        (μ + R * P ^ 2) * ∑ i : Fin 4, (1 / v i) =
        R * P * ∑ i : Fin 4, (1 / v i) * J_int i := by
      have h0 := hsum_log_c
      simp only [hlog_c_zone, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
      linarith
    have hI_pos : ∀ i : Fin 4, 0 < I_int i := fun i ↦ by
      obtain ⟨qm_max, hqm_max_pos, hqm_max⟩ : ∃ qm_max > 0,
          ∀ y : Set.Icc (zoneLeft i) (zoneRight i), Q i y ≤ qm_max := by
        have : Nonempty (Set.Icc (zoneLeft i) (zoneRight i)) :=
          ⟨⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩⟩
        obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          (Q i).continuous.continuousOn
        exact ⟨Q i y, (hCQ_pos i y).2, fun z ↦ hy (Set.mem_univ z)⟩
      have hlb : 0 < m / qm_max := div_pos hm_pos hqm_max_pos
      have hge : ∫ _x in zoneLeft i..zoneRight i, (m / qm_max) ≤ I_int i := by
        refine intervalIntegral.integral_mono_on (zoneLeft_lt_zoneRight i).le
          intervalIntegrable_const (hcq_cont i).intervalIntegrable fun x hx ↦ ?_
        rw [hc_eq i x hx, hq_eq i x hx, div_le_div_iff₀ hqm_max_pos (hCQ_pos i ⟨x, hx⟩).2]
        exact mul_le_mul (hm_le i ⟨x, hx⟩).1 (hqm_max ⟨x, hx⟩) (hCQ_pos i ⟨x, hx⟩).2.le
          (hm_pos.le.trans (hm_le i ⟨x, hx⟩).1)
      rw [intervalIntegral.integral_const, zoneRight_sub_zoneLeft i, one_smul] at hge
      exact hlb.trans_le hge
    have hIJ_ge_one : ∀ i : Fin 4, 1 ≤ I_int i * J_int i := fun i ↦ by
      have hI0 := (hI_pos i).ne'
      have hint_ge : ∫ _x in zoneLeft i..zoneRight i, (2 : ℝ) ≤
          ∫ x in zoneLeft i..zoneRight i,
            ((c_ext i x / q_ext i x) / I_int i + I_int i * (q_ext i x / c_ext i x)) := by
        refine intervalIntegral.integral_mono_on (zoneLeft_lt_zoneRight i).le
          intervalIntegrable_const
          (((hcq_cont i).div_const _).add ((hqc_cont i).const_mul _)).intervalIntegrable
          fun x hx ↦ ?_
        have hcx_pos : 0 < c_ext i x := by rw [hc_eq i x hx]; exact (hCQ_pos i ⟨x, hx⟩).1
        have hqx_pos : 0 < q_ext i x := by rw [hq_eq i x hx]; exact (hCQ_pos i ⟨x, hx⟩).2
        set r := (c_ext i x / q_ext i x) / I_int i
        have hr_pos : 0 < r := div_pos (div_pos hcx_pos hqx_pos) (hI_pos i)
        have hprod : r * (I_int i * (q_ext i x / c_ext i x)) = 1 := by
          dsimp only [r]; field_simp [hcx_pos.ne', hqx_pos.ne', hI0]
        have hrw : r + I_int i * (q_ext i x / c_ext i x) - 2 = (r - 1) ^ 2 / r := by
          have halg : ∀ a b : ℝ, a ≠ 0 → a * b = 1 → a + b - 2 = (a - 1) ^ 2 / a :=
            fun a b ha hab ↦ by rw [eq_div_iff ha]; linear_combination hab
          exact halg r (I_int i * (q_ext i x / c_ext i x)) hr_pos.ne' hprod
        linarith [div_nonneg (sq_nonneg (r - 1)) hr_pos.le]
      rw [intervalIntegral.integral_const, zoneRight_sub_zoneLeft i, one_smul,
        intervalIntegral.integral_add ((hcq_cont i).div_const _).intervalIntegrable
          ((hqc_cont i).const_mul _).intervalIntegrable,
        intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hint_ge
      change 2 ≤ I_int i / I_int i + I_int i * J_int i at hint_ge
      rw [div_self hI0] at hint_ge
      linarith
    have hcs_sum : (∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 ≤
        (∑ i : Fin 4, I_int i) * (∑ i : Fin 4, (1 / v i) * J_int i) := by
      have hstep1 : ∑ i : Fin 4, (1 / (v i * I_int i)) ≤
          ∑ i : Fin 4, (1 / v i) * J_int i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : (I_int i)⁻¹ ≤ J_int i :=
          (inv_le_iff_one_le_mul₀' (hI_pos i)).mpr (hIJ_ge_one i)
        rw [show 1 / (v i * I_int i) = (1 / v i) * (I_int i)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left h1 (div_pos one_pos (hv_pos i)).le
      set S1 := ∑ i : Fin 4, I_int i
      set S2 := ∑ i : Fin 4, (1 / (v i * I_int i))
      have hS1_pos : 0 < S1 := Finset.sum_pos (fun i _ ↦ hI_pos i) Finset.univ_nonempty
      have hS2_pos : 0 < S2 := Finset.sum_pos
        (fun i _ ↦ div_pos one_pos (mul_pos (hv_pos i) (hI_pos i))) Finset.univ_nonempty
      set γ := Real.sqrt (S1 / S2)
      have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos hS1_pos hS2_pos)
      have hγ_sq : γ ^ 2 = S1 / S2 := Real.sq_sqrt (div_pos hS1_pos hS2_pos).le
      have hterm : ∀ i : Fin 4,
          2 * (1 / Real.sqrt (v i)) ≤ I_int i / γ + γ * (1 / (v i * I_int i)) := fun i ↦ by
        have hsv : 0 < Real.sqrt (v i) := Real.sqrt_pos.mpr (hv_pos i)
        have hd : 0 < γ * v i * I_int i := mul_pos (mul_pos hγ_pos (hv_pos i)) (hI_pos i)
        have hid : I_int i / γ + γ * (1 / (v i * I_int i)) - 2 * (1 / Real.sqrt (v i)) =
            (Real.sqrt (v i) * I_int i - γ) ^ 2 / (γ * v i * I_int i) := by
          generalize hs : Real.sqrt (v i) = s at hsv ⊢
          have hsv2 : v i = s ^ 2 := by rw [← hs, Real.sq_sqrt (hv_pos i).le]
          field_simp [hγ_pos.ne', (hv_pos i).ne', (hI_pos i).ne', hsv.ne']
          rw [hsv2]; ring
        linarith [div_nonneg (sq_nonneg (Real.sqrt (v i) * I_int i - γ)) hd.le]
      have hsum_amgm : 2 * ∑ i : Fin 4, (1 / Real.sqrt (v i)) ≤ S1 / γ + γ * S2 := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin 4, 2 * (1 / Real.sqrt (v i))
            ≤ ∑ i : Fin 4, (I_int i / γ + γ * (1 / (v i * I_int i))) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = S1 / γ + γ * S2 := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      have hprod_γ : (S1 / γ + γ * S2) ^ 2 = 4 * (S1 * S2) := by
        have h1 : (S1 / γ + γ * S2) ^ 2 * γ ^ 2 = (S1 + γ ^ 2 * S2) ^ 2 := by
          field_simp [hγ_pos.ne']
        have h2 : (S1 + γ ^ 2 * S2) ^ 2 = 4 * S1 ^ 2 := by
          rw [hγ_sq, div_mul_cancel₀ _ hS2_pos.ne']; ring
        have h3 : 4 * (S1 * S2) * γ ^ 2 = 4 * S1 ^ 2 := by
          rw [hγ_sq]; field_simp [hS2_pos.ne']
        nlinarith [pow_pos hγ_pos 2]
      have hsq_le : 4 * (∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 ≤ 4 * (S1 * S2) := by
        have h0 : 0 ≤ 2 * ∑ i : Fin 4, (1 / Real.sqrt (v i)) :=
          mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ by positivity)
        have hpow := pow_le_pow_left₀ h0 hsum_amgm 2
        rw [hprod_γ] at hpow
        linarith
      exact (by linarith : (∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 ≤ S1 * S2).trans
        (mul_le_mul_of_nonneg_left hstep1 hS1_pos.le)
    have hprod_strict :
        R ^ 2 * P ^ 2 * (∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 <
          4 * (μ + R) * (Real.log ((v 0 * v 2) / (v 1 * v 3)) +
            R * P ^ 2 * ∑ i : Fin 4, (1 / v i)) := by
      have hsum_inv_pos : 0 < ∑ i : Fin 4, (1 / v i) :=
        Finset.sum_pos (fun i _ ↦ div_pos one_pos (hv_pos i)) Finset.univ_nonempty
      have hstrict_J : R * P * ∑ i : Fin 4, (1 / v i) * J_int i <
          Real.log ((v 0 * v 2) / (v 1 * v 3)) + R * P ^ 2 * ∑ i : Fin 4, (1 / v i) := by
        rw [← heq_J]; nlinarith
      calc R ^ 2 * P ^ 2 * (∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2
          ≤ R ^ 2 * P ^ 2 * ((∑ i : Fin 4, I_int i) * (∑ i : Fin 4, (1 / v i) * J_int i)) :=
            mul_le_mul_of_nonneg_left hcs_sum (by positivity)
        _ = (R * P * ∑ i : Fin 4, I_int i) * (R * P * ∑ i : Fin 4, (1 / v i) * J_int i) := by ring
        _ = 4 * (μ + R) * (R * P * ∑ i : Fin 4, (1 / v i) * J_int i) := by rw [← heq_I]
        _ < 4 * (μ + R) * (Real.log ((v 0 * v 2) / (v 1 * v 3)) +
              R * P ^ 2 * ∑ i : Fin 4, (1 / v i)) :=
            mul_lt_mul_of_pos_left hstrict_J (by linarith)
    have hlog_lt := log_plus_sum_inv_lt_denom_M₀ hv_pos hR hP hv
    set D₀ := vMin v * ((vMax v - vMin v) / 2) + vMax v * (R * P ^ 2 + 1)
    have hD₀_pos : 0 < D₀ := denom_M₀_pos hv_pos hR hP
    have hvMin_pos : 0 < vMin v := vMin_pos hv_pos
    have hsum_sqrt_pos : 0 < (∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 :=
      pow_pos (Finset.sum_pos (fun i _ ↦ div_pos one_pos (Real.sqrt_pos.mpr (hv_pos i)))
        Finset.univ_nonempty) 2
    have hcomb : R ^ 2 * P ^ 2 * (∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 <
        (μ + R) * ((∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 * (D₀ / vMin v)) := by
      have h1 : (μ + R) * (4 * (Real.log ((v 0 * v 2) / (v 1 * v 3)) +
          R * P ^ 2 * ∑ i : Fin 4, (1 / v i))) <
          (μ + R) * ((∑ i : Fin 4, (1 / Real.sqrt (v i))) ^ 2 * (D₀ / vMin v)) :=
        mul_lt_mul_of_pos_left hlog_lt hμR_pos
      linarith
    have hdiv_lt : R ^ 2 * P ^ 2 < (μ + R) * (D₀ / vMin v) :=
      lt_of_mul_lt_mul_of_nonneg_left
        (by simpa [mul_comm, mul_left_comm, mul_assoc] using hcomb) hsum_sqrt_pos.le
    rw [M₀_def]
    have hgoal : R ^ 2 * P ^ 2 * vMin v / D₀ < μ + R := by
      have h1 : R ^ 2 * P ^ 2 * vMin v < (μ + R) * D₀ := by
        have h2 : (μ + R) * (D₀ / vMin v) * vMin v = (μ + R) * D₀ := by
          field_simp [hvMin_pos.ne']
        linarith [mul_lt_mul_of_pos_right hdiv_lt hvMin_pos]
      exact (div_lt_iff₀ hD₀_pos).mpr h1
    linarith

/-! ### 2. Krein–Rutman Eigenpair, Resolvent Radius Formula, Lemma 4.4, and Dominance -/

private lemma eigenvalue_of_resolvent_eigenvalue {v : Fin 4 → ℝ} {R P s r : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (hs : 0 < s) (hr : 0 < r) {y : TMBRealSpace} (hy_cone : y ∈ tmbNonnegCone) (hy_ne : y ≠ 0)
    (heig : LinearPMap.resolvent (tmbOperatorReal v R P) s y = r • y) :
    ∃ u : (tmbOperatorReal v R P).domain,
      (u : TMBRealSpace) ∈ tmbNonnegCone ∧ (u : TMBRealSpace) ≠ 0 ∧
      tmbOperatorReal v R P u = (s - r⁻¹) • (u : TMBRealSpace) := by
  have hmem := mem_resolventSet_tmbOperatorReal (P := P) hv_pos hR hv hs
  let u : (tmbOperatorReal v R P).domain :=
    ⟨LinearPMap.resolvent (tmbOperatorReal v R P) s y, LinearPMap.resolvent_mem_domain hmem y⟩
  have hu_eq : (u : TMBRealSpace) = r • y := heig
  have hu_cone : (u : TMBRealSpace) ∈ tmbNonnegCone :=
    hu_eq ▸ isTotalCone_tmbNonnegCone.isProperConvexCone.smul_mem hr.le hy_cone
  have hu_ne : (u : TMBRealSpace) ≠ 0 := by
    rw [hu_eq]; exact smul_ne_zero hr.ne' hy_ne
  have hsol : s • (u : TMBRealSpace) - tmbOperatorReal v R P u = y :=
    LinearPMap.smul_sub_apply_resolvent hmem y
  have hy_u : y = r⁻¹ • (u : TMBRealSpace) := by
    rw [hu_eq, inv_smul_smul₀ hr.ne']
  refine ⟨u, hu_cone, hu_ne, ?_⟩
  rw [hy_u] at hsol
  rw [sub_smul, ← hsol]; abel

private lemma inv_sub_le_gelfandRadius_resolvent_of_real_eigenvalue {v : Fin 4 → ℝ} {R P s μ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (hs : 0 < s) {u : (tmbOperatorReal v R P).domain}
    (hu_ne : (u : TMBRealSpace) ≠ 0)
    (heig : tmbOperatorReal v R P u = μ • (u : TMBRealSpace)) :
    0 < s - μ ∧
      (s - μ)⁻¹ ≤ gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s) := by
  have hμ_le : μ ≤ 0 := real_eigenvalue_le_zero hv_pos hR hv hu_ne heig
  have hsm_pos : 0 < s - μ := by linarith
  let Rs := LinearPMap.resolvent (tmbOperatorReal v R P) s
  have hRs_u : Rs ((s - μ) • (u : TMBRealSpace)) = (u : TMBRealSpace) := by
    rw [sub_smul, ← heig]
    exact resolvent_smul_sub_tmbOperatorReal hv_pos hR hv hs u
  have hRs_eig : Rs (u : TMBRealSpace) = (s - μ)⁻¹ • (u : TMBRealSpace) := by
    rw [map_smul] at hRs_u
    exact (inv_smul_smul₀ hsm_pos.ne' (Rs (u : TMBRealSpace))).symm.trans
      (congrArg ((s - μ)⁻¹ • ·) hRs_u)
  have hneC : TauCeti.Complexification.ofReal (u : TMBRealSpace) ≠ 0 := fun h0 ↦
    hu_ne (by simpa using congrArg TauCeti.Complexification.re h0)
  have heigC : Rs.complexify (TauCeti.Complexification.ofReal (u : TMBRealSpace)) =
      (((s - μ)⁻¹ : ℝ) : ℂ) • TauCeti.Complexification.ofReal (u : TMBRealSpace) := by
    rw [ContinuousLinearMap.complexify_ofReal, hRs_eig]
    apply TauCeti.Complexification.ext
    · simp only [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
        TauCeti.Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_smul, sub_zero]
    · simp only [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
        TauCeti.Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_smul, smul_zero, add_zero]
  have hbd := ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hneC heigC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsm_pos)] at hbd
  exact ⟨hsm_pos, hbd⟩

private lemma complex_eigenvalue_resolvent_bound {v : Fin 4 → ℝ} {R P s : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    (hs : 0 < s) {lam : ℂ} {w : (tmbOperatorComplex v R P).domain}
    (hw_ne : (w : TMBComplexSpace) ≠ 0)
    (heig : tmbOperatorComplex v R P w = lam • (w : TMBComplexSpace)) :
    (s : ℂ) - lam ≠ 0 ∧
      ‖((s : ℂ) - lam)⁻¹‖ ≤ gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s) := by
  let z : TauCeti.Complexification TMBRealSpace :=
    (tmbComplexifyEquiv.symm (w : TMBComplexSpace)).ofLp
  have hz_ne : z ≠ 0 := fun h0 ↦ hw_ne <| by
    have h1 : tmbComplexifyEquiv.symm (w : TMBComplexSpace) = 0 := WithLp.ofLp_injective 2 h0
    exact tmbComplexifyEquiv.symm.injective (h1.trans (map_zero _).symm)
  have hw_dom : (w : TMBComplexSpace) ∈ tmbDomainComplex v := by
    rw [← tmbOperatorComplex_domain v R P]; exact w.2
  obtain ⟨hre_dom, him_dom⟩ := (mem_tmbDomainComplex_iff_re_im v (w : TMBComplexSpace)).mp hw_dom
  let uRe : (tmbOperatorReal v R P).domain := ⟨z.re, hre_dom⟩
  let uIm : (tmbOperatorReal v R P).domain := ⟨z.im, him_dom⟩
  let uReR : tmbDomainReal v := uRe
  let uImR : tmbDomainReal v := uIm
  let wReD : (tmbOperatorComplex v R P).domain := ofRealDomain v uReR
  let wImD : (tmbOperatorComplex v R P).domain := ofRealDomain v uImR
  have hw_decomp : w = wReD + Complex.I • wImD :=
    Subtype.ext (tmbComplexifyEquiv.right_inv (w : TMBComplexSpace)).symm
  have hAw : tmbOperatorComplex v R P w =
      tmbComplexifyEquiv
        (WithLp.toLp 2 ⟨tmbOperatorReal v R P uRe, tmbOperatorReal v R P uIm⟩) := by
    rw [hw_decomp, LinearPMap.map_add, LinearPMap.map_smul]
    change tmbOperatorComplex v R P (ofRealDomain v uRe) +
      Complex.I • tmbOperatorComplex v R P (ofRealDomain v uIm) = _
    rw [tmbOperatorComplex_ofRealDomain, tmbOperatorComplex_ofRealDomain,
      ← tmbComplexifyEquiv.map_smul, ← tmbComplexifyEquiv.map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext <;>
      simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
  have hAz : (⟨tmbOperatorReal v R P uRe, tmbOperatorReal v R P uIm⟩ :
      TauCeti.Complexification TMBRealSpace) = lam • z := by
    have h1 := congrArg (fun x ↦ (tmbComplexifyEquiv.symm x).ofLp) (hAw.symm.trans heig)
    rw [tmbComplexifyEquiv.symm_apply_apply, map_smul] at h1
    exact h1
  have hAz_re : tmbOperatorReal v R P uRe = lam.re • z.re - lam.im • z.im :=
    congrArg TauCeti.Complexification.re hAz
  have hAz_im : tmbOperatorReal v R P uIm = lam.im • z.re + lam.re • z.im :=
    congrArg TauCeti.Complexification.im hAz
  let Rs := LinearPMap.resolvent (tmbOperatorReal v R P) s
  have hRs_z : Rs.complexify (((s : ℂ) - lam) • z) = z := by
    apply TauCeti.Complexification.ext
    · rw [ContinuousLinearMap.complexify_apply_re]
      have hrew : (((s : ℂ) - lam) • z).re =
          s • (uRe : TMBRealSpace) - tmbOperatorReal v R P uRe := by
        dsimp only [uRe]
        rw [hAz_re, TauCeti.Complexification.smul_re, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_sub, sub_smul, neg_smul]
        abel
      rw [hrew]
      exact resolvent_smul_sub_tmbOperatorReal hv_pos hR hv hs uRe
    · rw [ContinuousLinearMap.complexify_apply_im]
      have hrew : (((s : ℂ) - lam) • z).im =
          s • (uIm : TMBRealSpace) - tmbOperatorReal v R P uIm := by
        dsimp only [uIm]
        rw [hAz_im, TauCeti.Complexification.smul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_sub, sub_smul, neg_smul]
        abel
      rw [hrew]
      exact resolvent_smul_sub_tmbOperatorReal hv_pos hR hv hs uIm
  have hslam_ne : (s : ℂ) - lam ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, map_zero] at hRs_z
    exact hz_ne hRs_z.symm
  have hRs_eig : Rs.complexify z = ((s : ℂ) - lam)⁻¹ • z := by
    rw [map_smul] at hRs_z
    exact (inv_smul_smul₀ hslam_ne (Rs.complexify z)).symm.trans
      (congrArg (((s : ℂ) - lam)⁻¹ • ·) hRs_z)
  exact ⟨hslam_ne, ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hz_ne hRs_eig⟩

/-- **Lemma 4.4 (`\label{lem:specrad}`)** in strict form: for every `Qp > Q₀ v R P`,
`0 < εp v R P Qp < (1 + M₀ v R P)⁻¹ < gelfandRadius ((I - A)⁻¹)` and `-R < -Mp v R P Qp < -M₀`
throughout the dissipative port regime `IsNonStrictDissipative v`. -/
theorem εp_lt_gelfandRadius_resolvent_one {v : Fin 4 → ℝ} {R P Qp : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v)
    (hQp : Q₀ v R P < Qp) :
    0 < εp v R P Qp ∧
      εp v R P Qp < (1 + M₀ v R P)⁻¹ ∧
      (1 + M₀ v R P)⁻¹ < gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) 1) ∧
      -R < -Mp v R P Qp ∧ -Mp v R P Qp < -M₀ v R P := by
  have hQ0_pos : 0 < Q₀ v R P := Q₀_pos hv_pos hR hP
  have hQp_pos : 0 < Qp := hQ0_pos.trans hQp
  have hvMin_pos : 0 < vMin v := vMin_pos hv_pos
  have hRPv_pos : 0 < R * P * vMin v := mul_pos (mul_pos hR hP) hvMin_pos
  have hden0 : R * P * vMin v < (R + 1) * Q₀ v R P := R_mul_P_mul_vMin_lt_succ_R_mul_Q₀ hv_pos hR hP
  have hdenp : 0 < (R + 1) * Qp - R * P * vMin v := by
    have : (R + 1) * Q₀ v R P < (R + 1) * Qp := mul_lt_mul_of_pos_left hQp (by linarith)
    linarith
  have hMp_gt : M₀ v R P < Mp v R P Qp := by
    rw [M₀_eq_sub_div_Q₀ hv_pos hR hP, Mp_def]
    have : R * P * vMin v / Qp < R * P * vMin v / Q₀ v R P :=
      div_lt_div_of_pos_left hRPv_pos hQ0_pos hQp
    linarith
  have hMp_lt_R : Mp v R P Qp < R := by
    rw [Mp_def, sub_lt_self_iff]; exact div_pos hRPv_pos hQp_pos
  have hεp_eq : εp v R P Qp = (1 + Mp v R P Qp)⁻¹ := by
    rw [εp_def, Mp_def, inv_eq_one_div]
    field_simp [hQp_pos.ne', hdenp.ne']
    ring
  have h1M0_pos : 0 < 1 + M₀ v R P := by linarith [M₀_pos hv_pos hR hP]
  have hεp_pos : 0 < εp v R P Qp := by rw [εp_def]; exact div_pos hQp_pos hdenp
  have hεp_lt : εp v R P Qp < (1 + M₀ v R P)⁻¹ := by
    rw [hεp_eq]
    exact inv_strictAnti₀ h1M0_pos (by linarith)
  let R1 := LinearPMap.resolvent (tmbOperatorReal v R P) 1
  have hr1_pos := gelfandRadius_resolvent_one_pos hv_pos hR hP hv
  obtain ⟨y, hy_cone, hy_ne, hy_eig⟩ :=
    ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius isTotalCone_tmbNonnegCone
      (isCompactOperator_resolvent_tmbOperatorReal hv_pos hR hv zero_lt_one)
      (mapsTo_resolvent_tmbNonnegCone hv_pos hR hP hv zero_lt_one) hr1_pos
  obtain ⟨u, hu_cone, hu_ne, hu_eig⟩ :=
    eigenvalue_of_resolvent_eigenvalue hv_pos hR hv zero_lt_one hr1_pos hy_cone hy_ne hy_eig
  have hμ_gt : -M₀ v R P < 1 - (gelfandRadius R1)⁻¹ :=
    strict_neg_M₀_lt_cone_eigenvalue hv_pos hR hP hv hu_cone hu_ne hu_eig
  have hinv_lt : (gelfandRadius R1)⁻¹ < 1 + M₀ v R P := by linarith
  have hM0_lt_gr : (1 + M₀ v R P)⁻¹ < gelfandRadius R1 :=
    (inv_lt_comm₀ hr1_pos h1M0_pos).mp hinv_lt
  exact ⟨hεp_pos, hεp_lt, hM0_lt_gr, by linarith, by linarith⟩

/-- **Lemma 4.4 (`\label{lem:specrad}`)**: for every `Qp > Q₀ v R P`,
`εp v R P Qp ≤ gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) 1)` in the dissipative
port regime `IsNonStrictDissipative v`. -/
theorem εp_le_gelfandRadius_resolvent_one {v : Fin 4 → ℝ} {R P Qp : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v)
    (hQp : Q₀ v R P < Qp) :
    εp v R P Qp ≤ gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) 1) := by
  obtain ⟨_, h1, h2, _, _⟩ := εp_lt_gelfandRadius_resolvent_one hv_pos hR hP hv hQp
  exact (h1.trans h2).le

/-- **Dominant real eigenpair and spectral dominance in the general non-strict dissipative regime**:
for any `v_i > 0`, `R > 0`, `P > 0`, and `IsNonStrictDissipative v`, there exists a largest real
eigenvalue `λ₀` of `tmbOperatorReal v R P` satisfying `-R < -M₀ v R P < λ₀ ≤ 0`, exact resolvent
spectral radius `gelfandRadius ((s I - A)⁻¹) = (s - λ₀)⁻¹` for every `s > 0`, complex spectral
dominance `Re(λ) ≤ λ₀` over all eigenvalues of `tmbOperatorComplex v R P`, and a strictly positive
eigenfunction `u₀` on all four closed zones. -/
theorem exists_dominant_eigenpair_nonStrict {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hv : IsNonStrictDissipative v) :
    ∃ (lam₀ : ℝ) (u₀ : (tmbOperatorReal v R P).domain),
      IsGreatest
        {μ : ℝ | ∃ u : (tmbOperatorReal v R P).domain,
          (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = μ • (u : TMBRealSpace)} lam₀ ∧
      IsGreatest {μ : ℝ | charDeltaReal v R P μ = 0} lam₀ ∧
      -R < -M₀ v R P ∧ -M₀ v R P < lam₀ ∧ lam₀ ≤ 0 ∧
      (∀ s : ℝ, 0 < s →
        gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s) = (s - lam₀)⁻¹) ∧
      (∀ lam : ℂ,
        (∃ w : (tmbOperatorComplex v R P).domain,
          (w : TMBComplexSpace) ≠ 0 ∧ tmbOperatorComplex v R P w = lam • (w : TMBComplexSpace)) →
        lam.re ≤ lam₀) ∧
      (u₀ : TMBRealSpace) ∈ tmbNonnegCone ∧
      (u₀ : TMBRealSpace) ≠ 0 ∧
      tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace) ∧
      (let uR : tmbDomainReal v := u₀
       ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
         0 < TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (cPieceReal uR) i) y ∧
         0 < TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (qPieceReal uR) i) y) ∧
      (let uR : tmbDomainReal v := u₀
       ∃ m > 0, ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
         m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (cPieceReal uR) i) y ∧
         m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (qPieceReal uR) i) y) := by
  let R1 := LinearPMap.resolvent (tmbOperatorReal v R P) 1
  have hr1_pos := gelfandRadius_resolvent_one_pos hv_pos hR hP hv
  obtain ⟨y₁, hy₁_cone, hy₁_ne, hy₁_eig⟩ :=
    ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius isTotalCone_tmbNonnegCone
      (isCompactOperator_resolvent_tmbOperatorReal hv_pos hR hv zero_lt_one)
      (mapsTo_resolvent_tmbNonnegCone hv_pos hR hP hv zero_lt_one) hr1_pos
  obtain ⟨u₁, hu₁_cone, hu₁_ne, hu₁_eig⟩ :=
    eigenvalue_of_resolvent_eigenvalue hv_pos hR hv zero_lt_one hr1_pos hy₁_cone hy₁_ne hy₁_eig
  set μ₁ := 1 - (gelfandRadius R1)⁻¹
  have hμ₁_zero : charDeltaReal v R P μ₁ = 0 :=
    (hasRealEigenvalue_iff_charDeltaReal_eq_zero hv_pos R P μ₁).mp ⟨u₁, hu₁_ne, hu₁_eig⟩
  obtain ⟨⟨lam₀, hlam₀_max⟩, _⟩ :=
    exists_extremal_charDeltaReal_zeros hv_pos hR hP ⟨μ₁, hμ₁_zero⟩
  obtain ⟨u_max, hu_max_ne, hu_max_eig⟩ :=
    (hasRealEigenvalue_iff_charDeltaReal_eq_zero hv_pos R P lam₀).mpr hlam₀_max.1
  have hres_formula : ∀ s : ℝ, 0 < s →
      gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s) = (s - lam₀)⁻¹ := by
    intro s hs
    obtain ⟨hslam_pos, hge⟩ :=
      inv_sub_le_gelfandRadius_resolvent_of_real_eigenvalue hv_pos hR hv hs hu_max_ne hu_max_eig
    have hrs_pos : 0 < gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s) :=
      (inv_pos.mpr hslam_pos).trans_le hge
    obtain ⟨ys, hys_cone, hys_ne, hys_eig⟩ :=
      ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius isTotalCone_tmbNonnegCone
        (isCompactOperator_resolvent_tmbOperatorReal hv_pos hR hv hs)
        (mapsTo_resolvent_tmbNonnegCone hv_pos hR hP hv hs) hrs_pos
    obtain ⟨us, _, hus_ne, hus_eig⟩ :=
      eigenvalue_of_resolvent_eigenvalue hv_pos hR hv hs hrs_pos hys_cone hys_ne hys_eig
    have hμs_zero : charDeltaReal v R P
        (s - (gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s))⁻¹) = 0 :=
      (hasRealEigenvalue_iff_charDeltaReal_eq_zero hv_pos R P _).mp ⟨us, hus_ne, hus_eig⟩
    have hμs_le : s - (gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s))⁻¹ ≤ lam₀ :=
      hlam₀_max.2 hμs_zero
    have hle : gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s) ≤ (s - lam₀)⁻¹ := by
      have : s - lam₀ ≤ (gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s))⁻¹ := by
        linarith
      exact (le_inv_comm₀ hrs_pos hslam_pos).mpr this
    exact le_antisymm hle hge
  have hμ₁_eq_lam₀ : μ₁ = lam₀ := by
    have h1 := hres_formula 1 zero_lt_one
    dsimp only [μ₁, R1]
    rw [h1, inv_inv]
    ring
  rw [hμ₁_eq_lam₀] at hu₁_eig
  obtain ⟨_, hpos_u₁, hmin_u₁⟩ :=
    cone_eigenfunction_strict_pos hv_pos hR hP hu₁_cone hu₁_ne hu₁_eig
  have hM0_lt_lam₀ : -M₀ v R P < lam₀ :=
    strict_neg_M₀_lt_cone_eigenvalue hv_pos hR hP hv hu₁_cone hu₁_ne hu₁_eig
  have hlam₀_le_0 : lam₀ ≤ 0 := real_eigenvalue_le_zero hv_pos hR hv hu₁_ne hu₁_eig
  have hR_lt_M0 : -R < -M₀ v R P := by linarith [M₀_lt_R hv_pos hR hP]
  have hdom_complex : ∀ lam : ℂ,
      (∃ w : (tmbOperatorComplex v R P).domain,
        (w : TMBComplexSpace) ≠ 0 ∧ tmbOperatorComplex v R P w = lam • (w : TMBComplexSpace)) →
      lam.re ≤ lam₀ := by
    rintro lam ⟨w, hw_ne, hw_eig⟩
    by_contra hgt
    push Not at hgt
    set s := max 1 ((lam.re ^ 2 + lam.im ^ 2 - lam₀ ^ 2 + 1) / (2 * (lam.re - lam₀)))
    have hs_pos : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨hslam_ne, hbd⟩ := complex_eigenvalue_resolvent_bound hv_pos hR hv hs_pos hw_ne hw_eig
    rw [hres_formula s hs_pos, norm_inv] at hbd
    have hslam_pos : 0 < s - lam₀ := by linarith
    have hslam_norm_pos : 0 < ‖(s : ℂ) - lam‖ := norm_pos_iff.mpr hslam_ne
    have hnorm_ge : s - lam₀ ≤ ‖(s : ℂ) - lam‖ := (inv_le_inv₀ hslam_norm_pos hslam_pos).mp hbd
    have hsq_ge : (s - lam₀) ^ 2 ≤ ‖(s : ℂ) - lam‖ ^ 2 :=
      pow_le_pow_left₀ hslam_pos.le hnorm_ge 2
    have hnorm_sq : ‖(s : ℂ) - lam‖ ^ 2 = (s - lam.re) ^ 2 + lam.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub]
      ring
    rw [hnorm_sq] at hsq_ge
    have hlin : 2 * s * (lam.re - lam₀) ≤ lam.re ^ 2 + lam.im ^ 2 - lam₀ ^ 2 := by linarith
    have hs_ge : (lam.re ^ 2 + lam.im ^ 2 - lam₀ ^ 2 + 1) / (2 * (lam.re - lam₀)) ≤ s :=
      le_max_right _ _
    have hd_pos : 0 < 2 * (lam.re - lam₀) := by linarith
    have hcontra : lam.re ^ 2 + lam.im ^ 2 - lam₀ ^ 2 + 1 ≤ 2 * s * (lam.re - lam₀) := by
      have := (div_le_iff₀ hd_pos).mp hs_ge
      linarith
    linarith
  have hgreatest_eig : IsGreatest
      {μ : ℝ | ∃ u : (tmbOperatorReal v R P).domain,
        (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = μ • (u : TMBRealSpace)} lam₀ := by
    refine ⟨⟨u₁, hu₁_ne, hu₁_eig⟩, fun μ hμ ↦ ?_⟩
    exact hlam₀_max.2 ((hasRealEigenvalue_iff_charDeltaReal_eq_zero hv_pos R P μ).mp hμ)
  exact ⟨lam₀, u₁, hgreatest_eig, hlam₀_max, hR_lt_M0, hM0_lt_lam₀, hlam₀_le_0, hres_formula,
    hdom_complex, hu₁_cone, hu₁_ne, hu₁_eig, hpos_u₁, hmin_u₁⟩

/-- **Dominant real eigenpair in the strictly port-dissipative regime (`IsAnyStrictDissipative v`)**
(`arXiv:2605.15973`, Section 4.2 & Theorem 1.2(i)): there exists a largest real eigenvalue `λ₀` of
`tmbOperatorReal v R P` satisfying `-R < -M₀ v R P < λ₀ < 0` (hence `-M₀ v R P ≤ λ₀ < 0`),
`Re(λ) ≤ λ₀` for all complex eigenvalues of `tmbOperatorComplex v R P`,
`gelfandRadius ((s I - A)⁻¹) = (s - λ₀)⁻¹` for all `s > 0`, and a strictly positive eigenfunction
`u₀` on all four closed zones. -/
theorem exists_dominant_eigenpair {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hsd : IsAnyStrictDissipative v) :
    ∃ (lam₀ : ℝ) (u₀ : (tmbOperatorReal v R P).domain),
      IsGreatest
        {μ : ℝ | ∃ u : (tmbOperatorReal v R P).domain,
          (u : TMBRealSpace) ≠ 0 ∧ tmbOperatorReal v R P u = μ • (u : TMBRealSpace)} lam₀ ∧
      IsGreatest {μ : ℝ | charDeltaReal v R P μ = 0} lam₀ ∧
      -R < -M₀ v R P ∧ -M₀ v R P < lam₀ ∧ lam₀ < 0 ∧
      (∀ s : ℝ, 0 < s →
        gelfandRadius (LinearPMap.resolvent (tmbOperatorReal v R P) s) = (s - lam₀)⁻¹) ∧
      (∀ lam : ℂ,
        (∃ w : (tmbOperatorComplex v R P).domain,
          (w : TMBComplexSpace) ≠ 0 ∧ tmbOperatorComplex v R P w = lam • (w : TMBComplexSpace)) →
        lam.re ≤ lam₀) ∧
      (u₀ : TMBRealSpace) ∈ tmbNonnegCone ∧
      (u₀ : TMBRealSpace) ≠ 0 ∧
      tmbOperatorReal v R P u₀ = lam₀ • (u₀ : TMBRealSpace) ∧
      (let uR : tmbDomainReal v := u₀
       ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
         0 < TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (cPieceReal uR) i) y ∧
         0 < TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (qPieceReal uR) i) y) ∧
      (let uR : tmbDomainReal v := u₀
       ∃ m > 0, ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
         m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (cPieceReal uR) i) y ∧
         m ≤ TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (qPieceReal uR) i) y) := by
  obtain ⟨lam₀, u₀, h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12⟩ :=
    exists_dominant_eigenpair_nonStrict hv_pos hR hP hsd.isNonStrictDissipative
  have hlam₀_neg : lam₀ < 0 := real_eigenvalue_lt_zero hv_pos hR hsd h9 h10
  exact ⟨lam₀, u₀, h1, h2, h3, h4, hlam₀_neg, h6, h7, h8, h9, h10, h11, h12⟩

end Papers.arxiv_2605_15973
