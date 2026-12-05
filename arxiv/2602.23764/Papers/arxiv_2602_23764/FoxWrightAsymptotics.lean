module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.FoxWrightDefs

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Stirling Asymptotics and Uniform Tail Bounds for Fox–Wright Terms

This module derives two-sided Stirling asymptotic bounds on the series terms of ${}_p\psi_q$
(`exists_foxWrightTerm_norm_bounds`) and extracts the uniform summable majorant over closed disks
when $\Delta > 0$ (`exists_summable_bound_foxWrightTerm_of_delta_pos`).

## Main declarations

- `Papers.arxiv_2602_23764.exists_foxWrightTerm_norm_bounds`: two-sided Stirling asymptotic
  bounds on `‖foxWrightTerm a A b B z k‖`.
- `Papers.arxiv_2602_23764.exists_summable_bound_foxWrightTerm_of_delta_pos`: uniform summable
  majorant on `‖z‖ ≤ R` when $\Delta > 0$.

## Source correspondence

- `main.tex`: Stirling asymptotics supporting `\label{eq:vt5}` and
  Theorem 1.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2602_23764

/-! ### Stirling Asymptotics for `Complex.Gamma (a + k * A)` -/

private lemma abs_log_one_add_sub_self_le_two_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu_bounds := abs_le.mp hu
  have h1u_pos : 0 < 1 + u := by linarith
  have h1u_ge : 1 / 2 ≤ 1 + u := by linarith
  have hupper : Real.log (1 + u) - u ≤ 0 := by
    have := Real.log_le_sub_one_of_pos h1u_pos
    linarith
  have hlower : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
    have hinv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv] at hinv
    have hdiff : u / (1 + u) ≤ Real.log (1 + u) := by
      have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
        field_simp [h1u_pos.ne']
        ring
      linarith
    have hquad : u - 2 * u ^ 2 ≤ u / (1 + u) := by
      rw [le_div_iff₀ h1u_pos]
      have hsq_nn : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith
    linarith
  exact abs_le.mpr ⟨hlower, by linarith [sq_nonneg u]⟩

private lemma abs_log_one_add_le_two_abs_of_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1 := abs_log_one_add_sub_self_le_two_sq hu
  have h2 : |Real.log (1 + u)| ≤ |Real.log (1 + u) - u| + |u| := by
    simpa using abs_add_le (Real.log (1 + u) - u) u
  have h3 : 2 * u ^ 2 ≤ |u| := by
    rw [← sq_abs u, sq]
    nlinarith [abs_nonneg u]
  linarith

private lemma abs_log_norm_Gamma_shift_sub_le (a : ℂ) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, K ≤ k →
      |Real.log ‖Complex.Gamma (a + (k : ℂ) * (A : ℂ))‖ -
        (((a.re + (k : ℝ) * A - 1 / 2) * (Real.log (k : ℝ) + Real.log A) -
          (k : ℝ) * A) + Real.log (2 * Real.pi) / 2)| ≤ C / (k : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((2 * (|a.re| + ‖a‖ + 1)) / A)
  refine ⟨max 2 K₀, by omega, ?_⟩
  set C₁ : ℝ := 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * (A / 2))
  set C₂ : ℝ := (|a.re| + 1 / 2) * (2 * ‖a‖ / A)
  set C₃ : ℝ := 2 * ‖a‖ ^ 2 / A
  set C₄ : ℝ := 2 * ‖a‖ ^ 2 / A
  set C₅ : ℝ := |a.im| * (4 * ‖a‖ / A)
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    rw [Real.cos_pi_div_two]
    positivity
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + 1, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_gt : (2 * (|a.re| + ‖a‖ + 1)) / A < (k : ℝ) :=
    hK₀.trans_le (Nat.cast_le.mpr ((le_max_right 2 K₀).trans hk))
  have hkA_gt : 2 * (|a.re| + ‖a‖ + 1) < (k : ℝ) * A := (div_lt_iff₀ hA).mp hk_gt
  have hkA_pos : 0 < (k : ℝ) * A := mul_pos hk_pos hA
  set s : ℂ := a + (k : ℂ) * (A : ℂ)
  have hs_re : s.re = a.re + (k : ℝ) * A := by simp [s]
  have hs_im : s.im = a.im := by simp [s]
  have hs_re_ge : (k : ℝ) * A / 2 ≤ s.re := by
    rw [hs_re, div_le_iff₀ zero_lt_two, mul_two]
    have h1 : 2 * |a.re| ≤ (k : ℝ) * A := by
      calc
        2 * |a.re| ≤ 2 * (|a.re| + ‖a‖ + 1) := by linarith [norm_nonneg a]
        _ ≤ (k : ℝ) * A := hkA_gt.le
    have h2 : -|a.re| ≤ a.re := neg_le_of_abs_le le_rfl
    linarith
  have hs_re_pos : 0 < s.re := by
    have : 0 < (k : ℝ) * A / 2 := half_pos hkA_pos
    exact this.trans_le hs_re_ge
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hs_re_pos
    exact lt_irrefl 0 hs_re_pos
  have hs_arg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    have hlt := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)
    linarith
  have hnorm_lower : (k : ℝ) * A / 2 ≤ ‖s‖ := hs_re_ge.trans (re_le_norm s)
  have hnorm_sub : |‖s‖ - (k : ℝ) * A| ≤ ‖a‖ := by
    have h1 : ‖s‖ - (k : ℝ) * A ≤ ‖a‖ := by
      have : ‖s‖ ≤ ‖a‖ + ‖(k : ℂ) * (A : ℂ)‖ := norm_add_le _ _
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hA.le] at this
      linarith
    have h2 : (k : ℝ) * A - ‖s‖ ≤ ‖a‖ := by
      have : ‖(k : ℂ) * (A : ℂ)‖ - ‖-a‖ ≤ ‖(k : ℂ) * (A : ℂ) - (-a)‖ := norm_sub_norm_le _ _
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hA.le] at this
      linarith
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  have hstirling := TauCeti.abs_log_norm_Gamma_sub_stirling_le
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) hs_arg hs_ne
  have hstirling_le : 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖s‖) ≤ C₁ / (k : ℝ) := by
    have hcos : 0 < (1 - Real.cos (Real.pi / 2)) ^ 3 := by
      rw [Real.cos_pi_div_two]
      norm_num
    have h1 : (1 - Real.cos (Real.pi / 2)) ^ 3 * ((k : ℝ) * A / 2) ≤
        (1 - Real.cos (Real.pi / 2)) ^ 3 * ‖s‖ :=
      mul_le_mul_of_nonneg_left hnorm_lower hcos.le
    calc
      2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ‖s‖)
          ≤ 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 * ((k : ℝ) * A / 2)) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) h1
      _ = C₁ / (k : ℝ) := by
            dsimp [C₁]
            field_simp [hA.ne', hk_pos.ne', hcos.ne']
  set u : ℝ := (‖s‖ - (k : ℝ) * A) / ((k : ℝ) * A)
  have hu_abs : |u| ≤ ‖a‖ / ((k : ℝ) * A) := by
    dsimp [u]
    rw [abs_div, abs_of_pos hkA_pos]
    exact div_le_div_of_nonneg_right hnorm_sub hkA_pos.le
  have hu_half : |u| ≤ 1 / 2 := by
    refine hu_abs.trans ?_
    rw [div_le_div_iff₀ hkA_pos zero_lt_two, one_mul, mul_two]
    calc
      ‖a‖ + ‖a‖ ≤ 2 * (|a.re| + ‖a‖ + 1) := by linarith [abs_nonneg a.re]
      _ ≤ (k : ℝ) * A := hkA_gt.le
  have hlog_s : Real.log ‖s‖ = Real.log (k : ℝ) + Real.log A + Real.log (1 + u) := by
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have h1u : 1 + u = ‖s‖ / ((k : ℝ) * A) := by
      dsimp [u]
      field_simp [hkA_pos.ne']
      ring
    rw [h1u, Real.log_div hs_pos.ne' hkA_pos.ne', Real.log_mul hk_pos.ne' hA.ne']
    ring
  have hlog1u_le : |Real.log (1 + u)| ≤ 2 * |u| :=
    abs_log_one_add_le_two_abs_of_half hu_half
  have hlog1u_sub_u : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 :=
    abs_log_one_add_sub_self_le_two_sq hu_half
  have hterm2 : |(a.re - 1 / 2) * Real.log (1 + u)| ≤ C₂ / (k : ℝ) := by
    rw [abs_mul]
    have ha1 : |a.re - 1 / 2| ≤ |a.re| + 1 / 2 := by
      have := abs_sub a.re (1 / 2 : ℝ)
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    calc
      |a.re - 1 / 2| * |Real.log (1 + u)|
          ≤ (|a.re| + 1 / 2) * (2 * (‖a‖ / ((k : ℝ) * A))) := by
            gcongr
            exact hlog1u_le.trans (mul_le_mul_of_nonneg_left hu_abs zero_le_two)
      _ = C₂ / (k : ℝ) := by
            dsimp [C₂]
            field_simp [hA.ne', hk_pos.ne']
  have hterm3 : |(k : ℝ) * A * (Real.log (1 + u) - u)| ≤ C₃ / (k : ℝ) := by
    rw [abs_mul, abs_of_pos hkA_pos]
    have hu_sq : u ^ 2 ≤ (‖a‖ / ((k : ℝ) * A)) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    calc
      (k : ℝ) * A * |Real.log (1 + u) - u|
          ≤ (k : ℝ) * A * (2 * (‖a‖ / ((k : ℝ) * A)) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (hlog1u_sub_u.trans (mul_le_mul_of_nonneg_left hu_sq zero_le_two)) hkA_pos.le
      _ = C₃ / (k : ℝ) := by
            dsimp [C₃]
            field_simp [hA.ne', hk_pos.ne']
  have hterm4 : |‖s‖ - (k : ℝ) * A - a.re| ≤ C₄ / (k : ℝ) := by
    have hsq : ‖s‖ ^ 2 - ((k : ℝ) * A) ^ 2 = 2 * a.re * ((k : ℝ) * A) + ‖a‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    have hsum_ge : (k : ℝ) * A ≤ ‖s‖ + (k : ℝ) * A := by linarith [norm_nonneg s]
    have hdiff : ‖s‖ - (k : ℝ) * A - a.re =
        (‖a‖ ^ 2 - a.re * (‖s‖ - (k : ℝ) * A)) / (‖s‖ + (k : ℝ) * A) := by
      have hpos : 0 < ‖s‖ + (k : ℝ) * A := by positivity
      field_simp [hpos.ne']
      linarith
    have hnum_le : |‖a‖ ^ 2 - a.re * (‖s‖ - (k : ℝ) * A)| ≤ 2 * ‖a‖ ^ 2 := by
      calc
        |‖a‖ ^ 2 - a.re * (‖s‖ - (k : ℝ) * A)|
            ≤ |‖a‖ ^ 2| + |a.re * (‖s‖ - (k : ℝ) * A)| := abs_sub _ _
        _ = ‖a‖ ^ 2 + |a.re| * |‖s‖ - (k : ℝ) * A| := by
            rw [abs_of_nonneg (sq_nonneg _), abs_mul]
        _ ≤ ‖a‖ ^ 2 + ‖a‖ * ‖a‖ := by
            gcongr
            exact abs_re_le_norm a
        _ = 2 * ‖a‖ ^ 2 := by ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < ‖s‖ + (k : ℝ) * A)]
    calc
      |‖a‖ ^ 2 - a.re * (‖s‖ - (k : ℝ) * A)| / (‖s‖ + (k : ℝ) * A)
          ≤ (2 * ‖a‖ ^ 2) / (‖s‖ + (k : ℝ) * A) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (2 * ‖a‖ ^ 2) / ((k : ℝ) * A) :=
            div_le_div_of_nonneg_left (by positivity) hkA_pos hsum_ge
      _ = C₄ / (k : ℝ) := by
            dsimp [C₄]
            field_simp [hA.ne', hk_pos.ne']
  have hterm5 : |s.im * s.arg| ≤ C₅ / (k : ℝ) := by
    have hsin : |Real.sin s.arg| = |s.im| / ‖s‖ := by
      rw [Complex.sin_arg, abs_div, abs_norm]
    have harg_half : |s.arg| ≤ Real.pi / 2 :=
      (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)).le
    have hsin_ge : (2 / Real.pi) * |s.arg| ≤ |Real.sin s.arg| := by
      rcases le_total 0 s.arg with hpos | hneg
      · rw [abs_of_nonneg hpos] at harg_half ⊢
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos
          (by linarith [Real.pi_pos]))]
        exact Real.mul_le_sin hpos harg_half
      · rw [abs_of_nonpos hneg] at harg_half ⊢
        rw [← abs_neg (Real.sin s.arg), ← Real.sin_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hneg)
            (by linarith [Real.pi_pos]))]
        exact Real.mul_le_sin (neg_nonneg.mpr hneg) harg_half
    have hpi : |s.arg| ≤ (Real.pi / 2) * |Real.sin s.arg| := by
      calc
        |s.arg| = (Real.pi / 2) * ((2 / Real.pi) * |s.arg|) := by
              field_simp [Real.pi_ne_zero]
        _ ≤ (Real.pi / 2) * |Real.sin s.arg| := by gcongr
    have harg_le : |s.arg| ≤ 4 * ‖a‖ / ((k : ℝ) * A) := by
      have hpi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
      have him_le : |s.im| ≤ ‖a‖ := by rw [hs_im]; exact abs_im_le_norm a
      have hdiv : |s.im| / ‖s‖ ≤ ‖a‖ / ((k : ℝ) * A / 2) :=
        div_le_div₀ (norm_nonneg a) him_le (by positivity) hnorm_lower
      calc
        |s.arg| ≤ (Real.pi / 2) * (|s.im| / ‖s‖) := by rwa [hsin] at hpi
        _ ≤ 2 * (‖a‖ / ((k : ℝ) * A / 2)) := by gcongr
        _ = 4 * ‖a‖ / ((k : ℝ) * A) := by field_simp [hA.ne', hk_pos.ne']; ring
    rw [abs_mul, hs_im]
    calc
      |a.im| * |s.arg| ≤ |a.im| * (4 * ‖a‖ / ((k : ℝ) * A)) :=
        mul_le_mul_of_nonneg_left harg_le (abs_nonneg _)
      _ = C₅ / (k : ℝ) := by
        dsimp [C₅]
        field_simp [hA.ne', hk_pos.ne']
  have hkAu : (k : ℝ) * A * u = ‖s‖ - (k : ℝ) * A := by
    dsimp [u]
    field_simp [hkA_pos.ne']
  have hdecomp :
      ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2) -
        (((a.re + (k : ℝ) * A - 1 / 2) * (Real.log (k : ℝ) + Real.log A) -
          (k : ℝ) * A) + Real.log (2 * Real.pi) / 2) =
      (a.re - 1 / 2) * Real.log (1 + u) + (k : ℝ) * A * (Real.log (1 + u) - u) +
        (‖s‖ - (k : ℝ) * A - a.re) + (-s.im * s.arg) := by
    rw [hs_re, hlog_s]
    linarith
  have h1 :
      |((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2) -
        (((a.re + (k : ℝ) * A - 1 / 2) * (Real.log (k : ℝ) + Real.log A) -
          (k : ℝ) * A) + Real.log (2 * Real.pi) / 2)| ≤
      (C₂ + C₃ + C₄ + C₅) / (k : ℝ) := by
    rw [hdecomp]
    have htri1 := abs_add_le ((a.re - 1 / 2) * Real.log (1 + u) +
      (k : ℝ) * A * (Real.log (1 + u) - u) + (‖s‖ - (k : ℝ) * A - a.re)) (-s.im * s.arg)
    have htri2 := abs_add_le ((a.re - 1 / 2) * Real.log (1 + u) +
      (k : ℝ) * A * (Real.log (1 + u) - u)) (‖s‖ - (k : ℝ) * A - a.re)
    have htri3 := abs_add_le ((a.re - 1 / 2) * Real.log (1 + u))
      ((k : ℝ) * A * (Real.log (1 + u) - u))
    have hneg : |-s.im * s.arg| = |s.im * s.arg| := by
      rw [neg_mul, abs_neg]
    have hsum_div : (C₂ + C₃ + C₄ + C₅) / (k : ℝ) =
        C₂ / (k : ℝ) + C₃ / (k : ℝ) + C₄ / (k : ℝ) + C₅ / (k : ℝ) := by ring
    linarith
  have hmain := abs_sub_le (Real.log ‖Complex.Gamma s‖)
    ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2)
    (((a.re + (k : ℝ) * A - 1 / 2) * (Real.log (k : ℝ) + Real.log A) -
      (k : ℝ) * A) + Real.log (2 * Real.pi) / 2)
  have hC_pos : 0 ≤ C₁ + C₂ + C₃ + C₄ + C₅ := by
    dsimp [C₁, C₂, C₃, C₄, C₅]
    rw [Real.cos_pi_div_two]
    positivity
  have hle : (C₁ + C₂ + C₃ + C₄ + C₅) / (k : ℝ) ≤ (C₁ + C₂ + C₃ + C₄ + C₅ + 1) / (k : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hk_pos.le
  have hsum_div2 : (C₁ + C₂ + C₃ + C₄ + C₅) / (k : ℝ) =
      C₁ / (k : ℝ) + (C₂ + C₃ + C₄ + C₅) / (k : ℝ) := by ring
  linarith

/-- Two-sided Stirling asymptotic bounds for `‖foxWrightTerm a A b B z k‖` for all sufficiently
large `k` and all `z : ℂ`. -/
theorem exists_foxWrightTerm_norm_bounds {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B) :
    ∃ (K : ℕ) (c₁ c₂ : ℝ), 1 ≤ K ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ (k : ℕ) (z : ℂ), K ≤ k →
      c₁ * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) *
          (Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
            (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1))) ^ k ≤
        ‖foxWrightTerm a A b B z k‖ ∧
      ‖foxWrightTerm a A b B z k‖ ≤
        c₂ * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) *
          (Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
            (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1))) ^ k := by
  classical
  have hA_spec := fun l : Fin p ↦ abs_log_norm_Gamma_shift_sub_le (a l) (hA l)
  have hB_spec := fun r : Fin q ↦ abs_log_norm_Gamma_shift_sub_le (b r) (hB r)
  have h1_spec := abs_log_norm_Gamma_shift_sub_le 1 zero_lt_one
  choose KA hKA1 CA hCA0 hKA using hA_spec
  choose KB hKB1 CB hCB0 hKB using hB_spec
  obtain ⟨K1, hK11, C1, hC10, hK1⟩ := h1_spec
  set K : ℕ := max (max (Finset.univ.sup KA) (Finset.univ.sup KB)) K1
  have hK1_le : 1 ≤ K := hK11.trans (le_max_right _ _)
  set Ctot : ℝ := (∑ l : Fin p, CA l) + (∑ r : Fin q, CB r) + C1
  have hCtot : 0 ≤ Ctot := by
    dsimp [Ctot]
    have h1 : 0 ≤ ∑ l : Fin p, CA l := Finset.sum_nonneg fun l _ ↦ hCA0 l
    have h2 : 0 ≤ ∑ r : Fin q, CB r := Finset.sum_nonneg fun r _ ↦ hCB0 r
    linarith
  set C₀ : ℝ :=
    (∑ l : Fin p, (((a l).re - 1 / 2) * Real.log (A l) + Real.log (2 * Real.pi) / 2)) -
    (∑ r : Fin q, (((b r).re - 1 / 2) * Real.log (B r) + Real.log (2 * Real.pi) / 2)) -
    Real.log (2 * Real.pi) / 2
  refine ⟨K, Real.exp (C₀ - Ctot), Real.exp (C₀ + Ctot), hK1_le,
    Real.exp_pos _, Real.exp_pos _, fun k z hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hK1_le) hk)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (hK1_le.trans hk)
  set base : ℝ := Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
    (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1))
  have hrad_pos : 0 < foxWrightRadius A B := foxWrightRadius_pos hA hB
  rcases eq_or_ne z 0 with rfl | hz0
  · have hpos_k : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_of_lt hK1_le) hk)
    simp [foxWrightTerm_def, base, zero_pow hpos_k]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hbase_pos : 0 < base := by
      dsimp [base]
      exact div_pos (mul_pos (Real.exp_pos _) hzn)
        (mul_pos hrad_pos (rpow_pos_of_pos hk_pos _))
    have hγA_ne : ∀ l : Fin p, Complex.Gamma (a l + (k : ℂ) * (A l : ℂ)) ≠ 0 :=
      fun l ↦ hnum.gamma_ne_zero l k
    have hγB_ne : ∀ r : Fin q, Complex.Gamma (b r + (k : ℂ) * (B r : ℂ)) ≠ 0 :=
      fun r ↦ hden.gamma_ne_zero r k
    have hfact_eq : (k.factorial : ℂ) = Complex.Gamma (1 + (k : ℂ) * (1 : ℝ)) := by
      rw [ofReal_one, mul_one, add_comm, Complex.Gamma_nat_eq_factorial]
    have hγ1_ne : Complex.Gamma (1 + (k : ℂ) * (1 : ℝ)) ≠ 0 := by
      rw [← hfact_eq]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hterm_norm : ‖foxWrightTerm a A b B z k‖ =
        ((∏ l : Fin p, ‖Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))‖) /
          ((∏ r : Fin q, ‖Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))‖) *
            ‖Complex.Gamma (1 + (k : ℂ) * (1 : ℝ))‖)) * ‖z‖ ^ k := by
      rw [foxWrightTerm_def, hfact_eq, norm_mul, norm_div, norm_div, norm_pow,
        norm_prod, norm_prod]
      ring
    have hterm_pos : 0 < ‖foxWrightTerm a A b B z k‖ := by
      rw [hterm_norm]
      exact mul_pos (div_pos
        (Finset.prod_pos fun l _ ↦ norm_pos_iff.mpr (hγA_ne l))
        (mul_pos (Finset.prod_pos fun r _ ↦ norm_pos_iff.mpr (hγB_ne r))
          (norm_pos_iff.mpr hγ1_ne)))
        (pow_pos hzn k)
    have hlog_term : Real.log ‖foxWrightTerm a A b B z k‖ =
        (∑ l : Fin p, Real.log ‖Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))‖) -
        (∑ r : Fin q, Real.log ‖Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))‖) -
        Real.log ‖Complex.Gamma (1 + (k : ℂ) * (1 : ℝ))‖ + (k : ℝ) * Real.log ‖z‖ := by
      rw [hterm_norm, Real.log_mul
        (div_pos (Finset.prod_pos fun l _ ↦ norm_pos_iff.mpr (hγA_ne l))
          (mul_pos (Finset.prod_pos fun r _ ↦ norm_pos_iff.mpr (hγB_ne r))
            (norm_pos_iff.mpr hγ1_ne))).ne'
        (pow_pos hzn k).ne',
        Real.log_div (Finset.prod_pos fun l _ ↦ norm_pos_iff.mpr (hγA_ne l)).ne'
          (mul_pos (Finset.prod_pos fun r _ ↦ norm_pos_iff.mpr (hγB_ne r))
            (norm_pos_iff.mpr hγ1_ne)).ne',
        Real.log_mul (Finset.prod_pos fun r _ ↦ norm_pos_iff.mpr (hγB_ne r)).ne'
          (norm_pos_iff.mpr hγ1_ne).ne',
        Real.log_prod (fun l _ ↦ norm_ne_zero_iff.mpr (hγA_ne l)),
        Real.log_prod (fun r _ ↦ norm_ne_zero_iff.mpr (hγB_ne r)),
        Real.log_pow]
      ring
    set model : ℝ := C₀ + (-(foxWrightLambda a b).re - 1 / 2) * Real.log (k : ℝ) +
      (k : ℝ) * Real.log base
    have hlog_rad : Real.log (foxWrightRadius A B) =
        (∑ r : Fin q, B r * Real.log (B r)) - (∑ l : Fin p, A l * Real.log (A l)) := by
      rw [foxWrightRadius_def]
      rw [Real.log_div (Finset.prod_pos fun r _ ↦ rpow_pos_of_pos (hB r) _).ne'
          (Finset.prod_pos fun l _ ↦ rpow_pos_of_pos (hA l) _).ne',
        Real.log_prod (fun r _ ↦ (rpow_pos_of_pos (hB r) _).ne'),
        Real.log_prod (fun l _ ↦ (rpow_pos_of_pos (hA l) _).ne')]
      simp only [Real.log_rpow (hB _), Real.log_rpow (hA _)]
    have hlog_base : Real.log base =
        (foxWrightUpsilon A B + 1) + Real.log ‖z‖ - Real.log (foxWrightRadius A B) -
        (foxWrightUpsilon A B + 1) * Real.log (k : ℝ) := by
      dsimp [base]
      rw [Real.log_div (mul_pos (Real.exp_pos _) hzn).ne'
          (mul_pos hrad_pos (rpow_pos_of_pos hk_pos _)).ne',
        Real.log_mul (Real.exp_pos _).ne' hzn.ne',
        Real.log_mul hrad_pos.ne' (rpow_pos_of_pos hk_pos _).ne',
        Real.log_exp, Real.log_rpow hk_pos]
      ring
    have hlam_re : (foxWrightLambda a b).re =
        (∑ r : Fin q, (b r).re) - (∑ l : Fin p, (a l).re) - ((q : ℝ) - (p : ℝ)) / 2 := by
      simp [foxWrightLambda_def, Complex.re_sum]
    have hmodel_eq : model =
        (∑ l : Fin p, (((a l).re + (k : ℝ) * A l - 1 / 2) * (Real.log (k : ℝ) + Real.log (A l)) -
          (k : ℝ) * A l + Real.log (2 * Real.pi) / 2)) -
        (∑ r : Fin q, (((b r).re + (k : ℝ) * B r - 1 / 2) * (Real.log (k : ℝ) + Real.log (B r)) -
          (k : ℝ) * B r + Real.log (2 * Real.pi) / 2)) -
        (((1 + (k : ℝ) * 1 - 1 / 2) * (Real.log (k : ℝ) + Real.log 1) -
          (k : ℝ) * 1) + Real.log (2 * Real.pi) / 2) + (k : ℝ) * Real.log ‖z‖ := by
      dsimp [model, C₀]
      rw [hlog_base, hlog_rad, hlam_re, foxWrightUpsilon_def, Real.log_one, add_zero]
      have hA_expand :
          (∑ l : Fin p, (((a l).re + (k : ℝ) * A l - 1 / 2) *
            (Real.log (k : ℝ) + Real.log (A l)) - (k : ℝ) * A l + Real.log (2 * Real.pi) / 2)) =
          (∑ l : Fin p, (a l).re) * Real.log (k : ℝ) +
          (∑ l : Fin p, ((a l).re - 1 / 2) * Real.log (A l)) +
          (p : ℝ) * (Real.log (2 * Real.pi) / 2) +
          (k : ℝ) * Real.log (k : ℝ) * (∑ l : Fin p, A l) +
          (k : ℝ) * (∑ l : Fin p, A l * Real.log (A l)) -
          (p : ℝ) / 2 * Real.log (k : ℝ) - (k : ℝ) * (∑ l : Fin p, A l) := by
        simp only [add_mul, sub_mul, mul_add, mul_assoc, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      have hB_expand :
          (∑ r : Fin q, (((b r).re + (k : ℝ) * B r - 1 / 2) *
            (Real.log (k : ℝ) + Real.log (B r)) - (k : ℝ) * B r + Real.log (2 * Real.pi) / 2)) =
          (∑ r : Fin q, (b r).re) * Real.log (k : ℝ) +
          (∑ r : Fin q, ((b r).re - 1 / 2) * Real.log (B r)) +
          (q : ℝ) * (Real.log (2 * Real.pi) / 2) +
          (k : ℝ) * Real.log (k : ℝ) * (∑ r : Fin q, B r) +
          (k : ℝ) * (∑ r : Fin q, B r * Real.log (B r)) -
          (q : ℝ) / 2 * Real.log (k : ℝ) - (k : ℝ) * (∑ r : Fin q, B r) := by
        simp only [add_mul, sub_mul, mul_add, mul_assoc, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hA_expand, hB_expand]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hdiff_le : |Real.log ‖foxWrightTerm a A b B z k‖ - model| ≤ Ctot := by
      rw [hlog_term, hmodel_eq]
      have hA_sum :
          |(∑ l : Fin p, Real.log ‖Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))‖) -
            (∑ l : Fin p, (((a l).re + (k : ℝ) * A l - 1 / 2) *
              (Real.log (k : ℝ) + Real.log (A l)) - (k : ℝ) * A l +
              Real.log (2 * Real.pi) / 2))| ≤
          ∑ l : Fin p, CA l / (k : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        have hkl : KA l ≤ k :=
          ((Finset.le_sup (Finset.mem_univ l)).trans (le_max_left _ _)).trans
            ((le_max_left _ _).trans hk)
        exact hKA l k hkl
      have hB_sum :
          |(∑ r : Fin q, Real.log ‖Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))‖) -
            (∑ r : Fin q, (((b r).re + (k : ℝ) * B r - 1 / 2) *
              (Real.log (k : ℝ) + Real.log (B r)) - (k : ℝ) * B r +
              Real.log (2 * Real.pi) / 2))| ≤
          ∑ r : Fin q, CB r / (k : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        have hkr : KB r ≤ k :=
          ((Finset.le_sup (Finset.mem_univ r)).trans (le_max_right _ _)).trans
            ((le_max_left _ _).trans hk)
        exact hKB r k hkr
      have h1_bound :
          |Real.log ‖Complex.Gamma (1 + (k : ℂ) * (1 : ℝ))‖ -
            (((1 + (k : ℝ) * 1 - 1 / 2) * (Real.log (k : ℝ) + Real.log 1) -
              (k : ℝ) * 1) + Real.log (2 * Real.pi) / 2)| ≤ C1 / (k : ℝ) := by
        have hk1 : K1 ≤ k := (le_max_right _ _).trans hk
        simpa using hK1 k hk1
      have hA_div : (∑ l : Fin p, CA l / (k : ℝ)) ≤ ∑ l : Fin p, CA l :=
        Finset.sum_le_sum fun l _ ↦ div_le_self (hCA0 l) hk_ge_one
      have hB_div : (∑ r : Fin q, CB r / (k : ℝ)) ≤ ∑ r : Fin q, CB r :=
        Finset.sum_le_sum fun r _ ↦ div_le_self (hCB0 r) hk_ge_one
      have h1_div : C1 / (k : ℝ) ≤ C1 := div_le_self hC10 hk_ge_one
      have hsum_ctot : (∑ l : Fin p, CA l / (k : ℝ)) + (∑ r : Fin q, CB r / (k : ℝ)) +
          C1 / (k : ℝ) ≤ Ctot := by
        dsimp [Ctot]
        linarith
      have hsplit :
          ((∑ l : Fin p, Real.log ‖Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))‖) -
            (∑ r : Fin q, Real.log ‖Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))‖) -
            Real.log ‖Complex.Gamma (1 + (k : ℂ) * (1 : ℝ))‖ + (k : ℝ) * Real.log ‖z‖) -
          ((∑ l : Fin p, (((a l).re + (k : ℝ) * A l - 1 / 2) *
              (Real.log (k : ℝ) + Real.log (A l)) - (k : ℝ) * A l +
              Real.log (2 * Real.pi) / 2)) -
            (∑ r : Fin q, (((b r).re + (k : ℝ) * B r - 1 / 2) *
              (Real.log (k : ℝ) + Real.log (B r)) - (k : ℝ) * B r +
              Real.log (2 * Real.pi) / 2)) -
            (((1 + (k : ℝ) * 1 - 1 / 2) * (Real.log (k : ℝ) + Real.log 1) -
              (k : ℝ) * 1) + Real.log (2 * Real.pi) / 2) + (k : ℝ) * Real.log ‖z‖) =
          ((∑ l : Fin p, Real.log ‖Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))‖) -
            (∑ l : Fin p, (((a l).re + (k : ℝ) * A l - 1 / 2) *
              (Real.log (k : ℝ) + Real.log (A l)) - (k : ℝ) * A l +
              Real.log (2 * Real.pi) / 2))) -
          ((∑ r : Fin q, Real.log ‖Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))‖) -
            (∑ r : Fin q, (((b r).re + (k : ℝ) * B r - 1 / 2) *
              (Real.log (k : ℝ) + Real.log (B r)) - (k : ℝ) * B r +
              Real.log (2 * Real.pi) / 2))) -
          (Real.log ‖Complex.Gamma (1 + (k : ℂ) * (1 : ℝ))‖ -
            (((1 + (k : ℝ) * 1 - 1 / 2) * (Real.log (k : ℝ) + Real.log 1) -
              (k : ℝ) * 1) + Real.log (2 * Real.pi) / 2)) := by
        ring
      rw [hsplit]
      have htri1 := abs_sub ((∑ l : Fin p, Real.log ‖Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))‖) -
          (∑ l : Fin p, (((a l).re + (k : ℝ) * A l - 1 / 2) *
            (Real.log (k : ℝ) + Real.log (A l)) - (k : ℝ) * A l +
            Real.log (2 * Real.pi) / 2)) -
          ((∑ r : Fin q, Real.log ‖Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))‖) -
            (∑ r : Fin q, (((b r).re + (k : ℝ) * B r - 1 / 2) *
              (Real.log (k : ℝ) + Real.log (B r)) - (k : ℝ) * B r +
              Real.log (2 * Real.pi) / 2))))
        (Real.log ‖Complex.Gamma (1 + (k : ℂ) * (1 : ℝ))‖ -
          (((1 + (k : ℝ) * 1 - 1 / 2) * (Real.log (k : ℝ) + Real.log 1) -
            (k : ℝ) * 1) + Real.log (2 * Real.pi) / 2))
      have htri2 := abs_sub ((∑ l : Fin p, Real.log ‖Complex.Gamma (a l + (k : ℂ) * (A l : ℂ))‖) -
          (∑ l : Fin p, (((a l).re + (k : ℝ) * A l - 1 / 2) *
            (Real.log (k : ℝ) + Real.log (A l)) - (k : ℝ) * A l +
            Real.log (2 * Real.pi) / 2)))
        ((∑ r : Fin q, Real.log ‖Complex.Gamma (b r + (k : ℂ) * (B r : ℂ))‖) -
          (∑ r : Fin q, (((b r).re + (k : ℝ) * B r - 1 / 2) *
            (Real.log (k : ℝ) + Real.log (B r)) - (k : ℝ) * B r +
            Real.log (2 * Real.pi) / 2)))
      linarith
    have hbounds := abs_sub_le_iff.mp hdiff_le
    have hexp_model : Real.exp model =
        Real.exp C₀ * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) * base ^ k := by
      dsimp [model]
      rw [Real.exp_add, Real.exp_add, ← Real.rpow_natCast base k,
        Real.rpow_def_of_pos hk_pos, Real.rpow_def_of_pos hbase_pos]
      ring_nf
    constructor
    · have h1 : model - Ctot ≤ Real.log ‖foxWrightTerm a A b B z k‖ := by linarith [hbounds.2]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hterm_pos, Real.exp_sub, hexp_model] at h2
      calc
        Real.exp (C₀ - Ctot) * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) * base ^ k
            = Real.exp C₀ * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) * base ^ k /
                Real.exp Ctot := by
              rw [Real.exp_sub]
              ring
        _ ≤ ‖foxWrightTerm a A b B z k‖ := h2
    · have h1 : Real.log ‖foxWrightTerm a A b B z k‖ ≤ model + Ctot := by linarith [hbounds.1]
      have h2 := Real.exp_le_exp.mpr h1
      have hexp_add : Real.exp (C₀ + Ctot) = Real.exp C₀ * Real.exp Ctot := Real.exp_add C₀ Ctot
      rw [Real.exp_log hterm_pos, Real.exp_add, hexp_model] at h2
      calc
        ‖foxWrightTerm a A b B z k‖
            ≤ Real.exp C₀ * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) * base ^ k *
                Real.exp Ctot := h2
        _ = Real.exp (C₀ + Ctot) * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) * base ^ k := by
              rw [hexp_add]
              ring

/-- Uniform bound on `‖foxWrightTerm a A b B z k‖` over the closed disk `‖z‖ ≤ R` when
`Δ = 1 + ∑ B_r - ∑ A_l > 0`. -/
theorem exists_summable_bound_foxWrightTerm_of_delta_pos {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : 0 < foxWrightDelta A B) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ∀ k : ℕ, ‖foxWrightTerm a A b B z k‖ ≤ u k := by
  set R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  obtain ⟨K, c₁, c₂, hK1, hc1, hc2, hbounds⟩ := exists_foxWrightTerm_norm_bounds hA hB hnum hden
  have hΔ_eq : foxWrightUpsilon A B + 1 = foxWrightDelta A B := by
    rw [foxWrightDelta_eq]
    ring
  set α : ℝ := -(foxWrightLambda a b).re - 1 / 2
  obtain ⟨N, hN⟩ := exists_nat_ge α
  set M : ℝ := Real.exp (foxWrightDelta A B) * R' / foxWrightRadius A B
  have hrad_pos : 0 < foxWrightRadius A B := foxWrightRadius_pos hA hB
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    positivity
  set ε : ℝ := 1 / (2 * (2 : ℝ) ^ N)
  have hε : 0 < ε := by positivity
  have h_tendsto_zero : Tendsto (fun k : ℕ ↦ M / (k : ℝ) ^ (foxWrightDelta A B)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hΔ).comp tendsto_natCast_atTop_atTop)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp h_tendsto_zero ε hε
  set K₀ : ℕ := max K K₁
  set C₀ : ℝ := ∑ k ∈ Finset.range K₀, ‖foxWrightTerm a A b B (R' : ℂ) k‖
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  refine ⟨fun k ↦ if k < K₀ then C₀ else c₂ * (1 / 2 : ℝ) ^ k, ?_, fun z hz k ↦ ?_⟩
  · rw [← summable_nat_add_iff K₀]
    have htail : (fun k : ℕ ↦ if k + K₀ < K₀ then C₀ else c₂ * (1 / 2 : ℝ) ^ (k + K₀)) =
        fun k : ℕ ↦ (c₂ * (1 / 2 : ℝ) ^ K₀) * (1 / 2 : ℝ) ^ k := by
      funext k
      have hnot : ¬ k + K₀ < K₀ := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), pow_add]
      ring
    rw [htail]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · dsimp only
    have hzR' : ‖z‖ ≤ R' := hz.trans (le_max_left R 0)
    by_cases hk : k < K₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]
      have hterm_mono : ‖foxWrightTerm a A b B z k‖ ≤ ‖foxWrightTerm a A b B (R' : ℂ) k‖ := by
        simp only [foxWrightTerm_def, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hR']
        gcongr
      exact hterm_mono.trans
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h))]
      have hk_ge : K₀ ≤ k := Nat.not_lt.mp hk
      have hkK : K ≤ k := (le_max_left K K₁).trans hk_ge
      have hkK1 : K₁ ≤ k := (le_max_right K K₁).trans hk_ge
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hK1) hkK)
      have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (hK1.trans hkK)
      have hbase_le : Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
          (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1)) ≤ ε := by
        have hstep1 : Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
            (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1)) ≤
            M / (k : ℝ) ^ (foxWrightDelta A B) := by
          dsimp [M]
          rw [hΔ_eq]
          have h1 : Real.exp (foxWrightDelta A B) * ‖z‖ /
              (foxWrightRadius A B * (k : ℝ) ^ (foxWrightDelta A B)) ≤
              Real.exp (foxWrightDelta A B) * R' /
                (foxWrightRadius A B * (k : ℝ) ^ (foxWrightDelta A B)) := by
            gcongr
          calc
            Real.exp (foxWrightDelta A B) * ‖z‖ /
                (foxWrightRadius A B * (k : ℝ) ^ (foxWrightDelta A B))
                ≤ Real.exp (foxWrightDelta A B) * R' /
                    (foxWrightRadius A B * (k : ℝ) ^ (foxWrightDelta A B)) := h1
            _ = Real.exp (foxWrightDelta A B) * R' / foxWrightRadius A B /
                  (k : ℝ) ^ (foxWrightDelta A B) := by ring
        refine hstep1.trans ?_
        have hdist := hK₁ k hkK1
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg hM_nn (rpow_nonneg hk_pos.le _))] at hdist
        exact hdist.le
      have hpow_le : (k : ℝ) ^ α ≤ ((2 : ℝ) ^ N) ^ k := by
        have hk_le_two : (k : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        calc
          (k : ℝ) ^ α ≤ (k : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge_one hN
          _ = (k : ℝ) ^ N := Real.rpow_natCast (k : ℝ) N
          _ ≤ ((2 : ℝ) ^ k) ^ N := pow_le_pow_left₀ hk_pos.le hk_le_two N
          _ = ((2 : ℝ) ^ N) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      have hbase_nn : 0 ≤ Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
          (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1)) := by
        positivity
      calc
        ‖foxWrightTerm a A b B z k‖
            ≤ c₂ * (k : ℝ) ^ α *
                (Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
                  (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1))) ^ k :=
              (hbounds k z hkK).2
        _ ≤ c₂ * ((2 : ℝ) ^ N) ^ k * ε ^ k := by
              gcongr
        _ = c₂ * (((2 : ℝ) ^ N) * ε) ^ k := by rw [mul_pow]; ring
        _ = c₂ * (1 / 2 : ℝ) ^ k := by
              dsimp [ε]
              have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
              field_simp [h2N]

end Papers.arxiv_2602_23764
