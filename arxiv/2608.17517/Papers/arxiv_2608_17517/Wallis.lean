module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shisheng Li, "Asymptotics of the Tchoukaillon array and a conjecture of Beluhov",
arXiv:2608.17517v1, https://arxiv.org/abs/2608.17517. Original paper copyright (c) 2026
Shisheng Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Wallis Modes, Smooth Profile, and Limiting Density for the Tchoukaillon Array

This file formalizes the reciprocal Wallis partner `wallisModeW m = 1 / (2 * m * c_m)` built on
the canonical sequence `Real.centralBinomHalf m = m.centralBinom / 4 ^ m`, the closed-form solution
`(tchoukaillonProfileR i j m, tchoukaillonProfileS i j m)` of the error-free linear width system
for the Tchoukaillon array, the sharp two-sided Wallis inequalities and asymptotic expansions for
`Real.centralBinomHalf` and `wallisModeW`, the linear square-root main term
`tchoukaillonLinear i j`, the explicit profile bracketing inequalities, the uniform scaled
smooth-profile bound `abs_sqrt_mul_tchoukaillonProfileR_sub_le`, and the limiting density
`tchoukaillonDensity α` along rays `i / N = α`.

## Main declarations

* `Papers.arxiv_2608_17517.wallisModeW`, `Papers.arxiv_2608_17517.two_mul_centralBinomHalf`,
  `Papers.arxiv_2608_17517.wallisModeW_succ`, `Papers.arxiv_2608_17517.wallisModeW_eq_prod`:
  the reciprocal Wallis partner `w_m = 1 / (2 * m * Real.centralBinomHalf m)` and its recurrences.
* `Papers.arxiv_2608_17517.tchoukaillonProfileR`,
  `Papers.arxiv_2608_17517.tchoukaillonProfileS`,
  `Papers.arxiv_2608_17517.tchoukaillonProfileR_eq_sum`,
  `Papers.arxiv_2608_17517.tchoukaillonProfileS_eq_sum`,
  `Papers.arxiv_2608_17517.eq_tchoukaillonProfile_of_system`: existence and uniqueness of the
  solution to the error-free lower-triangular width system.
* `Papers.arxiv_2608_17517.centralBinomHalf_gt`, `Papers.arxiv_2608_17517.centralBinomHalf_lt`:
  strict two-sided Wallis bounds `1 / √(π * (m + 1 / 2)) < c_m` and `c_m < 1 / √(π * m)`.
* `Papers.arxiv_2608_17517.centralBinomHalf_asymptotic`,
  `Papers.arxiv_2608_17517.wallisModeW_asymptotic`,
  `Papers.arxiv_2608_17517.centralBinomHalf_mul_sqrt_sub_one_isBigO`,
  `Papers.arxiv_2608_17517.wallisModeW_mul_sqrt_sub_one_isBigO`: asymptotic expansions of
  `Real.centralBinomHalf` and `wallisModeW` with `O(m ^ (-3 / 2))` additive and `O(m⁻¹)` relative
  errors.
* `Papers.arxiv_2608_17517.tchoukaillonLinear`,
  `Papers.arxiv_2608_17517.div_sqrt_pi_lt_tchoukaillonProfileR`,
  `Papers.arxiv_2608_17517.div_sqrt_pi_lt_tchoukaillonProfileS`,
  `Papers.arxiv_2608_17517.tchoukaillonLinear_lt_sqrt_mul_tchoukaillonProfileR`,
  `Papers.arxiv_2608_17517.sqrt_mul_tchoukaillonProfileR_sub_lt`,
  `Papers.arxiv_2608_17517.abs_sqrt_mul_tchoukaillonProfileR_sub_le`: explicit bracketing and
  uniform expansion bounds around `tchoukaillonLinear i j`.
* `Papers.arxiv_2608_17517.tchoukaillonDensity`,
  `Papers.arxiv_2608_17517.sqrt_tchoukaillonDensity`,
  `Papers.arxiv_2608_17517.mul_tchoukaillonDensity_div`: the limiting density
  `C(α) = (2 + (π - 2) * α) ^ 2 / (4 * π)` and its linear square-root law.

## Source correspondence

* `sec:wallis`, `eq:cw`: `Real.centralBinomHalf`, `wallisModeW`, `two_mul_centralBinomHalf`,
  `wallisModeW_eq_inv_odd`, `wallisModeW_succ`, `wallisModeW_eq_prod`.
* `eq:barsys`, `lem:modes`, `eq:modes`: `tchoukaillonProfileR`, `tchoukaillonProfileS`,
  `tchoukaillonProfileR_eq_sum`, `tchoukaillonProfileS_eq_sum`,
  `eq_tchoukaillonProfile_of_system`, `tchoukaillonProfileR_three_ge`.
* `eq:wallisasy`: `centralBinomHalf_asymptotic`, `centralBinomHalf_mul_sqrt_sub_one_isBigO`,
  `wallisModeW_asymptotic`, `wallisModeW_mul_sqrt_sub_one_isBigO`.
* `eq:sqrtprofile`: `abs_sqrt_mul_tchoukaillonProfileR_sub_le`.
* `eq:Cdef`, `eq:sqrtlaw`: `tchoukaillonDensity`, `sqrt_tchoukaillonDensity_zero`,
  `sqrt_tchoukaillonDensity_one`, `sqrt_tchoukaillonDensity`, `mul_tchoukaillonDensity_div`.
* `sec:sqrt`, `eq:sqrtmain`, `eq:wallistwo`, `eq:profilebracket`: `centralBinomHalf_gt`,
  `centralBinomHalf_lt`, `tchoukaillonLinear`, `tchoukaillonLinear_eq_blend`,
  `tchoukaillonLinear_sq`, `tchoukaillonLinear_le_mul_N`, `tchoukaillonLinear_lt_N`,
  `div_sqrt_pi_lt_tchoukaillonProfileR`, `div_sqrt_pi_lt_tchoukaillonProfileS`,
  `tchoukaillonLinear_lt_sqrt_mul_tchoukaillonProfileR`, `sqrt_mul_tchoukaillonProfileR_sub_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17517

open scoped BigOperators Asymptotics

/-! ### The two Wallis modes -/

/-- Symmetric product form `2 m c_m = (2 m - 1) c_{m - 1}` for `1 ≤ m`. -/
theorem two_mul_centralBinomHalf {m : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℝ) * Real.centralBinomHalf m =
      (2 * (m : ℝ) - 1) * Real.centralBinomHalf (m - 1) := by
  rcases m with _ | k
  · omega
  rw [add_tsub_cancel_right]
  have h := Real.two_mul_succ_mul_centralBinomHalf_succ k
  push_cast at h ⊢
  linarith

/-- The reciprocal Wallis partner `w_m = 1 / (2 m c_m)`. -/
noncomputable def wallisModeW (m : ℕ) : ℝ :=
  1 / (2 * (m : ℝ) * Real.centralBinomHalf m)

/-- Definitional unfolding of `wallisModeW`. -/
theorem wallisModeW_def (m : ℕ) :
    wallisModeW m = 1 / (2 * (m : ℝ) * Real.centralBinomHalf m) := by
  rfl

/-- At `m = 1`, the reciprocal Wallis mode equals `1`. -/
@[simp]
theorem wallisModeW_one : wallisModeW 1 = 1 := by
  rw [wallisModeW_def, Nat.cast_one, Real.centralBinomHalf_one]
  norm_num

/-- At `m = 3`, the reciprocal Wallis mode equals `8 / 15`. -/
theorem wallisModeW_three : wallisModeW 3 = 8 / 15 := by
  have hc3 : Real.centralBinomHalf 3 = 5 / 16 := by
    have hsucc := Real.centralBinomHalf_succ 2
    rw [Real.centralBinomHalf_two] at hsucc
    norm_num at hsucc ⊢
    exact hsucc
  rw [wallisModeW_def, hc3]
  norm_num

/-- For `1 ≤ m`, the reciprocal Wallis mode `wallisModeW m` is strictly positive. -/
theorem wallisModeW_pos {m : ℕ} (hm : 1 ≤ m) : 0 < wallisModeW m := by
  rw [wallisModeW_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_pos : 0 < Real.centralBinomHalf m := Real.centralBinomHalf_pos m
  positivity

/-- Alternative reciprocal formula `w_m = 1 / ((2 m - 1) c_{m - 1})` for `1 ≤ m`. -/
theorem wallisModeW_eq_inv_odd {m : ℕ} (hm : 1 ≤ m) :
    wallisModeW m = 1 / ((2 * (m : ℝ) - 1) * Real.centralBinomHalf (m - 1)) := by
  rw [wallisModeW_def, two_mul_centralBinomHalf hm]

/-- Step recurrence `w_{m + 1} = (2 m / (2 m + 1)) w_m` for `1 ≤ m`. -/
theorem wallisModeW_succ {m : ℕ} (hm : 1 ≤ m) :
    wallisModeW (m + 1) = (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) * wallisModeW m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_pos : 0 < Real.centralBinomHalf m := Real.centralBinomHalf_pos m
  have hodd_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [wallisModeW_eq_inv_odd (by omega), add_tsub_cancel_right, wallisModeW_def]
  push_cast
  rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]
  field_simp

/-- Product representation `w_m = ∏_{r = 1}^{m - 1} (2 r) / (2 r + 1)` for `1 ≤ m`. -/
theorem wallisModeW_eq_prod {m : ℕ} (hm : 1 ≤ m) :
    wallisModeW m = ∏ r ∈ Finset.Icc 1 (m - 1), (2 * (r : ℝ)) / (2 * (r : ℝ) + 1) := by
  rcases m with _ | k
  · omega
  clear hm
  rw [add_tsub_cancel_right]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wallisModeW_succ (by omega), ih, Finset.prod_Icc_succ_top (by omega), mul_comm]

/-! ### Error-free width profile system -/

/-- The error-free smooth profile `\bar R_m = (j + 1) c_{m - 1} + i w_m` at level `m`. -/
noncomputable def tchoukaillonProfileR (i j m : ℕ) : ℝ :=
  ((j : ℝ) + 1) * Real.centralBinomHalf (m - 1) + (i : ℝ) * wallisModeW m

/-- The error-free smooth profile `\bar S_m = (j + 1) c_m + i w_m` at level `m`. -/
noncomputable def tchoukaillonProfileS (i j m : ℕ) : ℝ :=
  ((j : ℝ) + 1) * Real.centralBinomHalf m + (i : ℝ) * wallisModeW m

/-- Definitional unfolding of `tchoukaillonProfileR`. -/
theorem tchoukaillonProfileR_def (i j m : ℕ) :
    tchoukaillonProfileR i j m =
      ((j : ℝ) + 1) * Real.centralBinomHalf (m - 1) + (i : ℝ) * wallisModeW m := by
  rfl

/-- Definitional unfolding of `tchoukaillonProfileS`. -/
theorem tchoukaillonProfileS_def (i j m : ℕ) :
    tchoukaillonProfileS i j m =
      ((j : ℝ) + 1) * Real.centralBinomHalf m + (i : ℝ) * wallisModeW m := by
  rfl

/-- At level `m = 1`, the error-free smooth profile `\bar R_1` equals `i + j + 1`. -/
@[simp]
theorem tchoukaillonProfileR_one (i j : ℕ) :
    tchoukaillonProfileR i j 1 = ((i + j + 1 : ℕ) : ℝ) := by
  rw [tchoukaillonProfileR_def]
  simp only [tsub_self, Real.centralBinomHalf_zero, mul_one, wallisModeW_one]
  push_cast
  ring

/-- First equation of the error-free width system:
`(2 m - 1) \bar R_m = (i + j + 1) + ∑_{r = 1}^{m - 1} \bar S_r` for `1 ≤ m`. -/
theorem tchoukaillonProfileR_eq_sum {i j m : ℕ} (hm : 1 ≤ m) :
    (2 * (m : ℝ) - 1) * tchoukaillonProfileR i j m =
      ((i + j + 1 : ℕ) : ℝ) + ∑ r ∈ Finset.Icc 1 (m - 1), tchoukaillonProfileS i j r := by
  rcases m with _ | k
  · omega
  clear hm
  rw [add_tsub_cancel_right]
  induction k with
  | zero =>
    rw [zero_add, tchoukaillonProfileR_one,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    push_cast
    ring
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih]
    have hc := two_mul_centralBinomHalf (m := k + 1) (by omega)
    have hw := wallisModeW_succ (m := k + 1) (by omega)
    have hden : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hw' : (2 * ((k + 1 : ℕ) : ℝ) + 1) * wallisModeW (k + 1 + 1) =
        2 * ((k + 1 : ℕ) : ℝ) * wallisModeW (k + 1) := by
      rw [hw]
      field_simp
    rw [tchoukaillonProfileR_def, tchoukaillonProfileR_def, tchoukaillonProfileS_def]
    simp only [add_tsub_cancel_right] at hc ⊢
    push_cast at hc hw' ⊢
    calc
      (2 * ((k : ℝ) + 1 + 1) - 1) *
          (((j : ℝ) + 1) * Real.centralBinomHalf (k + 1) + (i : ℝ) * wallisModeW (k + 1 + 1))
        = ((j : ℝ) + 1) * (2 * ((k : ℝ) + 1) * Real.centralBinomHalf (k + 1) +
            Real.centralBinomHalf (k + 1)) +
          (i : ℝ) * ((2 * ((k : ℝ) + 1) + 1) * wallisModeW (k + 1 + 1)) := by ring
      _ = ((j : ℝ) + 1) * ((2 * ((k : ℝ) + 1) - 1) * Real.centralBinomHalf k +
            Real.centralBinomHalf (k + 1)) +
          (i : ℝ) * (2 * ((k : ℝ) + 1) * wallisModeW (k + 1)) := by rw [hc, hw']
      _ = (2 * ((k : ℝ) + 1) - 1) *
            (((j : ℝ) + 1) * Real.centralBinomHalf k + (i : ℝ) * wallisModeW (k + 1)) +
          (((j : ℝ) + 1) * Real.centralBinomHalf (k + 1) + (i : ℝ) * wallisModeW (k + 1)) := by
          ring

/-- Second equation of the error-free width system:
`2 m \bar S_m = i + ∑_{r = 1}^m \bar R_r` for `1 ≤ m`. -/
theorem tchoukaillonProfileS_eq_sum {i j m : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℝ) * tchoukaillonProfileS i j m =
      (i : ℝ) + ∑ r ∈ Finset.Icc 1 m, tchoukaillonProfileR i j r := by
  rcases m with _ | k
  · omega
  clear hm
  induction k with
  | zero =>
    rw [zero_add, Finset.Icc_self, Finset.sum_singleton, tchoukaillonProfileR_one,
      tchoukaillonProfileS_def, Real.centralBinomHalf_one, wallisModeW_one]
    push_cast
    ring
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih]
    have hc := two_mul_centralBinomHalf (m := k + 1 + 1) (by omega)
    have hw := wallisModeW_succ (m := k + 1) (by omega)
    have hden : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hw' : 2 * ((k + 1 : ℕ) : ℝ) * wallisModeW (k + 1) =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * wallisModeW (k + 1 + 1) := by
      rw [hw]
      field_simp
    rw [tchoukaillonProfileS_def, tchoukaillonProfileS_def, tchoukaillonProfileR_def]
    simp only [add_tsub_cancel_right] at hc ⊢
    push_cast at hc hw' ⊢
    calc
      2 * ((k : ℝ) + 1 + 1) *
          (((j : ℝ) + 1) * Real.centralBinomHalf (k + 1 + 1) + (i : ℝ) * wallisModeW (k + 1 + 1))
        = ((j : ℝ) + 1) * (2 * ((k : ℝ) + 1 + 1) * Real.centralBinomHalf (k + 1 + 1)) +
          (i : ℝ) * ((2 * ((k : ℝ) + 1) + 1) * wallisModeW (k + 1 + 1) +
            wallisModeW (k + 1 + 1)) := by ring
      _ = ((j : ℝ) + 1) * ((2 * ((k : ℝ) + 1 + 1) - 1) * Real.centralBinomHalf (k + 1)) +
          (i : ℝ) * (2 * ((k : ℝ) + 1) * wallisModeW (k + 1) +
            wallisModeW (k + 1 + 1)) := by rw [hc, hw']
      _ = 2 * ((k : ℝ) + 1) *
            (((j : ℝ) + 1) * Real.centralBinomHalf (k + 1) + (i : ℝ) * wallisModeW (k + 1)) +
          (((j : ℝ) + 1) * Real.centralBinomHalf (k + 1) +
            (i : ℝ) * wallisModeW (k + 1 + 1)) := by ring

/-- Any pair of sequences `(Rbar, Sbar)` satisfying the error-free lower-triangular width system
coincides with `(tchoukaillonProfileR i j, tchoukaillonProfileS i j)` for all `1 ≤ m`. -/
theorem eq_tchoukaillonProfile_of_system {i j : ℕ} {Rbar Sbar : ℕ → ℝ}
    (hR : ∀ m : ℕ, 1 ≤ m →
      (2 * (m : ℝ) - 1) * Rbar m =
        ((i + j + 1 : ℕ) : ℝ) + ∑ r ∈ Finset.Icc 1 (m - 1), Sbar r)
    (hS : ∀ m : ℕ, 1 ≤ m →
      2 * (m : ℝ) * Sbar m = (i : ℝ) + ∑ r ∈ Finset.Icc 1 m, Rbar r)
    {m : ℕ} (hm : 1 ≤ m) :
    Rbar m = tchoukaillonProfileR i j m ∧ Sbar m = tchoukaillonProfileS i j m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hodd_ne : (2 * (m : ℝ) - 1) ≠ 0 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith
    have heven_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    have hsumS : ∑ r ∈ Finset.Icc 1 (m - 1), Sbar r =
        ∑ r ∈ Finset.Icc 1 (m - 1), tchoukaillonProfileS i j r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      exact (ih r (by omega) hr.1).2
    have hRm : Rbar m = tchoukaillonProfileR i j m := by
      apply mul_left_cancel₀ hodd_ne
      rw [hR m hm, hsumS, ← tchoukaillonProfileR_eq_sum hm]
    have hsumR : ∑ r ∈ Finset.Icc 1 m, Rbar r =
        ∑ r ∈ Finset.Icc 1 m, tchoukaillonProfileR i j r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact hRm
      · exact (ih r hlt hr.1).1
    have hSm : Sbar m = tchoukaillonProfileS i j m := by
      apply mul_left_cancel₀ heven_ne
      rw [hS m hm, hsumR, ← tchoukaillonProfileS_eq_sum hm]
    exact ⟨hRm, hSm⟩

/-- At level `m = 3`, the smooth profile satisfies `\bar R_3 ≥ (3 / 8) (i + j + 1)`. -/
theorem tchoukaillonProfileR_three_ge (i j : ℕ) :
    (3 : ℝ) / 8 * ((i + j + 1 : ℕ) : ℝ) ≤ tchoukaillonProfileR i j 3 := by
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  rw [tchoukaillonProfileR_def, show (3 : ℕ) - 1 = 2 from rfl,
    Real.centralBinomHalf_two, wallisModeW_three]
  push_cast
  linarith

/-! ### Two-sided Wallis bounds and asymptotics -/

/-- Strict lower Wallis bound `1 / √(π (m + 1 / 2)) < c_m` for every `m : ℕ`. -/
theorem centralBinomHalf_gt (m : ℕ) :
    1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) < Real.centralBinomHalf m := by
  rw [Real.centralBinomHalf_def, lt_div_iff₀ (by positivity), one_div_mul_eq_div]
  exact Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom m

/-- Strict upper Wallis bound `c_m < 1 / √(π m)` for `1 ≤ m`. -/
theorem centralBinomHalf_lt {m : ℕ} (hm : 1 ≤ m) :
    Real.centralBinomHalf m < 1 / Real.sqrt (Real.pi * (m : ℝ)) := by
  rw [Real.centralBinomHalf_def, div_lt_iff₀ (by positivity), one_div_mul_eq_div]
  exact Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hm

private lemma sqrt_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩

private lemma sqrt_one_add_lt {x : ℝ} (hx : 0 < x) : Real.sqrt (1 + x) < 1 + x :=
  (Real.sqrt_lt' (by linarith)).mpr (by nlinarith [sq_pos_of_pos hx])

private lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ) / 2) = 1 / (x * Real.sqrt x) := by
  rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hx.le,
    show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow, one_div]

private lemma centralBinomHalf_mul_sqrt_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 - 1 / (m : ℝ) < Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) ∧
      Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) < 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hrad : 0 < Real.pi * (m : ℝ) := mul_pos Real.pi_pos hm_pos
  have hrad_half : 0 < Real.pi * ((m : ℝ) + 1 / 2) := by positivity
  have hupper : Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) < 1 := by
    have hlt := mul_lt_mul_of_pos_right (centralBinomHalf_lt hm) (Real.sqrt_pos.mpr hrad)
    rwa [one_div_mul_cancel (Real.sqrt_pos.mpr hrad).ne'] at hlt
  have hlower : 1 - 1 / (m : ℝ) < Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) := by
    have hgt := mul_lt_mul_of_pos_right (centralBinomHalf_gt m) (Real.sqrt_pos.mpr hrad)
    have hpoly : (1 - 1 / (m : ℝ)) ^ 2 <
        (1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) * Real.sqrt (Real.pi * (m : ℝ))) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hrad_half.le, Real.sq_sqrt hrad.le,
        one_div_mul_eq_div, lt_div_iff₀ hrad_half]
      have hdiff :
          Real.pi * (m : ℝ) - (1 - 1 / (m : ℝ)) ^ 2 * (Real.pi * ((m : ℝ) + 1 / 2)) =
            Real.pi * (3 * (m : ℝ) ^ 2 - 1) / (2 * (m : ℝ) ^ 2) := by
        field_simp
        ring
      have hnum : 0 < Real.pi * (3 * (m : ℝ) ^ 2 - 1) / (2 * (m : ℝ) ^ 2) := by
        refine div_pos (mul_pos Real.pi_pos ?_) (by positivity)
        nlinarith
      linarith
    have hstep : 1 - 1 / (m : ℝ) <
        1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) * Real.sqrt (Real.pi * (m : ℝ)) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hpoly
    exact hstep.trans hgt
  exact ⟨hlower, hupper⟩

/-- Multiplicative asymptotic form `c_m √(π m) - 1 = O(m⁻¹)` as `m → ∞`. -/
theorem centralBinomHalf_mul_sqrt_sub_one_isBigO :
    (fun m : ℕ ↦ Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) - 1) =O[Filter.atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨hlow, hup⟩ := centralBinomHalf_mul_sqrt_bounds hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (inv_pos.mpr hm_pos),
    abs_le, ← one_div]
  constructor <;> linarith

/-- Additive Wallis asymptotic `c_m - 1 / √(π m) = O(m ^ (-3 / 2))` as `m → ∞`. -/
theorem centralBinomHalf_asymptotic :
    (fun m : ℕ ↦ Real.centralBinomHalf m - 1 / Real.sqrt (Real.pi * (m : ℝ))) =O[Filter.atTop]
      (fun m : ℕ ↦ ((m : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound (1 / Real.sqrt Real.pi) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrad : 0 < Real.pi * (m : ℝ) := mul_pos Real.pi_pos hm_pos
  have hinv_pos : 0 < 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) :=
    one_div_pos.mpr (mul_pos hm_pos hsqrt_m)
  obtain ⟨hlow, hup⟩ := centralBinomHalf_mul_sqrt_bounds hm
  have habs_rel :
      |Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) - 1| ≤ 1 / (m : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hrew : Real.centralBinomHalf m - 1 / Real.sqrt (Real.pi * (m : ℝ)) =
      (Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) - 1) /
        Real.sqrt (Real.pi * (m : ℝ)) := by
    have hne : Real.sqrt (Real.pi * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrew, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr hrad), rpow_neg_three_halves hm_pos, abs_of_pos hinv_pos]
  calc
    |Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) - 1| /
        Real.sqrt (Real.pi * (m : ℝ))
      ≤ (1 / (m : ℝ)) / Real.sqrt (Real.pi * (m : ℝ)) :=
        div_le_div_of_nonneg_right habs_rel (Real.sqrt_pos.mpr hrad).le
    _ = (1 / (m : ℝ)) / (Real.sqrt Real.pi * Real.sqrt (m : ℝ)) := by
        rw [Real.sqrt_mul Real.pi_pos.le]
    _ = 1 / Real.sqrt Real.pi * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by ring

private lemma wallisModeW_mul_sqrt_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 < wallisModeW m * (2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi) ∧
      wallisModeW m * (2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi) ≤ 1 + 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc_pos : 0 < Real.centralBinomHalf m := Real.centralBinomHalf_pos m
  have hident : wallisModeW m * (2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi) =
      1 / (Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ))) := by
    rw [wallisModeW_def, Real.sqrt_mul Real.pi_pos.le]
    field_simp
    exact Real.sq_sqrt hm_pos.le
  rw [hident]
  have hprod_pos : 0 < Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) := by positivity
  constructor
  · rw [one_lt_div hprod_pos]
    exact (centralBinomHalf_mul_sqrt_bounds hm).2
  · have hgt := centralBinomHalf_gt m
    have hrad_half : 0 < Real.pi * ((m : ℝ) + 1 / 2) := by positivity
    have hrad : 0 < Real.pi * (m : ℝ) := mul_pos Real.pi_pos hm_pos
    have hlow : Real.sqrt (Real.pi * (m : ℝ)) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) <
        Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ)) := by
      simpa [div_eq_inv_mul, mul_comm] using
        mul_lt_mul_of_pos_right hgt (Real.sqrt_pos.mpr hrad)
    have hrec : 1 / (Real.centralBinomHalf m * Real.sqrt (Real.pi * (m : ℝ))) <
        Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) / Real.sqrt (Real.pi * (m : ℝ)) := by
      have hquot_pos :
          0 < Real.sqrt (Real.pi * (m : ℝ)) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
        positivity
      have := one_div_lt_one_div_of_lt hquot_pos hlow
      simpa [one_div_div] using this
    have hratio : Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) / Real.sqrt (Real.pi * (m : ℝ)) =
        Real.sqrt (1 + 1 / (2 * (m : ℝ))) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp
    exact (hrec.trans_eq hratio).le.trans (sqrt_one_add_le (by positivity))

private lemma sqrt_pi_div_two_lt_sqrt_mul_wallisModeW {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt Real.pi / 2 < Real.sqrt (m : ℝ) * wallisModeW m := by
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hbound := (wallisModeW_mul_sqrt_bounds hm).1
  have hmul := mul_lt_mul_of_pos_left hbound (by positivity : 0 < Real.sqrt Real.pi / 2)
  have hrew : Real.sqrt Real.pi / 2 *
      (wallisModeW m * (2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi)) =
      Real.sqrt (m : ℝ) * wallisModeW m := by
    field_simp
  linarith

/-- Multiplicative asymptotic form `w_m (2 √m / √π) - 1 = O(m⁻¹)` as `m → ∞`. -/
theorem wallisModeW_mul_sqrt_sub_one_isBigO :
    (fun m : ℕ ↦ wallisModeW m * (2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi) - 1) =O[Filter.atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨hlow, hup⟩ := wallisModeW_mul_sqrt_bounds hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlow),
    abs_of_pos (inv_pos.mpr hm_pos)]
  have hrew : 1 / 2 * ((m : ℝ))⁻¹ = 1 / (2 * (m : ℝ)) := by ring
  linarith

/-- Additive Wallis asymptotic `w_m - √π / (2 √m) = O(m ^ (-3 / 2))` as `m → ∞`. -/
theorem wallisModeW_asymptotic :
    (fun m : ℕ ↦ wallisModeW m - Real.sqrt Real.pi / (2 * Real.sqrt (m : ℝ))) =O[Filter.atTop]
      (fun m : ℕ ↦ ((m : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt Real.pi / 4) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hinv_pos : 0 < 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) :=
    one_div_pos.mpr (mul_pos hm_pos hsqrt_m)
  obtain ⟨hlow, hup⟩ := wallisModeW_mul_sqrt_bounds hm
  have hrew : wallisModeW m - Real.sqrt Real.pi / (2 * Real.sqrt (m : ℝ)) =
      Real.sqrt Real.pi / (2 * Real.sqrt (m : ℝ)) *
        (wallisModeW m * (2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi) - 1) := by
    field_simp
  have hpos_diff : 0 < wallisModeW m - Real.sqrt Real.pi / (2 * Real.sqrt (m : ℝ)) := by
    rw [hrew]
    exact mul_pos (by positivity) (sub_pos.mpr hlow)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos_diff,
    rpow_neg_three_halves hm_pos, abs_of_pos hinv_pos, hrew]
  calc
    Real.sqrt Real.pi / (2 * Real.sqrt (m : ℝ)) *
        (wallisModeW m * (2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi) - 1)
      ≤ Real.sqrt Real.pi / (2 * Real.sqrt (m : ℝ)) * (1 / (2 * (m : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = Real.sqrt Real.pi / 4 * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by ring

/-! ### Square-root linear main term and profile bracket -/

private lemma sqrt_pi_gt_one : 1 < Real.sqrt Real.pi := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])

private lemma sqrt_pi_lt_two : Real.sqrt Real.pi < 2 :=
  (Real.sqrt_lt' zero_lt_two).mpr (by linarith [Real.pi_lt_four])

private lemma inv_sqrt_pi_lt_sqrt_pi_div_two : 1 / Real.sqrt Real.pi < Real.sqrt Real.pi / 2 := by
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [div_lt_div_iff₀ hsqrt_pi zero_lt_two, one_mul, ← sq, Real.sq_sqrt Real.pi_pos.le]
  linarith [Real.pi_gt_three]

/-- The linear square-root main term `L_{i, j} = (π i + 2 j + 2) / (2 √π)`. -/
noncomputable def tchoukaillonLinear (i j : ℕ) : ℝ :=
  (Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2) / (2 * Real.sqrt Real.pi)

/-- Definitional unfolding of `tchoukaillonLinear`. -/
theorem tchoukaillonLinear_def (i j : ℕ) :
    tchoukaillonLinear i j = (Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2) / (2 * Real.sqrt Real.pi) := by
  rfl

/-- Decomposition of `tchoukaillonLinear i j` into the column and row edge rates:
`L_{i, j} = i √π / 2 + (j + 1) / √π`. -/
theorem tchoukaillonLinear_eq_blend (i j : ℕ) :
    tchoukaillonLinear i j =
      (i : ℝ) * Real.sqrt Real.pi / 2 + ((j : ℝ) + 1) / Real.sqrt Real.pi := by
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [tchoukaillonLinear_def]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

/-- Square of the linear main term: `L_{i, j}^2 = (π i + 2 j + 2)^2 / (4 π)`. -/
theorem tchoukaillonLinear_sq (i j : ℕ) :
    tchoukaillonLinear i j ^ 2 = (Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi) := by
  rw [tchoukaillonLinear_def, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

/-- `tchoukaillonLinear i j` is strictly positive for all `i, j : ℕ`. -/
theorem tchoukaillonLinear_pos (i j : ℕ) : 0 < tchoukaillonLinear i j := by
  rw [tchoukaillonLinear_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Upper bound `L_{i, j} ≤ (√π / 2) (i + j + 1)` in terms of `N = i + j + 1`. -/
theorem tchoukaillonLinear_le_mul_N (i j : ℕ) :
    tchoukaillonLinear i j ≤ Real.sqrt Real.pi / 2 * ((i + j + 1 : ℕ) : ℝ) := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hcmp := (inv_sqrt_pi_lt_sqrt_pi_div_two).le
  rw [tchoukaillonLinear_eq_blend]
  push_cast
  have hj' : ((j : ℝ) + 1) / Real.sqrt Real.pi ≤ ((j : ℝ) + 1) * (Real.sqrt Real.pi / 2) := by
    simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hcmp hj.le
  linarith

/-- Strict upper bound `L_{i, j} < i + j + 1`. -/
theorem tchoukaillonLinear_lt_N (i j : ℕ) :
    tchoukaillonLinear i j < ((i + j + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < ((i + j + 1 : ℕ) : ℝ) := by positivity
  calc
    tchoukaillonLinear i j ≤ Real.sqrt Real.pi / 2 * ((i + j + 1 : ℕ) : ℝ) :=
      tchoukaillonLinear_le_mul_N i j
    _ < 1 * ((i + j + 1 : ℕ) : ℝ) := by
      refine mul_lt_mul_of_pos_right ?_ hN
      linarith [sqrt_pi_lt_two]
    _ = ((i + j + 1 : ℕ) : ℝ) := one_mul _

/-- Strict lower bound `L_{i, j} < √m \bar R_m` for the scaled profile at levels `2 ≤ m`. -/
theorem tchoukaillonLinear_lt_sqrt_mul_tchoukaillonProfileR {i j m : ℕ} (hm : 2 ≤ m) :
    tchoukaillonLinear i j < Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc_term : 1 / Real.sqrt Real.pi < Real.sqrt (m : ℝ) * Real.centralBinomHalf (m - 1) := by
    have hgt := mul_lt_mul_of_pos_left (centralBinomHalf_gt (m - 1)) hsqrt_m
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) - 1 / 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hm_half : 0 < (m : ℝ) - 1 / 2 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
      linarith
    have hlt_sqrt : Real.sqrt ((m : ℝ) - 1 / 2) < Real.sqrt (m : ℝ) :=
      Real.sqrt_lt_sqrt hm_half.le (by linarith)
    have hquot : 1 / Real.sqrt Real.pi <
        Real.sqrt (m : ℝ) * (1 / Real.sqrt (Real.pi * (((m - 1 : ℕ) : ℝ) + 1 / 2))) := by
      rw [hcast, Real.sqrt_mul Real.pi_pos.le, mul_one_div,
        div_lt_div_iff₀ hsqrt_pi (mul_pos hsqrt_pi (Real.sqrt_pos.mpr hm_half))]
      nlinarith
    exact hquot.trans hgt
  have hw_term := sqrt_pi_div_two_lt_sqrt_mul_wallisModeW (m := m) (by omega)
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj_lt : ((j : ℝ) + 1) / Real.sqrt Real.pi <
      ((j : ℝ) + 1) * (Real.sqrt (m : ℝ) * Real.centralBinomHalf (m - 1)) := by
    simpa [div_eq_mul_inv, one_div] using mul_lt_mul_of_pos_left hc_term hj
  have hi_le : (i : ℝ) * Real.sqrt Real.pi / 2 ≤
      (i : ℝ) * (Real.sqrt (m : ℝ) * wallisModeW m) := by
    have := mul_le_mul_of_nonneg_left hw_term.le hi
    linarith
  have hexp : Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m =
      ((j : ℝ) + 1) * (Real.sqrt (m : ℝ) * Real.centralBinomHalf (m - 1)) +
        (i : ℝ) * (Real.sqrt (m : ℝ) * wallisModeW m) := by
    rw [tchoukaillonProfileR_def]
    ring
  rw [tchoukaillonLinear_eq_blend, hexp]
  linarith

/-- Lower profile bound `(i + j + 1) / √(π m) < \bar R_m` for `2 ≤ m`. -/
theorem div_sqrt_pi_lt_tchoukaillonProfileR {i j m : ℕ} (hm : 2 ≤ m) :
    ((i + j + 1 : ℕ) : ℝ) / Real.sqrt (Real.pi * (m : ℝ)) < tchoukaillonProfileR i j m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hN_le_L : ((i + j + 1 : ℕ) : ℝ) / Real.sqrt Real.pi ≤ tchoukaillonLinear i j := by
    have h2i : 2 * (i : ℝ) ≤ Real.pi * (i : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (Nat.cast_nonneg i)
    have hnum : 2 * ((i + j + 1 : ℕ) : ℝ) ≤ Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2 := by
      push_cast
      linarith
    rw [tchoukaillonLinear_def,
      show ((i + j + 1 : ℕ) : ℝ) / Real.sqrt Real.pi =
        (2 * ((i + j + 1 : ℕ) : ℝ)) / (2 * Real.sqrt Real.pi) by field_simp]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hlt := hN_le_L.trans_lt (tchoukaillonLinear_lt_sqrt_mul_tchoukaillonProfileR hm)
  rw [Real.sqrt_mul Real.pi_pos.le, div_lt_iff₀ (mul_pos hsqrt_pi hsqrt_m)]
  rw [div_lt_iff₀ hsqrt_pi] at hlt
  linarith

/-- Lower profile bound `(i + j + 1) / √(π (m + 1 / 2)) < \bar S_m` for `1 ≤ m`. -/
theorem div_sqrt_pi_lt_tchoukaillonProfileS {i j m : ℕ} (hm : 1 ≤ m) :
    ((i + j + 1 : ℕ) : ℝ) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) <
      tchoukaillonProfileS i j m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrad_half : 0 < Real.pi * ((m : ℝ) + 1 / 2) := by positivity
  have hsqrt_half : 0 < Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := Real.sqrt_pos.mpr hrad_half
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hj_lt : ((j : ℝ) + 1) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) <
      ((j : ℝ) + 1) * Real.centralBinomHalf m := by
    have hj : 0 < (j : ℝ) + 1 := by positivity
    simpa [div_eq_mul_inv, one_div] using mul_lt_mul_of_pos_left (centralBinomHalf_gt m) hj
  have hw_gt : 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) < wallisModeW m := by
    have h1 : Real.sqrt Real.pi / (2 * Real.sqrt (m : ℝ)) < wallisModeW m := by
      have hw_term := sqrt_pi_div_two_lt_sqrt_mul_wallisModeW hm
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h2 : 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) <
        Real.sqrt Real.pi / (2 * Real.sqrt (m : ℝ)) := by
      rw [div_lt_div_iff₀ hsqrt_half (by positivity), one_mul]
      have hsq : (2 * Real.sqrt (m : ℝ)) ^ 2 <
          (Real.sqrt Real.pi * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt Real.pi_pos.le,
          Real.sq_sqrt hrad_half.le]
        nlinarith [Real.pi_gt_three]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    exact h2.trans h1
  have hi_le : (i : ℝ) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) ≤ (i : ℝ) * wallisModeW m := by
    simpa [div_eq_mul_inv, one_div] using
      mul_le_mul_of_nonneg_left hw_gt.le (Nat.cast_nonneg i)
  rw [tchoukaillonProfileS_def]
  have hsplit : ((i + j + 1 : ℕ) : ℝ) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) =
      ((j : ℝ) + 1) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) +
        (i : ℝ) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
    push_cast
    ring
  rw [hsplit]
  linarith

/-- Upper deviation bound `√m \bar R_m - L_{i, j} < (i + j + 1) / (m - 1)` for `2 ≤ m`. -/
theorem sqrt_mul_tchoukaillonProfileR_sub_lt {i j m : ℕ} (hm : 2 ≤ m) :
    Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j <
      ((i + j + 1 : ℕ) : ℝ) / ((m : ℝ) - 1) := by
  have hm1_nat : 1 ≤ m - 1 := by omega
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc_err : Real.sqrt (m : ℝ) * Real.centralBinomHalf (m - 1) - 1 / Real.sqrt Real.pi <
      1 / ((m : ℝ) - 1) := by
    have hlt := mul_lt_mul_of_pos_left (centralBinomHalf_lt hm1_nat) hsqrt_m
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hrew : Real.sqrt (m : ℝ) * (1 / Real.sqrt (Real.pi * (((m - 1 : ℕ) : ℝ)))) =
        1 / Real.sqrt Real.pi * Real.sqrt (1 + 1 / ((m : ℝ) - 1)) := by
      have hratio : Real.sqrt (m : ℝ) / Real.sqrt ((m : ℝ) - 1) =
          Real.sqrt (1 + 1 / ((m : ℝ) - 1)) := by
        rw [← Real.sqrt_div hm_pos.le]
        congr 1
        field_simp
        ring
      rw [hcast, Real.sqrt_mul Real.pi_pos.le, ← hratio]
      ring
    have hsqrt_lt : Real.sqrt (1 + 1 / ((m : ℝ) - 1)) < 1 + 1 / ((m : ℝ) - 1) :=
      sqrt_one_add_lt (by positivity)
    have hinv_pi_lt_one : 1 / Real.sqrt Real.pi < 1 :=
      (div_lt_one hsqrt_pi).mpr sqrt_pi_gt_one
    have hsub_pos : 0 < Real.sqrt (1 + 1 / ((m : ℝ) - 1)) - 1 := by
      have : Real.sqrt 1 < Real.sqrt (1 + 1 / ((m : ℝ) - 1)) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith [one_div_pos.mpr hm1_pos])
      simpa using this
    calc
      Real.sqrt (m : ℝ) * Real.centralBinomHalf (m - 1) - 1 / Real.sqrt Real.pi
        < 1 / Real.sqrt Real.pi * Real.sqrt (1 + 1 / ((m : ℝ) - 1)) - 1 / Real.sqrt Real.pi := by
          linarith [hlt.trans_eq hrew]
      _ = 1 / Real.sqrt Real.pi * (Real.sqrt (1 + 1 / ((m : ℝ) - 1)) - 1) := by ring
      _ < 1 * (Real.sqrt (1 + 1 / ((m : ℝ) - 1)) - 1) :=
          mul_lt_mul_of_pos_right hinv_pi_lt_one hsub_pos
      _ < 1 / ((m : ℝ) - 1) := by linarith
  have hw_err : Real.sqrt (m : ℝ) * wallisModeW m - Real.sqrt Real.pi / 2 <
      1 / ((m : ℝ) - 1) := by
    have hup := (wallisModeW_mul_sqrt_bounds (by omega : 1 ≤ m)).2
    have hmul := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ Real.sqrt Real.pi / 2)
    have hrew : Real.sqrt Real.pi / 2 *
        (wallisModeW m * (2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi)) =
        Real.sqrt (m : ℝ) * wallisModeW m := by
      field_simp
    rw [hrew] at hmul
    have hstep1 : Real.sqrt (m : ℝ) * wallisModeW m - Real.sqrt Real.pi / 2 ≤
        Real.sqrt Real.pi / 2 * (1 / (2 * (m : ℝ))) := by linarith
    have hstep2 : Real.sqrt Real.pi / 2 * (1 / (2 * (m : ℝ))) < 1 * (1 / (2 * (m : ℝ))) := by
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      linarith [sqrt_pi_lt_two]
    have hstep3 : 1 / (2 * (m : ℝ)) < 1 / ((m : ℝ) - 1) :=
      one_div_lt_one_div_of_lt hm1_pos (by linarith)
    linarith
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj_lt : ((j : ℝ) + 1) * (Real.sqrt (m : ℝ) * Real.centralBinomHalf (m - 1) -
      1 / Real.sqrt Real.pi) < ((j : ℝ) + 1) * (1 / ((m : ℝ) - 1)) :=
    mul_lt_mul_of_pos_left hc_err hj
  have hi_le : (i : ℝ) * (Real.sqrt (m : ℝ) * wallisModeW m - Real.sqrt Real.pi / 2) ≤
      (i : ℝ) * (1 / ((m : ℝ) - 1)) := mul_le_mul_of_nonneg_left hw_err.le hi
  have hexp : Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j =
      ((j : ℝ) + 1) * (Real.sqrt (m : ℝ) * Real.centralBinomHalf (m - 1) -
          1 / Real.sqrt Real.pi) +
        (i : ℝ) * (Real.sqrt (m : ℝ) * wallisModeW m - Real.sqrt Real.pi / 2) := by
    rw [tchoukaillonProfileR_def, tchoukaillonLinear_eq_blend]
    ring
  have hsplit : ((i + j + 1 : ℕ) : ℝ) / ((m : ℝ) - 1) =
      ((j : ℝ) + 1) * (1 / ((m : ℝ) - 1)) + (i : ℝ) * (1 / ((m : ℝ) - 1)) := by
    push_cast
    ring
  rw [hexp, hsplit]
  linarith

/-- Scaled smooth-profile expansion: for every `1 ≤ m` and every cell `(i, j)`,
`|√m \bar R_m - L_{i, j}| ≤ 2 * (i + j + 1) / m`. -/
theorem abs_sqrt_mul_tchoukaillonProfileR_sub_le {i j m : ℕ} (hm : 1 ≤ m) :
    |Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j| ≤
      2 * ((i + j + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hN_pos : (0 : ℝ) < ((i + j + 1 : ℕ) : ℝ) := by positivity
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hdiff_pos :
        0 < Real.sqrt ((1 : ℕ) : ℝ) * tchoukaillonProfileR i j 1 - tchoukaillonLinear i j := by
      simp only [Nat.cast_one, Real.sqrt_one, one_mul, tchoukaillonProfileR_one]
      exact sub_pos.mpr (tchoukaillonLinear_lt_N i j)
    rw [abs_of_pos hdiff_pos]
    simp only [Nat.cast_one, Real.sqrt_one, one_mul, tchoukaillonProfileR_one, div_one]
    linarith [tchoukaillonLinear_pos i j]
  · have hm_ge2 : 2 ≤ m := hm2
    have hdiff_pos :
        0 < Real.sqrt (m : ℝ) * tchoukaillonProfileR i j m - tchoukaillonLinear i j :=
      sub_pos.mpr (tchoukaillonLinear_lt_sqrt_mul_tchoukaillonProfileR hm_ge2)
    have hlt := sqrt_mul_tchoukaillonProfileR_sub_lt (i := i) (j := j) hm_ge2
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm_ge2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hdiv_le : ((i + j + 1 : ℕ) : ℝ) / ((m : ℝ) - 1) ≤
        2 * ((i + j + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hm1_pos hm_pos]
      nlinarith
    rw [abs_of_pos hdiff_pos]
    exact hlt.le.trans hdiv_le

/-! ### Limiting density -/

/-- The limiting directional density `C(α) = (2 + (π - 2) α)^2 / (4 π)` of the Tchoukaillon array
along rays of row-fraction `α = i / (i + j + 1)`. -/
noncomputable def tchoukaillonDensity (α : ℝ) : ℝ :=
  (2 + (Real.pi - 2) * α) ^ 2 / (4 * Real.pi)

/-- Definitional unfolding of `tchoukaillonDensity`. -/
theorem tchoukaillonDensity_def (α : ℝ) :
    tchoukaillonDensity α = (2 + (Real.pi - 2) * α) ^ 2 / (4 * Real.pi) := by
  rfl

/-- Row-edge rate `√(C(0)) = 1 / √π`. -/
@[simp]
theorem sqrt_tchoukaillonDensity_zero :
    Real.sqrt (tchoukaillonDensity 0) = 1 / Real.sqrt Real.pi := by
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : tchoukaillonDensity 0 = (1 / Real.sqrt Real.pi) ^ 2 := by
    rw [tchoukaillonDensity_def, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Column-edge rate `√(C(1)) = √π / 2`. -/
@[simp]
theorem sqrt_tchoukaillonDensity_one :
    Real.sqrt (tchoukaillonDensity 1) = Real.sqrt Real.pi / 2 := by
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq : tchoukaillonDensity 1 = (Real.sqrt Real.pi / 2) ^ 2 := by
    rw [tchoukaillonDensity_def, div_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- For `0 ≤ α ≤ 1`, `√(C(α))` interpolates linearly between the two edge growth rates `√(C(0))`
and `√(C(1))`. -/
theorem sqrt_tchoukaillonDensity {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Real.sqrt (tchoukaillonDensity α) =
      (1 - α) * Real.sqrt (tchoukaillonDensity 0) +
        α * Real.sqrt (tchoukaillonDensity 1) := by
  have hnonneg :
      0 ≤ (1 - α) * Real.sqrt (tchoukaillonDensity 0) +
        α * Real.sqrt (tchoukaillonDensity 1) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (Real.sqrt_nonneg _))
      (mul_nonneg h0 (Real.sqrt_nonneg _))
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrhs : (1 - α) * Real.sqrt (tchoukaillonDensity 0) +
      α * Real.sqrt (tchoukaillonDensity 1) =
      (2 + (Real.pi - 2) * α) / (2 * Real.sqrt Real.pi) := by
    rw [sqrt_tchoukaillonDensity_zero, sqrt_tchoukaillonDensity_one]
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
    ring
  have hsq : tchoukaillonDensity α =
      ((1 - α) * Real.sqrt (tchoukaillonDensity 0) +
        α * Real.sqrt (tchoukaillonDensity 1)) ^ 2 := by
    rw [hrhs, tchoukaillonDensity_def, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hsq, Real.sqrt_sq hnonneg]

/-- Scaling identity `(i + j + 1)^2 C(i / (i + j + 1)) = (π i + 2 j + 2)^2 / (4 π)`. -/
theorem mul_tchoukaillonDensity_div (i j : ℕ) :
    ((i + j + 1 : ℕ) : ℝ) ^ 2 * tchoukaillonDensity ((i : ℝ) / ((i + j + 1 : ℕ) : ℝ)) =
      (Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi) := by
  have hN : (((i + j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [tchoukaillonDensity_def]
  field_simp
  push_cast
  ring

end Papers.arxiv_2608_17517

end
