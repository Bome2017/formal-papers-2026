module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "Resolution of Erdős
   Problem #728: a writeup of Aristotle's Lean proof", arXiv:2601.07421,
   https://arxiv.org/abs/2601.07421. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2601_07421.CarryCounting

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Threshold, Bad-Set, and Logarithmic Gap Window Theorems for Erdős Problem #728

This module formalizes the analytic threshold inequality, bad-set cardinality bound, existence
of carry-rich spike-free integers `m ∈ [M, 2 * M]`, and the main logarithmic gap window theorem
for Erdős Problem #728, proved in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `threshold_ineq`: uniform lower bound `expectedLargeDigits p M / 2 ≥ spikeRadius p k +
  spikeSlack M + 3` for all primes `p ≤ 2 * k` and sufficiently large `M`.
* `badSet_card_lt`: union bound showing `(badSet c M).card < M + 1` for large `M`.
* `exists_good_m`: existence of `m ∈ [M, 2 * M]` satisfying the small-prime carry and no-spike
  conditions simultaneously for all primes `p ≤ 2 * ⌊c * log M⌋₊`.
* `exists_good_m_factorial_dvd`: existence of `m ∈ [M, 2 * M]` satisfying
  `(m + k)! * m! ∣ (2 * m)! * k!` for `k = ⌊c * log M⌋₊`.
* `logarithmic_gap_window`: main theorem producing infinitely many triples `(a, b, n)` with
  `ε * n ≤ a, b ≤ (1 - ε) * n`, `a! * b! ∣ n! * (a + b - n)!`, and
  `C₁ * log n < a + b - n < C₂ * log n`.

## Source correspondence

* `main.tex`:
  * Section , Subsection "The range `p ≤ 2k`":
    *  — `threshold_ineq`
    *  — `badSet_card_lt`
    *  — `exists_good_m`, `exists_good_m_factorial_dvd`
  * Section  & Theorem  — `logarithmic_gap_window`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07421

open Finset
open scoped Nat

/-! ### Elementary Logarithmic and Exponential Bounds -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have h2 : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

private lemma six_lt_ten_mul_log_two : (6 : ℝ) < 10 * Real.log 2 := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have hlt : Real.exp 6 < (2 : ℝ) ^ 10 := by
    rw [hexp6]
    have hpow : Real.exp 1 ^ 6 < (3 : ℝ) ^ 6 := by gcongr
    linarith [show (3 : ℝ) ^ 6 < (2 : ℝ) ^ 10 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos 6) hlt
  rw [Real.log_exp, Real.log_pow] at hlog
  simpa using hlog

private lemma sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) ^ 4 = x := by
  calc
    Real.sqrt (Real.sqrt x) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
    _ = x := Real.sq_sqrt hx

private lemma sqrt_sqrt_ge_of_pow_four_le {U x : ℝ} (hU : 0 ≤ U) (hx : U ^ 4 ≤ x) :
    U ≤ Real.sqrt (Real.sqrt x) := by
  have h1 : U ^ 2 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (sq_nonneg U)]
    exact Real.sqrt_le_sqrt (by linarith [show U ^ 4 = (U ^ 2) ^ 2 by ring])
  rw [← Real.sqrt_sq hU]
  exact Real.sqrt_le_sqrt h1

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  set u := Real.sqrt (Real.sqrt x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hu4 : u ^ 4 = x := sqrt_sqrt_pow_four hx.le
  have hlog : Real.log x = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]
    norm_num
  linarith [Real.log_le_sub_one_of_pos hu_pos]

private lemma log_le_twenty_mul_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 20 * x ^ (1 / 20 : ℝ) := by
  set w := x ^ (1 / 20 : ℝ)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hx _
  have hw20 : w ^ 20 = x := by
    rw [← Real.rpow_natCast w 20, ← Real.rpow_mul hx.le]
    norm_num
  have hlog : Real.log x = 20 * Real.log w := by
    rw [← hw20, Real.log_pow]
    norm_num
  linarith [Real.log_le_sub_one_of_pos hw_pos]

private lemma primesLE_card_le_cast (n : ℕ) : ((Nat.primesLE n).card : ℝ) ≤ n := by
  have hnat : (Nat.primesLE n).card ≤ n := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  exact_mod_cast hnat

private lemma le_log_of_ceil_exp_le {y : ℝ} {M : ℕ} (hM : Nat.ceil (Real.exp y) + 2 ≤ M) :
    y ≤ Real.log M := by
  have hM_ge : Real.exp y ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp y) ≤ M))
  have hlog := Real.log_le_log (Real.exp_pos y) hM_ge
  rwa [Real.log_exp] at hlog

private lemma expectedLargeDigits_ge_uniform {c : ℝ} (hc : 0 < c) {M p : ℕ}
    (hlogM : 0 < Real.log M) (hp : p.Prime)
    (hpk : p ≤ 2 * ⌊c * Real.log M⌋₊) :
    ((9 / 10 : ℝ) * Real.log M / Real.log (2 * c * Real.log M) - 1) / 3 ≤
      expectedLargeDigits p M := by
  have h2_le_p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_le_2k : (p : ℝ) ≤ 2 * (⌊c * Real.log M⌋₊ : ℝ) := by exact_mod_cast hpk
  have hk_le : (⌊c * Real.log M⌋₊ : ℝ) ≤ c * Real.log M := Nat.floor_le (by positivity)
  have hp_le : (p : ℝ) ≤ 2 * c * Real.log M := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlogp_le : Real.log p ≤ Real.log (2 * c * Real.log M) :=
    Real.log_le_log (by linarith) hp_le
  have hdiv_le : Real.log M / Real.log (2 * c * Real.log M) ≤ Real.log M / Real.log p :=
    div_le_div_of_nonneg_left hlogM.le hlogp_pos hlogp_le
  have hL_lt : (9 / 10 : ℝ) * Real.log M / Real.log p < (digitDepth p M : ℝ) + 1 := by
    rw [digitDepth_def, digitDepthWith_def, eta_def]
    have h910 : (1 - (1 / 10 : ℝ)) * Real.log M / Real.log p =
        (9 / 10 : ℝ) * Real.log M / Real.log p := by ring
    rw [h910]
    exact Nat.lt_floor_add_one _
  have hdiv910 : (9 / 10 : ℝ) * Real.log M / Real.log (2 * c * Real.log M) ≤
      (9 / 10 : ℝ) * Real.log M / Real.log p := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
  have hL_ge :
      (9 / 10 : ℝ) * Real.log M / Real.log (2 * c * Real.log M) - 1 ≤ (digitDepth p M : ℝ) := by
    linarith
  calc
    ((9 / 10 : ℝ) * Real.log M / Real.log (2 * c * Real.log M) - 1) / 3
        = ((9 / 10 : ℝ) * Real.log M / Real.log (2 * c * Real.log M) - 1) * (1 / 3) := by ring
    _ ≤ (digitDepth p M : ℝ) * (1 / 3) := mul_le_mul_of_nonneg_right hL_ge (by norm_num)
    _ ≤ (digitDepth p M : ℝ) * largeDigitProb p :=
        mul_le_mul_of_nonneg_left (one_third_le_largeDigitProb hp) (Nat.cast_nonneg _)
    _ = expectedLargeDigits p M := (expectedLargeDigits_def p M).symm

private lemma expectedLargeDigits_ge_u_cube {c : ℝ} (hc : 0 < c) {M p : ℕ}
    (h100 : 100 ≤ Real.sqrt (Real.sqrt (Real.log M)))
    (habs : |Real.log (2 * c)| ≤ Real.sqrt (Real.sqrt (Real.log M)))
    (hp : p.Prime) (hpk : p ≤ 2 * ⌊c * Real.log M⌋₊) :
    (1 / 20 : ℝ) * Real.sqrt (Real.sqrt (Real.log M)) ^ 3 ≤ expectedLargeDigits p M := by
  set u := Real.sqrt (Real.sqrt (Real.log M))
  have hlogM_pos : 0 < Real.log M := by
    by_contra hle
    push Not at hle
    have hu0 : u = 0 := by simp only [u, Real.sqrt_eq_zero_of_nonpos hle, Real.sqrt_zero]
    linarith
  have hu4 : u ^ 4 = Real.log M := sqrt_sqrt_pow_four hlogM_pos.le
  have hloglog : Real.log (Real.log M) ≤ 4 * u := log_le_four_mul_sqrt_sqrt hlogM_pos
  have hlog2c : Real.log (2 * c) ≤ u := (le_abs_self _).trans habs
  have hlog_prod : Real.log (2 * c * Real.log M) ≤ 5 * u := by
    rw [Real.log_mul (by positivity) hlogM_pos.ne']
    linarith
  have hp_le : (p : ℝ) ≤ 2 * c * Real.log M := by
    have hp_le_2k : (p : ℝ) ≤ 2 * (⌊c * Real.log M⌋₊ : ℝ) := by exact_mod_cast hpk
    have hk_le : (⌊c * Real.log M⌋₊ : ℝ) ≤ c * Real.log M := Nat.floor_le (by positivity)
    linarith
  have h2_le_p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog_rhs_pos : 0 < Real.log (2 * c * Real.log M) :=
    lt_of_lt_of_le (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hp_le)
  have hdiv : u ^ 3 / 5 ≤ Real.log M / Real.log (2 * c * Real.log M) := by
    rw [le_div_iff₀ hlog_rhs_pos]
    have hmul : u ^ 3 / 5 * Real.log (2 * c * Real.log M) ≤ u ^ 3 / 5 * (5 * u) :=
      mul_le_mul_of_nonneg_left hlog_prod (by positivity)
    calc
      Real.log M = u ^ 4 := hu4.symm
      _ = u ^ 3 / 5 * (5 * u) := by ring
      _ ≥ u ^ 3 / 5 * Real.log (2 * c * Real.log M) := hmul
  have hunif := expectedLargeDigits_ge_uniform hc hlogM_pos hp hpk
  have hu2 : 10000 ≤ u ^ 2 := by nlinarith
  have hu3 : 1000000 ≤ u ^ 3 := by nlinarith
  have h910 :
      (9 / 50 : ℝ) * u ^ 3 ≤ (9 / 10 : ℝ) * Real.log M / Real.log (2 * c * Real.log M) := by
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  linarith

/-! ### Threshold Inequality and Bad-Set Cardinality Helpers -/

/-- Uniform small-prime threshold inequality: for every `c > 0`, for all sufficiently large `M` and
all primes `p ≤ 2 * ⌊c * log M⌋₊`, `expectedLargeDigits p M / 2 ≥ spikeRadius p k +
spikeSlack M + 3`. -/
theorem threshold_ineq {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ p : ℕ, p.Prime → p ≤ 2 * ⌊c * Real.log M⌋₊ →
      expectedLargeDigits p M / 2 ≥
        (spikeRadius p ⌊c * Real.log M⌋₊ : ℝ) + (spikeSlack M : ℝ) + 3 := by
  let U : ℝ := max 100 (max |Real.log (2 * c)| |Real.log c|)
  refine ⟨Nat.ceil (Real.exp (U ^ 4)) + 2, fun M hM p hp hpk ↦ ?_⟩
  have hk_pos : 1 ≤ ⌊c * Real.log M⌋₊ := by have := hp.two_le; omega
  have hU_le_logM : U ^ 4 ≤ Real.log M := le_log_of_ceil_exp_le hM
  have hU_nonneg : 0 ≤ U := le_trans (by norm_num) (le_max_left 100 _)
  have hu_ge_U : U ≤ Real.sqrt (Real.sqrt (Real.log M)) :=
    sqrt_sqrt_ge_of_pow_four_le hU_nonneg hU_le_logM
  set u := Real.sqrt (Real.sqrt (Real.log M))
  have hu100 : 100 ≤ u := le_trans (le_max_left 100 _) hu_ge_U
  have habs2c : |Real.log (2 * c)| ≤ u :=
    le_trans (le_trans (le_max_left _ _) (le_max_right 100 _)) hu_ge_U
  have habsc : |Real.log c| ≤ u :=
    le_trans (le_trans (le_max_right _ _) (le_max_right 100 _)) hu_ge_U
  have hlogM_ge1 : 1 ≤ Real.log M := by
    have hU100 : 100 ≤ U := le_max_left 100 _
    have hU4 : 1 ≤ U ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hlogM_pos : 0 < Real.log M := by linarith
  have hmu := expectedLargeDigits_ge_u_cube hc hu100 habs2c hp hpk
  have hloglog : Real.log (Real.log M) ≤ 4 * u := log_le_four_mul_sqrt_sqrt hlogM_pos
  have hJ_le : (spikeRadius p ⌊c * Real.log M⌋₊ : ℝ) ≤ 10 * u := by
    have hpow_nat : 2 ^ spikeRadius p ⌊c * Real.log M⌋₊ ≤ ⌊c * Real.log M⌋₊ := by
      rw [spikeRadius_def]
      exact (Nat.pow_le_pow_left hp.two_le _).trans (Nat.pow_log_le_self p (by omega))
    have hpow_real : (2 : ℝ) ^ spikeRadius p ⌊c * Real.log M⌋₊ ≤ c * Real.log M := by
      have h1 : ((2 ^ spikeRadius p ⌊c * Real.log M⌋₊ : ℕ) : ℝ) ≤ (⌊c * Real.log M⌋₊ : ℝ) := by
        exact_mod_cast hpow_nat
      push_cast at h1
      exact h1.trans (Nat.floor_le (by positivity))
    have hlog_J :
        (spikeRadius p ⌊c * Real.log M⌋₊ : ℝ) * Real.log 2 ≤ Real.log (c * Real.log M) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_real
    have hlog_cM : Real.log (c * Real.log M) ≤ 5 * u := by
      rw [Real.log_mul hc.ne' hlogM_pos.ne']
      linarith [(le_abs_self (Real.log c)).trans habsc]
    have hhalf : (spikeRadius p ⌊c * Real.log M⌋₊ : ℝ) * (1 / 2) ≤
        (spikeRadius p ⌊c * Real.log M⌋₊ : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left half_lt_log_two.le (Nat.cast_nonneg _)
    linarith
  have ht_le : (spikeSlack M : ℝ) ≤ 40 * u + 1 := by
    rw [spikeSlack_def]
    have hceil :=
      Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (Real.log_nonneg hlogM_ge1))
    linarith
  have hu2 : 10000 ≤ u ^ 2 := by nlinarith
  have hu3 : 10000 * u ≤ u ^ 3 := by nlinarith
  linarith

private lemma carry_exp_tail_lt {c : ℝ} (hc : 0 < c) {M : ℕ}
    (hlogM_pos : 0 < Real.log M)
    (huc : 1000 * (c + 1) ≤ Real.sqrt (Real.sqrt (Real.log M))) :
    (2 * (⌊c * Real.log M⌋₊ : ℝ)) * Real.exp (-(Real.sqrt (Real.sqrt (Real.log M)) ^ 3 / 160)) <
      1 / 4 := by
  set u := Real.sqrt (Real.sqrt (Real.log M))
  have hu4 : u ^ 4 = Real.log M := sqrt_sqrt_pow_four hlogM_pos.le
  have hexp_ge : (u ^ 3 / 160) ^ 2 / 2 ≤ Real.exp (u ^ 3 / 160) := by
    simpa [Nat.factorial] using
      Real.pow_div_factorial_le_exp (u ^ 3 / 160) (by positivity) 2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  have hk_le : (⌊c * Real.log M⌋₊ : ℝ) ≤ c * Real.log M := Nat.floor_le (by positivity)
  have h2k_le : 2 * (⌊c * Real.log M⌋₊ : ℝ) ≤ 2 * c * u ^ 4 := by rw [hu4]; linarith
  have hu2_c : 409600 * c < u ^ 2 := by
    have h1 : 1000000 * (c + 1) ^ 2 ≤ u ^ 2 := by nlinarith
    have h2 : 4 * c ≤ (c + 1) ^ 2 := by nlinarith [sq_nonneg (c - 1)]
    nlinarith
  have hprod : 2 * c * u ^ 4 < (1 / 4 : ℝ) * ((u ^ 3 / 160) ^ 2 / 2) := by
    linarith [mul_lt_mul_of_pos_right hu2_c (by positivity : 0 < u ^ 4)]
  linarith [mul_le_mul_of_nonneg_left hexp_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)]

private lemma carry_eta_tail_lt {c : ℝ} (hc : 0 < c) {M : ℕ}
    (hM_pow : (320 * c + 1) ^ 20 ≤ (M : ℝ)) :
    4 * (⌊c * Real.log M⌋₊ : ℝ) * (M : ℝ) ^ (1 - eta) < (M + 1 : ℝ) / 4 := by
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_pow
  set w : ℝ := (M : ℝ) ^ (1 / 20 : ℝ)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hM_pos _
  have hw_ge : 320 * c + 1 ≤ w := by
    have hbase := Real.rpow_le_rpow (by positivity) hM_pow (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have hleft : ((320 * c + 1) ^ 20 : ℝ) ^ (1 / 20 : ℝ) = 320 * c + 1 := by
      rw [← Real.rpow_natCast (320 * c + 1) 20, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hleft] at hbase
  have hlogM_w : Real.log M ≤ 20 * w := log_le_twenty_mul_rpow hM_pos
  have hM_factor : (M : ℝ) ^ (1 - eta) * w ^ 2 = (M : ℝ) := by
    rw [eta_def, ← Real.rpow_natCast w 2, ← Real.rpow_mul hM_pos.le, ← Real.rpow_add hM_pos]
    norm_num
  have hlogM_nn : 0 ≤ Real.log M :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by linarith)) hM_pow)
  have hk_le : (⌊c * Real.log M⌋₊ : ℝ) ≤ c * Real.log M := Nat.floor_le (by positivity)
  have h1 : 4 * (⌊c * Real.log M⌋₊ : ℝ) * (M : ℝ) ^ (1 - eta) ≤
      80 * c * w * (M : ℝ) ^ (1 - eta) := by
    have hk_w : 4 * (⌊c * Real.log M⌋₊ : ℝ) ≤ 80 * c * w := by nlinarith
    exact mul_le_mul_of_nonneg_right hk_w (Real.rpow_nonneg hM_pos.le _)
  have h2 : 80 * c * w * (M : ℝ) ^ (1 - eta) * w = 80 * c * (M : ℝ) := by
    calc
      80 * c * w * (M : ℝ) ^ (1 - eta) * w
          = 80 * c * ((M : ℝ) ^ (1 - eta) * w ^ 2) := by ring
      _ = 80 * c * (M : ℝ) := by rw [hM_factor]
  have h3 : 80 * c * (M : ℝ) < ((M + 1 : ℝ) / 4) * w := by nlinarith
  have h5 : 80 * c * w * (M : ℝ) ^ (1 - eta) < (M + 1 : ℝ) / 4 :=
    lt_of_mul_lt_mul_right (by linarith) hw_pos.le
  linarith

private lemma carry_sum_lt {c : ℝ} (hc : 0 < c) {M : ℕ} (hM1 : 1 ≤ M)
    (hlogM_pos : 0 < Real.log M)
    (h100 : 100 ≤ Real.sqrt (Real.sqrt (Real.log M)))
    (habs : |Real.log (2 * c)| ≤ Real.sqrt (Real.sqrt (Real.log M)))
    (huc : 1000 * (c + 1) ≤ Real.sqrt (Real.sqrt (Real.log M)))
    (hM_pow : (320 * c + 1) ^ 20 ≤ (M : ℝ)) :
    ∑ p ∈ Nat.primesLE (2 * ⌊c * Real.log M⌋₊), ((badCarrySet p M).card : ℝ) <
      (M + 1 : ℝ) / 2 := by
  set k := ⌊c * Real.log M⌋₊
  set u := Real.sqrt (Real.sqrt (Real.log M))
  have hterm : ∀ p ∈ Nat.primesLE (2 * k),
      ((badCarrySet p M).card : ℝ) ≤
        (M + 1 : ℝ) * Real.exp (-(u ^ 3 / 160)) + 2 * (M : ℝ) ^ (1 - eta) := by
    intro p hp_mem
    have hp_mem' : p ∈ Finset.filter Nat.Prime (Finset.Icc 1 (2 * k)) := by
      rwa [← Nat.primesLE_eq_filter_Icc_one]
    have hp_pair := Finset.mem_filter.mp hp_mem'
    have hp : p.Prime := hp_pair.2
    have hpk : p ≤ 2 * k := (Finset.mem_Icc.mp hp_pair.1).2
    have hmu := expectedLargeDigits_ge_u_cube hc h100 habs hp hpk
    have hexp : Real.exp (-expectedLargeDigits p M / 8) ≤ Real.exp (-(u ^ 3 / 160)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (badCarrySet_card_le hp M).trans (add_le_add
      (mul_le_mul_of_nonneg_left hexp (by positivity))
      (mul_le_mul_of_nonneg_left (pow_digitDepth_le hp.two_le hM1) (by norm_num)))
  have hsum_le : ∑ p ∈ Nat.primesLE (2 * k), ((badCarrySet p M).card : ℝ) ≤
      (2 * (k : ℝ)) * ((M + 1 : ℝ) * Real.exp (-(u ^ 3 / 160)) + 2 * (M : ℝ) ^ (1 - eta)) := by
    calc
      ∑ p ∈ Nat.primesLE (2 * k), ((badCarrySet p M).card : ℝ)
          ≤ ((Nat.primesLE (2 * k)).card : ℝ) *
              ((M + 1 : ℝ) * Real.exp (-(u ^ 3 / 160)) + 2 * (M : ℝ) ^ (1 - eta)) :=
            (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (2 * (k : ℝ)) *
            ((M + 1 : ℝ) * Real.exp (-(u ^ 3 / 160)) + 2 * (M : ℝ) ^ (1 - eta)) :=
            mul_le_mul_of_nonneg_right (by simpa using primesLE_card_le_cast (2 * k))
              (by positivity)
  have hrew : (2 * (k : ℝ)) *
        ((M + 1 : ℝ) * Real.exp (-(u ^ 3 / 160)) + 2 * (M : ℝ) ^ (1 - eta)) =
      (M + 1 : ℝ) * ((2 * (k : ℝ)) * Real.exp (-(u ^ 3 / 160))) +
        4 * (k : ℝ) * (M : ℝ) ^ (1 - eta) := by ring
  have hpart1 : (M + 1 : ℝ) * ((2 * (k : ℝ)) * Real.exp (-(u ^ 3 / 160))) <
      (M + 1 : ℝ) * (1 / 4) :=
    mul_lt_mul_of_pos_left (carry_exp_tail_lt hc hlogM_pos huc) (by positivity)
  linarith [hsum_le, hrew, carry_eta_tail_lt hc hM_pow]

private lemma spike_rpow_tail_lt {c : ℝ} (hc : 0 < c) {M : ℕ}
    (hlogM_ge1 : 1 ≤ Real.log M) (hlogM_c : 16 * c + 2 ≤ Real.log M) :
    (2 * (⌊c * Real.log M⌋₊ : ℝ)) * (2 : ℝ) ^ (1 - (spikeSlack M : ℝ)) < 1 / 4 := by
  have hlogM_pos : 0 < Real.log M := by linarith
  set y := Real.log (Real.log M)
  have hy_nn : 0 ≤ y := Real.log_nonneg hlogM_ge1
  have ht_ge : 10 * y ≤ (spikeSlack M : ℝ) := by rw [spikeSlack_def]; exact Nat.le_ceil _
  have hmul_log2 : 6 * y ≤ (spikeSlack M : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right six_lt_ten_mul_log_two.le hy_nn
    have h2 := mul_le_mul_of_nonneg_right ht_ge (Real.log_pos one_lt_two).le
    linarith
  have hexp_pow6 : (Real.log M) ^ 6 ≤ (2 : ℝ) ^ spikeSlack M := by
    calc
      (Real.log M) ^ 6 = (Real.exp y) ^ 6 := by rw [Real.exp_log hlogM_pos]
      _ = Real.exp ((6 : ℕ) * y) := (Real.exp_nat_mul y 6).symm
      _ ≤ Real.exp (Real.log 2 * (spikeSlack M : ℝ)) := by
          apply Real.exp_le_exp.mpr
          calc
            ((6 : ℕ) : ℝ) * y = 6 * y := by norm_num
            _ ≤ (spikeSlack M : ℝ) * Real.log 2 := hmul_log2
            _ = Real.log 2 * (spikeSlack M : ℝ) := mul_comm _ _
      _ = (2 : ℝ) ^ (spikeSlack M : ℝ) := (Real.rpow_def_of_pos zero_lt_two _).symm
      _ = (2 : ℝ) ^ spikeSlack M := Real.rpow_natCast 2 _
  have hpow_ge : Real.log M ≤ (Real.log M) ^ 5 := by
    have h4 : (1 : ℝ) ≤ (Real.log M) ^ 4 := one_le_pow₀ hlogM_ge1
    nlinarith
  have hlogM5 : 16 * c < (Real.log M) ^ 5 := by linarith
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
  have hk_le : (⌊c * Real.log M⌋₊ : ℝ) ≤ c * Real.log M := Nat.floor_le (by positivity)
  have h2k_le : 2 * (⌊c * Real.log M⌋₊ : ℝ) * 2 ≤ 4 * c * Real.log M := by linarith
  have h1 : (2 * (⌊c * Real.log M⌋₊ : ℝ)) * (2 / (2 : ℝ) ^ spikeSlack M) ≤
      4 * c * Real.log M / (Real.log M) ^ 6 := by
    calc
      (2 * (⌊c * Real.log M⌋₊ : ℝ)) * (2 / (2 : ℝ) ^ spikeSlack M)
          = (2 * (⌊c * Real.log M⌋₊ : ℝ) * 2) / (2 : ℝ) ^ spikeSlack M := by ring
      _ ≤ (4 * c * Real.log M) / (2 : ℝ) ^ spikeSlack M :=
          div_le_div_of_nonneg_right h2k_le (by positivity)
      _ ≤ (4 * c * Real.log M) / (Real.log M) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hlogM_pos 6) hexp_pow6
  have h2 : 4 * c * Real.log M / (Real.log M) ^ 6 = 4 * c / (Real.log M) ^ 5 := by
    have hlogM_ne : Real.log M ≠ 0 := hlogM_pos.ne'
    field_simp
  have h3 : 4 * c / (Real.log M) ^ 5 < 1 / 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

private lemma spike_sq_tail_lt {c : ℝ} (hc : 0 < c) {M : ℕ}
    (hM_pow4 : (16 * c + 1) ^ 4 ≤ (M : ℝ)) :
    4 * (⌊c * Real.log M⌋₊ : ℝ) ^ 2 < (M + 1 : ℝ) / 4 := by
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_pow4
  set v := Real.sqrt (Real.sqrt M)
  have hv4 : v ^ 4 = (M : ℝ) := sqrt_sqrt_pow_four hM_pos.le
  have hv_ge : 16 * c + 1 ≤ v := sqrt_sqrt_ge_of_pow_four_le (by positivity) hM_pow4
  have hv_pos : 0 < v := by linarith
  have hlogM_v : Real.log M ≤ 4 * v := log_le_four_mul_sqrt_sqrt hM_pos
  have hlogM_nn : 0 ≤ Real.log M :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by linarith)) hM_pow4)
  have hk_le : (⌊c * Real.log M⌋₊ : ℝ) ≤ c * Real.log M := Nat.floor_le (by positivity)
  have hkc : (⌊c * Real.log M⌋₊ : ℝ) ≤ 4 * c * v := by nlinarith
  have hk_sq : 4 * (⌊c * Real.log M⌋₊ : ℝ) ^ 2 ≤ 64 * c ^ 2 * v ^ 2 := by
    have hnn : 0 ≤ (⌊c * Real.log M⌋₊ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hv2 : 256 * c ^ 2 < v ^ 2 := by nlinarith
  have hM_bound : 64 * c ^ 2 * v ^ 2 < v ^ 4 / 4 := by
    linarith [mul_lt_mul_of_pos_right hv2 (sq_pos_of_pos hv_pos)]
  linarith

private lemma spike_sum_lt {c : ℝ} (hc : 0 < c) {M : ℕ}
    (hk_pos : 1 ≤ ⌊c * Real.log M⌋₊) (hlogM_gt1 : 1 < Real.log M)
    (hlogM_c : 16 * c + 2 ≤ Real.log M) (hM_pow4 : (16 * c + 1) ^ 4 ≤ (M : ℝ)) :
    ∑ p ∈ Nat.primesLE (2 * ⌊c * Real.log M⌋₊), ((badSpikeSetStd c p M).card : ℝ) <
      (M + 1 : ℝ) / 2 := by
  set k := ⌊c * Real.log M⌋₊
  have ht_ge1 : 1 ≤ spikeSlack M := by
    rw [spikeSlack_def, Nat.one_le_ceil_iff]
    exact mul_pos (by norm_num) (Real.log_pos hlogM_gt1)
  have hexp_nonpos : 1 - (spikeSlack M : ℝ) ≤ 0 := by
    have : (1 : ℝ) ≤ spikeSlack M := by exact_mod_cast ht_ge1
    linarith
  have hterm : ∀ p ∈ Nat.primesLE (2 * k),
      ((badSpikeSetStd c p M).card : ℝ) ≤
        (M + 1 : ℝ) * (2 : ℝ) ^ (1 - (spikeSlack M : ℝ)) + 2 * (k : ℝ) := by
    intro p hp_mem
    have hp_mem' : p ∈ Finset.filter Nat.Prime (Finset.Icc 1 (2 * k)) := by
      rwa [← Nat.primesLE_eq_filter_Icc_one]
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem').2
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hrpow := Real.rpow_le_rpow_of_nonpos (by norm_num) h2p hexp_nonpos
    have hleft := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ (M + 1 : ℝ))
    rw [badSpikeSetStd_def]
    exact (badSpikeSet_card_le_rpow hp hk_pos (spikeSlack M) M).trans (add_le_add hleft le_rfl)
  have hsum_le : ∑ p ∈ Nat.primesLE (2 * k), ((badSpikeSetStd c p M).card : ℝ) ≤
      (2 * (k : ℝ)) * ((M + 1 : ℝ) * (2 : ℝ) ^ (1 - (spikeSlack M : ℝ)) + 2 * (k : ℝ)) := by
    calc
      ∑ p ∈ Nat.primesLE (2 * k), ((badSpikeSetStd c p M).card : ℝ)
          ≤ ((Nat.primesLE (2 * k)).card : ℝ) *
              ((M + 1 : ℝ) * (2 : ℝ) ^ (1 - (spikeSlack M : ℝ)) + 2 * (k : ℝ)) :=
            (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (2 * (k : ℝ)) *
            ((M + 1 : ℝ) * (2 : ℝ) ^ (1 - (spikeSlack M : ℝ)) + 2 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by simpa using primesLE_card_le_cast (2 * k))
              (by positivity)
  have hrew : (2 * (k : ℝ)) *
        ((M + 1 : ℝ) * (2 : ℝ) ^ (1 - (spikeSlack M : ℝ)) + 2 * (k : ℝ)) =
      (M + 1 : ℝ) * ((2 * (k : ℝ)) * (2 : ℝ) ^ (1 - (spikeSlack M : ℝ))) + 4 * (k : ℝ) ^ 2 := by
    ring
  have hpart1 : (M + 1 : ℝ) * ((2 * (k : ℝ)) * (2 : ℝ) ^ (1 - (spikeSlack M : ℝ))) <
      (M + 1 : ℝ) * (1 / 4) :=
    mul_lt_mul_of_pos_left (spike_rpow_tail_lt hc hlogM_gt1.le hlogM_c) (by positivity)
  linarith [hsum_le, hrew, spike_sq_tail_lt hc hM_pow4]

/-- Union bound showing that `badSet c M` is strictly smaller than `[M, 2 * M]` for sufficiently
large `M`. -/
theorem badSet_card_lt {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → (badSet c M).card < M + 1 := by
  let U : ℝ := max 100 (max |Real.log (2 * c)| (max (1000 * (c + 1)) (16 * c + 2)))
  let M_a := Nat.ceil (Real.exp (U ^ 4)) + 2
  let M_b := Nat.ceil ((320 * c + 1) ^ 20) + 2
  refine ⟨max M_a M_b, fun M hM ↦ ?_⟩
  set k := ⌊c * Real.log M⌋₊
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hempty : badSet c M = ∅ := by
      rw [badSet_def]
      change (Nat.primesLE (2 * k)).biUnion _ = ∅
      rw [hk0, Nat.mul_zero, Nat.primesLE_zero, Finset.biUnion_empty]
    rw [hempty, Finset.card_empty]
    omega
  · have hMa : M_a ≤ M := le_trans (le_max_left _ _) hM
    have hMb : M_b ≤ M := le_trans (le_max_right _ _) hM
    have hM_pow20 : (320 * c + 1) ^ 20 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((320 * c + 1) ^ 20) ≤ M))
    have hM1 : 1 ≤ M := by omega
    have hU_le_logM : U ^ 4 ≤ Real.log M := le_log_of_ceil_exp_le hMa
    have hU_nonneg : 0 ≤ U := le_trans (by norm_num) (le_max_left 100 _)
    have hu_ge_U : U ≤ Real.sqrt (Real.sqrt (Real.log M)) :=
      sqrt_sqrt_ge_of_pow_four_le hU_nonneg hU_le_logM
    set u := Real.sqrt (Real.sqrt (Real.log M))
    have hu100 : 100 ≤ u := le_trans (le_max_left 100 _) hu_ge_U
    have habs2c : |Real.log (2 * c)| ≤ u :=
      le_trans (le_trans (le_max_left _ _) (le_max_right 100 _)) hu_ge_U
    have hu_c : 1000 * (c + 1) ≤ u :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 100 _)))
        hu_ge_U
    have hu_spike : 16 * c + 2 ≤ u :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 100 _)))
        hu_ge_U
    have hlogM_gt1 : 1 < Real.log M := by
      have hU4 : 100 ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ (by norm_num) (le_max_left 100 _) 4
      linarith
    have hlogM_pos : 0 < Real.log M := by linarith
    have hlogM_c : 16 * c + 2 ≤ Real.log M := by
      have hu4 : u ^ 4 = Real.log M := sqrt_sqrt_pow_four hlogM_pos.le
      have hu3_ge1 : 1 ≤ u ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    have hM_pow4 : (16 * c + 1) ^ 4 ≤ (M : ℝ) := by
      calc
        (16 * c + 1) ^ 4 ≤ (16 * c + 1) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ (320 * c + 1) ^ 20 := pow_le_pow_left₀ (by positivity) (by linarith) 20
        _ ≤ (M : ℝ) := hM_pow20
    have hsplit : ((badSet c M).card : ℝ) ≤
        ∑ p ∈ Nat.primesLE (2 * k), ((badCarrySet p M).card : ℝ) +
          ∑ p ∈ Nat.primesLE (2 * k), ((badSpikeSetStd c p M).card : ℝ) := by
      have hnat : (badSet c M).card ≤
          ∑ p ∈ Nat.primesLE (2 * k), (badCarrySet p M).card +
            ∑ p ∈ Nat.primesLE (2 * k), (badSpikeSetStd c p M).card := by
        rw [badSet_def, ← Finset.sum_add_distrib]
        exact Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun p _ ↦ Finset.card_union_le _ _)
      exact_mod_cast hnat
    have hcarry := carry_sum_lt hc hM1 hlogM_pos hu100 habs2c hu_c hM_pow20
    have hspike := spike_sum_lt hc hk_pos hlogM_gt1 hlogM_c hM_pow4
    exact_mod_cast (by linarith : ((badSet c M).card : ℝ) < (M + 1 : ℝ))

/-! ### Existence of Good `m` and Main Logarithmic Gap Window -/

/-- Existence of a carry-rich, spike-free integer `m ∈ [M, 2 * M]` for all primes
`p ≤ 2 * ⌊c * log M⌋₊`. -/
theorem exists_good_m {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ m ∈ Finset.Icc M (2 * M), ∀ p : ℕ, p.Prime → p ≤ 2 * ⌊c * Real.log M⌋₊ →
        expectedLargeDigits p M / 2 ≤ (largeDigitCount p M m : ℝ) ∧
          maxIntervalVal p m ⌊c * Real.log M⌋₊ <
            spikeRadius p ⌊c * Real.log M⌋₊ + spikeSlack M := by
  obtain ⟨M₀, hM₀⟩ := badSet_card_lt hc
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hbad_lt := hM₀ M hM
  have hIcc_card : (Finset.Icc M (2 * M)).card = M + 1 := by rw [Nat.card_Icc]; omega
  have hsdiff_pos : 0 < (Finset.Icc M (2 * M) \ badSet c M).card := by
    rw [Finset.card_sdiff_of_subset (badSet_subset_Icc c M), hIcc_card]
    omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨hm_Icc, hm_not_bad⟩ := Finset.mem_sdiff.mp hm
  refine ⟨m, hm_Icc, fun p hp hpk ↦ ?_⟩
  have hp_mem : p ∈ Nat.primesLE (2 * ⌊c * Real.log M⌋₊) := by
    rw [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_le, hpk⟩, hp⟩
  have hnot_or : ¬ (m ∈ badCarrySet p M ∨ m ∈ badSpikeSetStd c p M) := fun h ↦
    hm_not_bad (mem_badSet.mpr ⟨p, hp_mem, h⟩)
  constructor
  · by_contra hlt
    push Not at hlt
    exact hnot_or (Or.inl (mem_badCarrySet.mpr ⟨hm_Icc, hlt⟩))
  · by_contra hle
    push Not at hle
    exact hnot_or (Or.inr (mem_badSpikeSetStd.mpr ⟨hm_Icc, hle⟩))

/-- Existence of `m ∈ [M, 2 * M]` realizing the factorial divisibility
`(m + k)! * m! ∣ (2 * m)! * k!` at scale `k = ⌊c * log M⌋₊`. -/
theorem exists_good_m_factorial_dvd {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ m ∈ Finset.Icc M (2 * M),
        let k := ⌊c * Real.log M⌋₊
        (m + k)! * m ! ∣ (2 * m)! * k ! := by
  obtain ⟨M₁, hM₁⟩ := threshold_ineq hc
  obtain ⟨M₂, hM₂⟩ := exists_good_m hc
  refine ⟨max M₁ M₂, fun M hM ↦ ?_⟩
  obtain ⟨m, hm_Icc, hm_good⟩ := hM₂ M (le_trans (le_max_right _ _) hM)
  refine ⟨m, hm_Icc, ?_⟩
  dsimp only
  set k := ⌊c * Real.log M⌋₊
  rw [factorial_dvd_iff_choose_dvd]
  refine choose_dvd_of_forall_maxIntervalVal_le_kappa fun p hp ↦ ?_
  by_cases hpk : p ≤ 2 * k
  · obtain ⟨hcarry, hspike⟩ := hm_good p hp hpk
    have hthresh := hM₁ M (le_trans (le_max_left _ _) hM) p hp hpk
    have hspikeR : (maxIntervalVal p m k : ℝ) < (spikeRadius p k : ℝ) + (spikeSlack M : ℝ) := by
      exact_mod_cast hspike
    have hlt_count : maxIntervalVal p m k < largeDigitCount p M m := by
      exact_mod_cast (by linarith : (maxIntervalVal p m k : ℝ) < (largeDigitCount p M m : ℝ))
    exact hlt_count.le.trans (largeDigitCount_le_kappa hp M m)
  · push Not at hpk
    exact (large_prime_kappa_ge hp hpk).1

/-- Main logarithmic gap window theorem: for any `0 < C₁ < C₂` and `0 < ε < 1 / 2`, there exist
infinitely many triples `(a, b, n) ∈ ℕ³` with `ε * n ≤ a, b ≤ (1 - ε) * n`,
`a! * b! ∣ n! * (a + b - n)!`, and `C₁ * log n < a + b - n < C₂ * log n`. -/
theorem logarithmic_gap_window {C₁ C₂ ε : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ < C₂)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    Set.Infinite {t : ℕ × ℕ × ℕ |
      let (a, b, n) := t
      ε * (n : ℝ) ≤ a ∧ (a : ℝ) ≤ (1 - ε) * (n : ℝ) ∧
      ε * (n : ℝ) ≤ b ∧ (b : ℝ) ≤ (1 - ε) * (n : ℝ) ∧
      n ≤ a + b ∧
      a ! * b ! ∣ n ! * (a + b - n)! ∧
      C₁ * Real.log n < ((a + b - n : ℕ) : ℝ) ∧
      ((a + b - n : ℕ) : ℝ) < C₂ * Real.log n} := by
  let S : Set (ℕ × ℕ × ℕ) := {t : ℕ × ℕ × ℕ |
    let (a, b, n) := t
    ε * (n : ℝ) ≤ a ∧ (a : ℝ) ≤ (1 - ε) * (n : ℝ) ∧
    ε * (n : ℝ) ≤ b ∧ (b : ℝ) ≤ (1 - ε) * (n : ℝ) ∧
    n ≤ a + b ∧
    a ! * b ! ∣ n ! * (a + b - n)! ∧
    C₁ * Real.log n < ((a + b - n : ℕ) : ℝ) ∧
    ((a + b - n : ℕ) : ℝ) < C₂ * Real.log n}
  let c : ℝ := (C₁ + C₂) / 2
  have hc_def : c = (C₁ + C₂) / 2 := rfl
  have hc : 0 < c := by linarith
  have hC₁c : C₁ < c := by linarith
  have hcC₂ : c < C₂ := by linarith
  obtain ⟨M₀, hM₀⟩ := exists_good_m_factorial_dvd hc
  have h_unbounded : ∀ N : ℕ, ∃ t ∈ S, N ≤ t.2.2 := by
    intro N
    let M_log := Nat.ceil (Real.exp ((C₁ * Real.log 4 + 1) / (c - C₁))) + 2
    let M_eps := Nat.ceil ((2 * c / (1 - 2 * ε)) ^ 2) + 2
    let M := max N (max M₀ (max M_log M_eps))
    obtain ⟨m, hm_Icc, hdvd⟩ := hM₀ M (le_trans (le_max_left _ _) (le_max_right _ _))
    dsimp only at hdvd
    set k := ⌊c * Real.log M⌋₊
    obtain ⟨hMm, hm2M⟩ := Finset.mem_Icc.mp hm_Icc
    have hM_log : M_log ≤ M :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hM_eps : M_eps ≤ M :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hlogM_lower : (C₁ * Real.log 4 + 1) / (c - C₁) ≤ Real.log M :=
      le_log_of_ceil_exp_le hM_log
    have hM_ge_eps : (2 * c / (1 - 2 * ε)) ^ 2 ≤ (M : ℝ) := by
      have h1 : (Nat.ceil ((2 * c / (1 - 2 * ε)) ^ 2) : ℝ) ≤ M := by
        exact_mod_cast (by omega : Nat.ceil ((2 * c / (1 - 2 * ε)) ^ 2) ≤ M)
      exact (Nat.le_ceil _).trans h1
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    have hm1 : 1 ≤ m := hM1.trans hMm
    have hk_le_eps : (k : ℝ) ≤ (1 - 2 * ε) * (m : ℝ) := by
      have h12e : 0 < 1 - 2 * ε := by linarith
      have hsqrt_ge : 2 * c / (1 - 2 * ε) ≤ Real.sqrt M := by
        rw [← Real.sqrt_sq (div_nonneg (by positivity) h12e.le)]
        exact Real.sqrt_le_sqrt hM_ge_eps
      have hlogM_sqrt : Real.log M ≤ 2 * Real.sqrt M := by
        have hlog_eq : Real.log M = 2 * Real.log (Real.sqrt M) := by
          rw [← Real.sq_sqrt hM_pos.le, Real.log_pow]
          norm_num
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM_pos)]
      have hc_le : c * Real.log M ≤ (1 - 2 * ε) * (M : ℝ) := by
        have hmul : 2 * c ≤ (1 - 2 * ε) * Real.sqrt M := by
          linarith [(div_le_iff₀ h12e).mp hsqrt_ge]
        calc
          c * Real.log M ≤ c * (2 * Real.sqrt M) := mul_le_mul_of_nonneg_left hlogM_sqrt hc.le
          _ = (2 * c) * Real.sqrt M := by ring
          _ ≤ ((1 - 2 * ε) * Real.sqrt M) * Real.sqrt M :=
              mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
          _ = (1 - 2 * ε) * (M : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hM_pos.le]
      have hk_le : (k : ℝ) ≤ c * Real.log M :=
        Nat.floor_le (mul_nonneg hc.le (Real.log_nonneg (by exact_mod_cast hM1)))
      have hMm_R : (M : ℝ) ≤ m := by exact_mod_cast hMm
      nlinarith
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    have hlog2m_pos : 0 < Real.log ((2 * m : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * m))
    have hlogM_lt_log2m : Real.log M < Real.log ((2 * m : ℕ) : ℝ) :=
      Real.log_lt_log hM_pos (by exact_mod_cast (by omega : M < 2 * m))
    have hlog2m_le_log4M : Real.log ((2 * m : ℕ) : ℝ) ≤ Real.log 4 + Real.log M := by
      have hle : ((2 * m : ℕ) : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ 4 * M)
      calc
        Real.log ((2 * m : ℕ) : ℝ) ≤ Real.log (4 * (M : ℝ)) := Real.log_le_log h2m_pos hle
        _ = Real.log 4 + Real.log M := Real.log_mul (by norm_num) hM_pos.ne'
    have hsub_eq : m + k + m - 2 * m = k := by omega
    refine ⟨(m + k, m, 2 * m), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have h1 : ε * ((2 * m : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; nlinarith
      push_cast; linarith [show (0 : ℝ) ≤ k by positivity]
    · push_cast; linarith
    · push_cast; nlinarith
    · push_cast; nlinarith
    · omega
    · simpa [hsub_eq] using hdvd
    · rw [hsub_eq]
      have hcm : C₁ * Real.log 4 + 1 ≤ (c - C₁) * Real.log M := by
        linarith [(div_le_iff₀ (by linarith : 0 < c - C₁)).mp hlogM_lower]
      have hfloor_lt : c * Real.log M < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      nlinarith
    · rw [hsub_eq]
      have hk_le : (k : ℝ) ≤ c * Real.log M :=
        Nat.floor_le (mul_nonneg hc.le (Real.log_nonneg (by exact_mod_cast hM1)))
      have hc1 : c * Real.log M ≤ c * Real.log ((2 * m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlogM_lt_log2m.le hc.le
      have hc2 : c * Real.log ((2 * m : ℕ) : ℝ) < C₂ * Real.log ((2 * m : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_right hcC₂ hlog2m_pos
      linarith
    · have hN : N ≤ M := le_max_left _ _
      dsimp only
      omega
  intro hfin
  classical
  let F := hfin.toFinset
  let N₀ := F.sup (fun t : ℕ × ℕ × ℕ ↦ t.2.2) + 1
  obtain ⟨t, htS, htN⟩ := h_unbounded N₀
  have htF : t ∈ F := hfin.mem_toFinset.mpr htS
  have hle : t.2.2 ≤ F.sup (fun t : ℕ × ℕ × ℕ ↦ t.2.2) :=
    Finset.le_sup (f := fun t : ℕ × ℕ × ℕ ↦ t.2.2) htF
  omega

end Papers.arxiv_2601_07421
