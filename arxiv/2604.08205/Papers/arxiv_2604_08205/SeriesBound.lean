module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Bienkowski, Julien Dallot, Dominik
   Danelski, Maciej Pacut, Stefan Schmid, "Competitive Transaction Admission in PCNs: Online
   Knapsack with Positive and Negative Items", arXiv:2604.08205,
   https://arxiv.org/abs/2604.08205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Sequence Bounds and Analytic Thresholds (Section 5)

This module formalizes Lemma 1 (`\label{lem:series_bound}`, `main.tex:466-511`) of
`arXiv:2604.08205` on the sequence `U₀ = 1`, `U_{n+1} = U_n * exp(1 / U_n)`, together with the
analytic logarithm thresholds separating the capacity bound `B ≥ 4.1` (where `B * ln(ln B) ≥ ln B`)
from the counterexample value `B = 4.01` (`4.01 * ln(ln 4.01) < ln 4.01`).

## Main definitions

* `Papers.arxiv_2604_08205.expSeries`: the sequence `U_n` with `U₀ = 1` and
  `U_{n+1} = U_n * exp(1 / U_n)`.

## Main results

* `Papers.arxiv_2604_08205.expSeries_ge_add_one`: helper lower bound `n + 1 ≤ U_n`.
* `Papers.arxiv_2604_08205.lem_series_bound`: Lemma 1,
  `n + (1/2) * ln(n + 1) ≤ U_n ≤ n + (1/2) * ln(n + 1) + 3` for all `n : ℕ`.
* `Papers.arxiv_2604_08205.log_le_mul_log_log_of_ge_4_1`: `ln B ≤ B * ln(ln B)` for `B ≥ 4.1`.
* `Papers.arxiv_2604_08205.log_4_01_bounds` and
  `Papers.arxiv_2604_08205.mul_log_log_lt_log_4_01`: analytic bounds at `B = 4.01`.
-/

public section

namespace Papers.arxiv_2604_08205

/-! ### The recurrence `U₀ = 1`, `U_{n+1} = U_n * exp(1 / U_n)` -/

/-- The sequence `U_n` from Lemma 1: `U₀ = 1` and
`U_{n+1} = U_n * exp (1 / U_n)`. -/
@[expose] noncomputable def expSeries : ℕ → ℝ
  | 0 => 1
  | n + 1 => expSeries n * Real.exp (1 / expSeries n)

@[simp] theorem expSeries_zero : expSeries 0 = 1 := rfl

@[simp] theorem expSeries_succ (n : ℕ) :
    expSeries (n + 1) = expSeries n * Real.exp (1 / expSeries n) := rfl

/-- Helper lower bound (`main.tex:482`): `n + 1 ≤ U_n` for all `n : ℕ`. -/
theorem expSeries_ge_add_one (n : ℕ) : (n : ℝ) + 1 ≤ expSeries n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < expSeries n := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hexp : 1 + 1 / expSeries n ≤ Real.exp (1 / expSeries n) := by
      linarith [Real.add_one_le_exp (1 / expSeries n)]
    have hstep : expSeries n + 1 ≤ expSeries (n + 1) := by
      calc expSeries n + 1
          = expSeries n * (1 + 1 / expSeries n) := by field_simp
        _ ≤ expSeries n * Real.exp (1 / expSeries n) :=
            mul_le_mul_of_nonneg_left hexp hpos.le
        _ = expSeries (n + 1) := rfl
    push_cast
    linarith

theorem expSeries_pos (n : ℕ) : 0 < expSeries n := by
  have h := expSeries_ge_add_one n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private theorem exp_le_cubic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 3 := by
  have hb := Real.exp_bound' h0 h1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, div_one] at hb
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg h0 3
  linarith

private theorem sum_inv_sq_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    suffices h : ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
        2 - 1 / ((m : ℝ) + 1) by
      have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiff : (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤
          1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
        rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      have heq : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [heq]
      linarith

private theorem expSeries_le_harmonic (n : ℕ) :
    expSeries n ≤ (n : ℝ) + 1 + (1 / 2 : ℝ) * (harmonic n : ℝ) +
      (1 / 3 : ℝ) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    have hUge : (n : ℝ) + 1 ≤ expSeries n := expSeries_ge_add_one n
    have hUpos : 0 < expSeries n := expSeries_pos n
    have hUge1 : 1 ≤ expSeries n := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hx0 : 0 ≤ 1 / expSeries n := by positivity
    have hx1 : 1 / expSeries n ≤ 1 := (div_le_one hUpos).mpr hUge1
    have hcub := exp_le_cubic hx0 hx1
    have hstep1 : expSeries (n + 1) ≤
        expSeries n + 1 + 1 / (2 * expSeries n) + 1 / (3 * expSeries n ^ 2) := by
      calc expSeries (n + 1)
          = expSeries n * Real.exp (1 / expSeries n) := rfl
        _ ≤ expSeries n * (1 + 1 / expSeries n + (1 / expSeries n) ^ 2 / 2 +
              (1 / expSeries n) ^ 3 / 3) :=
            mul_le_mul_of_nonneg_left hcub hUpos.le
        _ = expSeries n + 1 + 1 / (2 * expSeries n) + 1 / (3 * expSeries n ^ 2) := by
            field_simp
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv1 : 1 / (2 * expSeries n) ≤ (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ := by
      have h1 : (2 * expSeries n)⁻¹ ≤ (2 * ((n : ℝ) + 1))⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      calc 1 / (2 * expSeries n) = (2 * expSeries n)⁻¹ := one_div _
        _ ≤ (2 * ((n : ℝ) + 1))⁻¹ := h1
        _ = (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ := by rw [mul_inv, one_div]
    have hinv2 : 1 / (3 * expSeries n ^ 2) ≤ (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) := by
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ expSeries n ^ 2 := by nlinarith
      have h1 : (1 : ℝ) / expSeries n ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hsq
      calc 1 / (3 * expSeries n ^ 2) = (1 / 3 : ℝ) * (1 / expSeries n ^ 2) := by ring
        _ ≤ (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) := by linarith
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Finset.sum_range_succ]
    push_cast
    linarith

/-- Upper bound of Lemma 1:
`U_n ≤ n + (1/2) * ln (n + 1) + 3` for all `n : ℕ`. -/
theorem expSeries_le (n : ℕ) :
    expSeries n ≤ (n : ℝ) + (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) + 3 := by
  have h1 := expSeries_le_harmonic n
  have h2 := sum_inv_sq_le_two n
  have h3 : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have hlog : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    cases n with
    | zero => simp
    | succ m =>
      refine Real.log_le_log (by positivity) ?_
      push_cast
      linarith
  linarith

private theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hx_eq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hsub : Real.log (Real.sqrt x / 2) ≤ Real.sqrt x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdiv : Real.log (Real.sqrt x / 2) = Real.log (Real.sqrt x) - Real.log 2 :=
    Real.log_div hy.ne' (by norm_num)
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hx_eq]
    rw [Real.log_pow]
    norm_num
  linarith

private theorem log_three_lt : Real.log 3 < 1.11 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (1.11 : ℝ) ≤ Real.exp 0.11 := by linarith [Real.add_one_le_exp (0.11 : ℝ)]
  have hsplit : Real.exp (1.11 : ℝ) = Real.exp 1 * Real.exp 0.11 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith

private theorem inv_two_sqrt_two_lt : 1 / (2 * Real.sqrt 2) < (0.36 : ℝ) := by
  have hpos : 0 < 2 * Real.sqrt 2 := by positivity
  rw [div_lt_iff₀ hpos]
  have hsq : (1 : ℝ) < (0.36 * (2 * Real.sqrt 2)) ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hs2]
  nlinarith [sq_nonneg (0.36 * (2 * Real.sqrt 2) - 1)]

private theorem expSeries_lower_telescope (n : ℕ) :
    1 + (n : ℝ) + (1 / 2 : ℝ) * (Real.log ((n : ℝ) + 3) - Real.log 3) -
      (1 / 2 : ℝ) * (1 / Real.sqrt 2 - 1 / Real.sqrt ((n : ℝ) + 2)) ≤ expSeries n := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    have hUpos : 0 < expSeries n := expSeries_pos n
    have hU_ub : expSeries n ≤ ((n : ℝ) + 3) + (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) := by
      linarith [expSeries_le n]
    -- U_{n+1} ≥ U_n + 1 + 1 / (2 U_n) via quadratic lower bound for exp
    have hquad : 1 + (1 / expSeries n) + (1 / expSeries n) ^ 2 / 2 ≤
        Real.exp (1 / expSeries n) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 1 / expSeries n) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one] at h
      linarith
    have hstep_exp : expSeries n + 1 + 1 / (2 * expSeries n) ≤ expSeries (n + 1) := by
      calc expSeries n + 1 + 1 / (2 * expSeries n)
          = expSeries n * (1 + (1 / expSeries n) + (1 / expSeries n) ^ 2 / 2) := by
              field_simp
        _ ≤ expSeries n * Real.exp (1 / expSeries n) :=
            mul_le_mul_of_nonneg_left hquad hUpos.le
        _ = expSeries (n + 1) := rfl
    -- Lower bound 1 / U_n ≥ 1/(n+3) - (1/2) * ln(n+1) / (n+3)^2
    set a : ℝ := (n : ℝ) + 3
    set b : ℝ := (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1)
    have ha : 0 < a := by positivity
    have hb : 0 ≤ b := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    have hinv_U : 1 / a - b / a ^ 2 ≤ 1 / expSeries n := by
      have h1 : 1 / (a + b) ≤ 1 / expSeries n := one_div_le_one_div_of_le hUpos hU_ub
      have h2 : 1 / a - 1 / (a + b) = b / (a * (a + b)) := by
        field_simp
        ring
      have h3 : b / (a * (a + b)) ≤ b / a ^ 2 := by
        refine div_le_div_of_nonneg_left hb (by positivity) ?_
        nlinarith
      linarith
    -- Bound b / a^2 ≤ 1 / sqrt(n+2) - 1 / sqrt(n+3)
    have hlog_sq : Real.log ((n : ℝ) + 1) ≤ Real.sqrt a := by
      calc Real.log ((n : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) := log_le_sqrt (by positivity)
        _ ≤ Real.sqrt a := Real.sqrt_le_sqrt (by dsimp [a]; linarith)
    have hsqrt_step : (1 / 2 : ℝ) * Real.sqrt a / a ^ 2 ≤
        1 / Real.sqrt ((n : ℝ) + 2) - 1 / Real.sqrt a := by
      have ha2 : 0 < (n : ℝ) + 2 := by positivity
      have hs1 : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr ha2
      have hs2 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hsle : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt a :=
        Real.sqrt_le_sqrt (by dsimp [a]; linarith)
      have hdiff_eq : (Real.sqrt a - Real.sqrt ((n : ℝ) + 2)) *
          (Real.sqrt a + Real.sqrt ((n : ℝ) + 2)) = 1 := by
        have hsq1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
        have hsq2 : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt ha2.le
        dsimp [a] at hsq1 ⊢
        nlinarith
      have hsub_eq : 1 / Real.sqrt ((n : ℝ) + 2) - 1 / Real.sqrt a =
          1 / (Real.sqrt ((n : ℝ) + 2) * Real.sqrt a *
            (Real.sqrt a + Real.sqrt ((n : ℝ) + 2))) := by
        rw [div_sub_div _ _ hs1.ne' hs2.ne']
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have hfac : (1 * Real.sqrt a - Real.sqrt ((n : ℝ) + 2) * 1) *
            (Real.sqrt ((n : ℝ) + 2) * Real.sqrt a * (Real.sqrt a + Real.sqrt ((n : ℝ) + 2))) =
            Real.sqrt ((n : ℝ) + 2) * Real.sqrt a *
              ((Real.sqrt a - Real.sqrt ((n : ℝ) + 2)) *
                (Real.sqrt a + Real.sqrt ((n : ℝ) + 2))) := by ring
        rw [hfac, hdiff_eq]
        ring
      rw [hsub_eq]
      have hnum : (1 / 2 : ℝ) * Real.sqrt a / a ^ 2 = 1 / (2 * a * Real.sqrt a) := by
        have hsq1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
        rw [div_eq_div_iff (by positivity) (by positivity)]
        nlinarith
      rw [hnum]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      have hmul : Real.sqrt ((n : ℝ) + 2) * Real.sqrt a ≤ a := by nlinarith
      nlinarith
    have hb_bound : b / a ^ 2 ≤ 1 / Real.sqrt ((n : ℝ) + 2) - 1 / Real.sqrt a := by
      have h1 : b / a ^ 2 ≤ (1 / 2 : ℝ) * Real.sqrt a / a ^ 2 :=
        div_le_div_of_nonneg_right (by dsimp [b]; linarith) (by positivity)
      exact h1.trans hsqrt_step
    -- Bound 1 / a ≥ ln(a + 1) - ln(a)
    have hlog_step : Real.log (a + 1) - Real.log a ≤ 1 / a := by
      have hdiv : Real.log ((a + 1) / a) = Real.log (a + 1) - Real.log a :=
        Real.log_div (by positivity) ha.ne'
      have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < (a + 1) / a)
      have hsimp : (a + 1) / a - 1 = 1 / a := by field_simp; ring
      linarith
    have hhalf : 1 / (2 * expSeries n) = (1 / 2 : ℝ) * (1 / expSeries n) := by ring
    have ha_next : ((n + 1 : ℕ) : ℝ) + 3 = a + 1 := by dsimp [a]; push_cast; ring
    have ha_prev : ((n + 1 : ℕ) : ℝ) + 2 = a := by dsimp [a]; push_cast; ring
    rw [ha_next, ha_prev]
    push_cast
    linarith

/-- Lower bound of Lemma 1:
`n + (1/2) * ln (n + 1) ≤ U_n` for all `n : ℕ`. -/
theorem le_expSeries (n : ℕ) :
    (n : ℝ) + (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) ≤ expSeries n := by
  have htel := expSeries_lower_telescope n
  have hlog_mono : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog3 := log_three_lt
  have hsq2 := inv_two_sqrt_two_lt
  have hsq2' : (1 / 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
  have hsq_pos : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 2) := by positivity
  linarith

/-- **Lemma 1 (`\label{lem:series_bound}`, `main.tex:466-473`)**: for every `n : ℕ`,
`n + (1/2) * ln(n + 1) ≤ U_n ≤ n + (1/2) * ln(n + 1) + 3`. -/
theorem lem_series_bound (n : ℕ) :
    (n : ℝ) + (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) ≤ expSeries n ∧
      expSeries n ≤ (n : ℝ) + (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) + 3 :=
  ⟨le_expSeries n, expSeries_le n⟩

/-! ### Analytic bounds for capacity thresholds `B = 4.1` and `B = 4.01` -/

private theorem exp_one_lt_4_1 : Real.exp 1 < (4.1 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private theorem exp_one_lt_4_01 : Real.exp 1 < (4.01 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private theorem exp_ub_7 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 * 8 / (5040 * 7) := by
  have hb := Real.exp_bound' h0 h1 (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, div_one] at hb
  linarith

private theorem exp_lb_7 {x : ℝ} (h0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have hb := Real.sum_le_exp_of_nonneg h0 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one] at hb
  linarith

/-- Sharp rational bounds on `ln 4.1`. -/
theorem log_4_1_bounds : (1.41095 : ℝ) ≤ Real.log 4.1 ∧ Real.log 4.1 ≤ (1.41102 : ℝ) := by
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have hsplit : Real.exp (1.41095 : ℝ) = Real.exp 1 * Real.exp 0.41095 := by
      rw [← Real.exp_add]; norm_num
    have hub := exp_ub_7 (x := (0.41095 : ℝ)) (by norm_num) (by norm_num)
    have hub_num : (1 : ℝ) + 0.41095 + 0.41095 ^ 2 / 2 + 0.41095 ^ 3 / 6 + 0.41095 ^ 4 / 24 +
        0.41095 ^ 5 / 120 + 0.41095 ^ 6 / 720 + 0.41095 ^ 7 * 8 / (5040 * 7) ≤ 1.50825 := by
      norm_num
    rw [hsplit]
    have hpos : 0 ≤ Real.exp 0.41095 := (Real.exp_pos _).le
    nlinarith
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsplit : Real.exp (1.41102 : ℝ) = Real.exp 1 * Real.exp 0.41102 := by
      rw [← Real.exp_add]; norm_num
    have hlb := exp_lb_7 (x := (0.41102 : ℝ)) (by norm_num)
    have hlb_num : (1.508355 : ℝ) ≤ 1 + 0.41102 + 0.41102 ^ 2 / 2 + 0.41102 ^ 3 / 6 +
        0.41102 ^ 4 / 24 + 0.41102 ^ 5 / 120 + 0.41102 ^ 6 / 720 := by
      norm_num
    rw [hsplit]
    nlinarith

/-- At `B = 4.1`, `ln 4.1 ≤ 4.1 * ln (ln 4.1)`. -/
theorem log_le_mul_log_log_4_1 : Real.log 4.1 ≤ 4.1 * Real.log (Real.log 4.1) := by
  have ⟨hlo, hhi⟩ := log_4_1_bounds
  have hlog_pos : 0 < Real.log 4.1 := by linarith
  rw [show Real.log 4.1 ≤ 4.1 * Real.log (Real.log 4.1) ↔
      Real.log 4.1 / 4.1 ≤ Real.log (Real.log 4.1) by
    rw [div_le_iff₀ (by norm_num)]; ring_nf]
  rw [Real.le_log_iff_exp_le hlog_pos]
  have hx_le : Real.log 4.1 / 4.1 ≤ 1.41102 / 4.1 :=
    div_le_div_of_nonneg_right hhi (by norm_num)
  have hexp_mono : Real.exp (Real.log 4.1 / 4.1) ≤ Real.exp (1.41102 / 4.1) :=
    Real.exp_le_exp.mpr hx_le
  have hub := exp_ub_7 (x := (1.41102 / 4.1 : ℝ)) (by norm_num) (by norm_num)
  have hnum : (1 : ℝ) + 1.41102 / 4.1 + (1.41102 / 4.1) ^ 2 / 2 + (1.41102 / 4.1) ^ 3 / 6 +
      (1.41102 / 4.1) ^ 4 / 24 + (1.41102 / 4.1) ^ 5 / 120 + (1.41102 / 4.1) ^ 6 / 720 +
      (1.41102 / 4.1) ^ 7 * 8 / (5040 * 7) ≤ 1.41095 := by
    norm_num
  linarith

/-- For all `B ≥ 4.1`, `ln B ≤ B * ln (ln B)` (equivalently `1 ≤ B * ln(ln B) / ln B`). -/
theorem log_le_mul_log_log_of_ge_4_1 {B : ℝ} (hB : 4.1 ≤ B) :
    Real.log B ≤ B * Real.log (Real.log B) := by
  let g : ℝ → ℝ := fun x => x * Real.log (Real.log x) - Real.log x
  have hderiv : ∀ x ∈ Set.Ici (4.1 : ℝ),
      HasDerivAt g (Real.log (Real.log x) + 1 / Real.log x - 1 / x) x := by
    intro x hx
    have hx_gt : Real.exp 1 < x := lt_of_lt_of_le exp_one_lt_4_1 hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx_gt
    have hlog_gt1 : 1 < Real.log x := by
      rwa [Real.lt_log_iff_exp_lt hx_pos]
    have hlog_pos : 0 < Real.log x := by linarith
    have hd_log : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx_pos.ne'
    have hd_loglog : HasDerivAt (fun y => Real.log (Real.log y)) ((Real.log x)⁻¹ * x⁻¹) x :=
      (Real.hasDerivAt_log hlog_pos.ne').comp x hd_log
    have hd_mul : HasDerivAt (fun y => y * Real.log (Real.log y))
        (1 * Real.log (Real.log x) + x * ((Real.log x)⁻¹ * x⁻¹)) x :=
      (hasDerivAt_id x).mul hd_loglog
    have hd_sub := hd_mul.sub hd_log
    convert hd_sub using 1
    field_simp
  have hmono : MonotoneOn g (Set.Ici (4.1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 4.1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 4.1 ≤ x := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx_gt : Real.exp 1 < x := lt_of_lt_of_le exp_one_lt_4_1 hx'
      have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx_gt
      have hlog_gt1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx_gt
      have hlog_pos : 0 < Real.log x := by linarith
      have hloglog_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog_gt1.le
      have hlog_lt_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
      have hinv : 1 / x ≤ 1 / Real.log x := one_div_le_one_div_of_le hlog_pos hlog_lt_x
      linarith
  have h41 : 0 ≤ g 4.1 := by dsimp [g]; linarith [log_le_mul_log_log_4_1]
  have hge := hmono (le_rfl : (4.1 : ℝ) ∈ Set.Ici 4.1) hB hB
  dsimp [g] at h41 hge
  linarith

/-- Rational bounds on `ln 4.01`, used in the counterexample to Theorem 2 at `B = 4.01`. -/
theorem log_4_01_bounds : (1.388 : ℝ) ≤ Real.log 4.01 ∧ Real.log 4.01 ≤ (1.390 : ℝ) := by
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have hsplit : Real.exp (1.388 : ℝ) = Real.exp 1 * Real.exp 0.388 := by
      rw [← Real.exp_add]; norm_num
    have hub := exp_ub_7 (x := (0.388 : ℝ)) (by norm_num) (by norm_num)
    have hnum : (1 : ℝ) + 0.388 + 0.388 ^ 2 / 2 + 0.388 ^ 3 / 6 + 0.388 ^ 4 / 24 +
        0.388 ^ 5 / 120 + 0.388 ^ 6 / 720 + 0.388 ^ 7 * 8 / (5040 * 7) ≤ 1.4741 := by
      norm_num
    rw [hsplit]
    have hpos : 0 ≤ Real.exp 0.388 := (Real.exp_pos _).le
    nlinarith
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsplit : Real.exp (1.390 : ℝ) = Real.exp 1 * Real.exp 0.390 := by
      rw [← Real.exp_add]; norm_num
    have hlb := exp_lb_7 (x := (0.390 : ℝ)) (by norm_num)
    have hnum : (1.4769 : ℝ) ≤ 1 + 0.390 + 0.390 ^ 2 / 2 + 0.390 ^ 3 / 6 +
        0.390 ^ 4 / 24 + 0.390 ^ 5 / 120 + 0.390 ^ 6 / 720 := by
      norm_num
    rw [hsplit]
    nlinarith

/-- At `B = 4.01`, `4.01 * ln (ln 4.01) < ln 4.01`, refuting the claim in `main.tex:423`. -/
theorem mul_log_log_lt_log_4_01 : 4.01 * Real.log (Real.log 4.01) < Real.log 4.01 := by
  have ⟨hlo, hhi⟩ := log_4_01_bounds
  have hlog_pos : 0 < Real.log 4.01 := by linarith
  suffices h : Real.log (Real.log 4.01) < Real.log 4.01 / 4.01 by
    exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 4.01)).mp h
  rw [Real.log_lt_iff_lt_exp hlog_pos]
  have hx_ge : (1.388 / 4.01 : ℝ) ≤ Real.log 4.01 / 4.01 :=
    div_le_div_of_nonneg_right hlo (by norm_num)
  have hexp_mono : Real.exp (1.388 / 4.01) ≤ Real.exp (Real.log 4.01 / 4.01) :=
    Real.exp_le_exp.mpr hx_ge
  have hlb := exp_lb_7 (x := (1.388 / 4.01 : ℝ)) (by norm_num)
  have hnum : (1.413 : ℝ) < 1 + 1.388 / 4.01 + (1.388 / 4.01) ^ 2 / 2 +
      (1.388 / 4.01) ^ 3 / 6 + (1.388 / 4.01) ^ 4 / 24 + (1.388 / 4.01) ^ 5 / 120 +
      (1.388 / 4.01) ^ 6 / 720 := by
    norm_num
  linarith

end Papers.arxiv_2604_08205
