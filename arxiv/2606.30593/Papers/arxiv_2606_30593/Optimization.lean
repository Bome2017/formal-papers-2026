module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omran Ahmadi, Hassan Norouzi, "A Polynomial
   Improvement of Naslund--Sawin Bound for Sunflower-Free Families Using Triangular Tensors",
   arXiv:2606.30593, https://arxiv.org/abs/2606.30593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30593.ParameterizedBound
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Optimization of the Parameterized Bound and Main Theorem

This module formalizes Section 5.3 and `\label{MainTheorem}` (`main.tex:122-127, 1035-1118`)
of Ahmadi and Norouzi (`arXiv:2606.30593`), optimizing the parameterized slice-rank bound
`thm_parameterized` from `Papers.arxiv_2606_30593.ParameterizedBound`:

1. **Binomial ratio and tail estimates**: consecutive ratio bounds below `n / 3` and `2 * n / 5`,
   giving `layerDim_third_sub_le` for `D(n / 3 - t)` and `monomialCount_third_add_le` for
   `N(n - 2 * (n / 3 - t))`.
2. **Optimal shift `optShift n = ⌊(1 / 3) log_2 n⌋`**: `optShift_eq_floor_logb`,
   `optShift_le_third`, `five_mul_rA_le_two_mul`, `two_pow_optShift_bounds`, the explicit bound
   `card_le_explicit_optimized`, and `main_bound_choose_rpow` (`O(n^(2/3) * n.choose (n / 3))`).
3. **Main Theorem**: combining `main_bound_choose_rpow` with
   `choose_third_le_rpow_stirling` establishes `main_theorem`, `main_theorem_all_pos` (all
   `n ≥ 1`), and `main_theorem_uniform_isBigO` (`O(n^(1/6) * (3 / 2^(2/3))^n)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2606_30593

public section

/-! ### 1. Binomial Ratio and Tail Bounds -/

/-- For `t ≤ n / 3`, `2 ^ t * n.choose (n / 3 - t) ≤ n.choose (n / 3)`. -/
theorem choose_sub_le_choose_div_two_pow {n t : ℕ} (ht : t ≤ n / 3) :
    2 ^ t * n.choose (n / 3 - t) ≤ n.choose (n / 3) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t ≤ n / 3 := by omega
    have hsub : n / 3 - (t + 1) + 1 = n / 3 - t := by omega
    have hstep : 2 * n.choose (n / 3 - (t + 1)) ≤ n.choose (n / 3 - t) := by
      rw [← hsub]
      exact two_mul_choose_le_choose_succ (by omega)
    calc 2 ^ (t + 1) * n.choose (n / 3 - (t + 1))
        = 2 ^ t * (2 * n.choose (n / 3 - (t + 1))) := by ring
      _ ≤ 2 ^ t * n.choose (n / 3 - t) := Nat.mul_le_mul_left _ hstep
      _ ≤ n.choose (n / 3) := ih ht'

/-- For `r ≤ n / 3`, `∑ i ∈ Finset.range r, n.choose i ≤ n.choose r`. -/
theorem sum_range_choose_lt_le_choose {n r : ℕ} (hr : r ≤ n / 3) :
    ∑ i ∈ Finset.range r, n.choose i ≤ n.choose r := by
  cases r with
  | zero => simp
  | succ k =>
    have h1 : ∑ i ∈ Finset.range (k + 1), n.choose i ≤ 2 * n.choose k :=
      sum_choose_le_two_mul_choose (by omega)
    have h2 : 2 * n.choose k ≤ n.choose (k + 1) :=
      two_mul_choose_le_choose_succ (by omega)
    exact h1.trans h2

/-- For `r ≤ n / 3`, `layerDim n r ≤ (n + 3) * n.choose r`. -/
theorem layerDim_le_of_le_third {n r : ℕ} (hr : r ≤ n / 3) :
    layerDim n r ≤ (n + 3) * n.choose r := by
  rw [layerDim_def]
  have h1 : 2 * ∑ i ∈ Finset.range r, n.choose i ≤ 2 * n.choose r :=
    Nat.mul_le_mul_left 2 (sum_range_choose_lt_le_choose hr)
  have h2 : (n - 2 * r + 1) * n.choose r ≤ (n + 1) * n.choose r :=
    Nat.mul_le_mul_right _ (by omega)
  calc 2 * ∑ i ∈ Finset.range r, n.choose i + (n - 2 * r + 1) * n.choose r
      ≤ 2 * n.choose r + (n + 1) * n.choose r := Nat.add_le_add h1 h2
    _ = (n + 3) * n.choose r := by ring

/-- For `t ≤ n / 3`,
`(layerDim n (n / 3 - t) : ℝ) ≤ (n + 3 : ℝ) * (2 : ℝ) ^ (-(t : ℝ)) * (n.choose (n / 3) : ℝ)`. -/
theorem layerDim_third_sub_le {n t : ℕ} (ht : t ≤ n / 3) :
    (layerDim n (n / 3 - t) : ℝ) ≤
      (n + 3 : ℝ) * (2 : ℝ) ^ (-(t : ℝ)) * (n.choose (n / 3) : ℝ) := by
  have hdim : (layerDim n (n / 3 - t) : ℝ) ≤ (n + 3 : ℝ) * (n.choose (n / 3 - t) : ℝ) := by
    exact_mod_cast layerDim_le_of_le_third (Nat.sub_le (n / 3) t)
  have hpow : (2 : ℝ) ^ t * (n.choose (n / 3 - t) : ℝ) ≤ (n.choose (n / 3) : ℝ) := by
    exact_mod_cast choose_sub_le_choose_div_two_pow ht
  have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hchoose : (n.choose (n / 3 - t) : ℝ) ≤
      (2 : ℝ) ^ (-(t : ℝ)) * (n.choose (n / 3) : ℝ) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_eq_div]
    exact (le_div_iff₀' hpos).mpr hpow
  calc (layerDim n (n / 3 - t) : ℝ)
      ≤ (n + 3 : ℝ) * (n.choose (n / 3 - t) : ℝ) := hdim
    _ ≤ (n + 3 : ℝ) * ((2 : ℝ) ^ (-(t : ℝ)) * (n.choose (n / 3) : ℝ)) := by gcongr
    _ = (n + 3 : ℝ) * (2 : ℝ) ^ (-(t : ℝ)) * (n.choose (n / 3) : ℝ) := by ring

/-- Whenever `5 * (j + 1) ≤ 2 * n + 2`, `3 * n.choose j ≤ 2 * n.choose (j + 1)`. -/
theorem three_mul_choose_le_two_mul_choose_succ {n j : ℕ} (hj : 5 * (j + 1) ≤ 2 * n + 2) :
    3 * n.choose j ≤ 2 * n.choose (j + 1) := by
  have hnj_pos : 0 < n - j := by omega
  have hid := Nat.choose_succ_right_eq n j
  have hmul : (n - j) * (3 * n.choose j) ≤ (n - j) * (2 * n.choose (j + 1)) := by
    calc (n - j) * (3 * n.choose j)
        = 3 * (n.choose j * (n - j)) := by ring
      _ = 3 * (n.choose (j + 1) * (j + 1)) := by rw [hid]
      _ = (3 * (j + 1)) * n.choose (j + 1) := by ring
      _ ≤ (2 * (n - j)) * n.choose (j + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (n - j) * (2 * n.choose (j + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hnj_pos

/-- Whenever `5 * r ≤ 2 * n`, `monomialCount n r ≤ 3 * n.choose r`. -/
theorem monomialCount_le_three_mul_choose {n r : ℕ} (hr : 5 * r ≤ 2 * n) :
    monomialCount n r ≤ 3 * n.choose r := by
  rw [monomialCount_def]
  induction r with
  | zero => simp
  | succ j ih =>
    have hj' : 5 * j ≤ 2 * n := by omega
    have hstep : 3 * n.choose j ≤ 2 * n.choose (j + 1) :=
      three_mul_choose_le_two_mul_choose_succ (by omega)
    rw [Finset.sum_range_succ]
    have hih := ih hj'
    omega

/-- For any `k : ℕ`, `n.choose (n / 3 + k) ≤ 2 ^ k * n.choose (n / 3)`. -/
theorem choose_add_le_two_pow_mul_choose (n k : ℕ) :
    n.choose (n / 3 + k) ≤ 2 ^ k * n.choose (n / 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j := n / 3 + k
    have hid := Nat.choose_succ_right_eq n j
    have hmul : (j + 1) * n.choose (j + 1) ≤ (j + 1) * (2 * n.choose j) := by
      calc (j + 1) * n.choose (j + 1)
          = n.choose (j + 1) * (j + 1) := by ring
        _ = n.choose j * (n - j) := hid
        _ ≤ n.choose j * (2 * (j + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = (j + 1) * (2 * n.choose j) := by ring
    have hstep : n.choose (j + 1) ≤ 2 * n.choose j :=
      Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
    calc n.choose (n / 3 + (k + 1))
        = n.choose (j + 1) := rfl
      _ ≤ 2 * n.choose j := hstep
      _ ≤ 2 * (2 ^ k * n.choose (n / 3)) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * n.choose (n / 3) := by ring

/-- Whenever `5 * (n - 2 * (n / 3 - t)) ≤ 2 * n`,
`(monomialCount n (n - 2 * (n / 3 - t)) : ℝ) ≤ 12 * (4 : ℝ) ^ t * (n.choose (n / 3) : ℝ)`. -/
theorem monomialCount_third_add_le {n t : ℕ} (ht : 5 * (n - 2 * (n / 3 - t)) ≤ 2 * n) :
    (monomialCount n (n - 2 * (n / 3 - t)) : ℝ) ≤
      12 * (4 : ℝ) ^ t * (n.choose (n / 3) : ℝ) := by
  let r := n - 2 * (n / 3 - t)
  have h1 : monomialCount n r ≤ 3 * n.choose r := monomialCount_le_three_mul_choose ht
  have hk_ex : ∃ k ≤ 2 + 2 * t, r = n / 3 + k := by
    by_cases htn : t ≤ n / 3
    · refine ⟨n % 3 + 2 * t, ?_, ?_⟩ <;> omega
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨0, by omega, by simp [r]⟩
  rcases hk_ex with ⟨k, hk_le, hr_eq⟩
  have h2 : n.choose r ≤ 2 ^ k * n.choose (n / 3) := by
    rw [hr_eq]
    exact choose_add_le_two_pow_mul_choose n k
  have hpow : 2 ^ k ≤ 4 * 4 ^ t := by
    calc 2 ^ k ≤ 2 ^ (2 + 2 * t) := Nat.pow_le_pow_right (by decide) hk_le
      _ = 4 * 4 ^ t := by rw [pow_add, pow_mul]; norm_num
  have hnat : monomialCount n r ≤ 12 * 4 ^ t * n.choose (n / 3) := by
    calc monomialCount n r ≤ 3 * n.choose r := h1
      _ ≤ 3 * (2 ^ k * n.choose (n / 3)) := Nat.mul_le_mul_left 3 h2
      _ ≤ 3 * ((4 * 4 ^ t) * n.choose (n / 3)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hpow)
      _ = 12 * 4 ^ t * n.choose (n / 3) := by ring
  exact_mod_cast hnat

/-! ### 2. Optimal Shift `t = ⌊(1/3) log_2 n⌋` and `O(n^(2/3) * C(n, n/3))` Bound -/

/-- Optimal layer shift `t(n) = ⌊(1 / 3) log_2 n⌋ = Nat.log 2 n / 3`. -/
def optShift (n : ℕ) : ℕ :=
  Nat.log 2 n / 3

/-- Definitional formula for `optShift`. -/
theorem optShift_def (n : ℕ) : optShift n = Nat.log 2 n / 3 := by rfl

/-- For `1 ≤ n`, `optShift n = Nat.floor ((1 / 3 : ℝ) * Real.logb 2 (n : ℝ))`. -/
theorem optShift_eq_floor_logb {n : ℕ} (hn : 1 ≤ n) :
    optShift n = Nat.floor ((1 / 3 : ℝ) * Real.logb 2 (n : ℝ)) := by
  rw [optShift_def]
  let k := Nat.log 2 n
  let t := k / 3
  have hn0 : n ≠ 0 := by omega
  have hlo : (2 : ℝ) ^ (3 * (t : ℝ)) ≤ (n : ℝ) := by
    have hnat : 2 ^ (3 * t) ≤ n :=
      (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le k 3)).trans (Nat.pow_log_le_self 2 hn0)
    have hcast : (2 : ℝ) ^ (3 * t) ≤ (n : ℝ) := by exact_mod_cast hnat
    simpa [← Real.rpow_natCast] using hcast
  have hhi : (n : ℝ) < (2 : ℝ) ^ (3 * ((t : ℝ) + 1)) := by
    have hnat : n < 2 ^ (3 * (t + 1)) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hcast : (n : ℝ) < (2 : ℝ) ^ (3 * (t + 1)) := by exact_mod_cast hnat
    simpa [← Real.rpow_natCast] using hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hlog_lo : 3 * (t : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    (Real.le_logb_iff_rpow_le h2_gt hn_pos).mpr hlo
  have hlog_hi : Real.logb 2 (n : ℝ) < 3 * ((t : ℝ) + 1) :=
    (Real.logb_lt_iff_lt_rpow h2_gt hn_pos).mpr hhi
  symm
  rw [Nat.floor_eq_iff (by
    have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith)]
  exact ⟨by linarith, by linarith⟩

/-- For every `n : ℕ`, `optShift n ≤ n / 3`. -/
theorem optShift_le_third (n : ℕ) : optShift n ≤ n / 3 := by
  rw [optShift_def]
  have hlog : Nat.log 2 n ≤ n := by
    cases n with
    | zero => simp
    | succ m =>
      have hpow : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt : Nat.log 2 (m + 1) < 2 ^ Nat.log 2 (m + 1) :=
        Nat.lt_pow_self (by decide : 1 < 2)
      omega
  exact Nat.div_le_div_right hlog

private lemma thirty_mul_succ_le_pow_three_mul {t : ℕ} (ht : 3 ≤ t) :
    30 * (t + 1) ≤ 2 ^ (3 * t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht3 : t < 3
    · have : t = 2 := by omega
      subst this
      norm_num
    · have hih := ih (by omega)
      have hpow_ge : 30 ≤ 2 ^ (3 * t) := by omega
      calc 30 * (t + 1 + 1)
          = 30 * (t + 1) + 30 := by ring
        _ ≤ 2 ^ (3 * t) + 2 ^ (3 * t) := Nat.add_le_add hih hpow_ge
        _ ≤ 8 * 2 ^ (3 * t) := by omega
        _ = 2 ^ (3 * (t + 1)) := by rw [Nat.mul_add, pow_add]; ring

/-- For `n ≥ 90`, `rA = n - 2 * (n / 3 - optShift n)` satisfies `5 * rA ≤ 2 * n`. -/
theorem five_mul_rA_le_two_mul {n : ℕ} (hn : 90 ≤ n) :
    5 * (n - 2 * (n / 3 - optShift n)) ≤ 2 * n := by
  have h30 : 30 * (optShift n + 1) ≤ n := by
    by_cases h512 : 512 ≤ n
    · have h9 : 9 ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by norm_num; omega)
      have ht3 : 3 ≤ optShift n := by
        rw [optShift_def]
        omega
      have hstep1 : 30 * (optShift n + 1) ≤ 2 ^ (3 * optShift n) :=
        thirty_mul_succ_le_pow_three_mul ht3
      have hstep2 : 2 ^ (3 * optShift n) ≤ 2 ^ Nat.log 2 n := by
        rw [optShift_def]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (Nat.log 2 n) 3)
      exact hstep1.trans (hstep2.trans (Nat.pow_log_le_self 2 (by omega)))
    · have hlt9 : Nat.log 2 n < 9 :=
        (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by norm_num; omega)
      have ht2 : optShift n ≤ 2 := by
        rw [optShift_def]
        omega
      omega
  have ht_le : optShift n ≤ n / 3 := optShift_le_third n
  omega

private lemma rpow_three_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

/-- For `1 ≤ n`, `(2 : ℝ) ^ optShift n ≤ n ^ (1 / 3)` and `n ^ (1 / 3) ≤ 2 * 2 ^ optShift n`. -/
theorem two_pow_optShift_bounds {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ optShift n ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (2 : ℝ) ^ optShift n := by
  have hn0 : n ≠ 0 := by omega
  have hlo : ((2 : ℝ) ^ optShift n) ^ 3 ≤ (n : ℝ) := by
    have hnat : (2 ^ optShift n) ^ 3 ≤ n := by
      rw [← pow_mul, mul_comm, optShift_def]
      exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (Nat.log 2 n) 3)).trans
        (Nat.pow_log_le_self 2 hn0)
    exact_mod_cast hnat
  have hhi : (n : ℝ) ≤ (2 * (2 : ℝ) ^ optShift n) ^ 3 := by
    have hnat : n ≤ (2 * 2 ^ optShift n) ^ 3 := by
      have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have h2 : Nat.log 2 n + 1 ≤ 3 * (optShift n + 1) := by
        rw [optShift_def]
        omega
      calc n ≤ 2 ^ (Nat.log 2 n + 1) := Nat.le_of_lt h1
        _ ≤ 2 ^ (3 * (optShift n + 1)) := Nat.pow_le_pow_right (by decide) h2
        _ = (2 * 2 ^ optShift n) ^ 3 := by
            rw [mul_comm 3, pow_mul, pow_succ]
            ring
    exact_mod_cast hnat
  constructor
  · calc (2 : ℝ) ^ optShift n
        = (((2 : ℝ) ^ optShift n) ^ 3) ^ (1 / 3 : ℝ) :=
          (rpow_three_one_third (by positivity)).symm
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hlo (by norm_num)
  · calc (n : ℝ) ^ (1 / 3 : ℝ)
        ≤ ((2 * (2 : ℝ) ^ optShift n) ^ 3) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hhi (by norm_num)
      _ = 2 * (2 : ℝ) ^ optShift n := rpow_three_one_third (by positivity)

/-- Explicit optimized bound for `n ≥ 512`. -/
theorem card_le_explicit_optimized {n : ℕ} (hn : 512 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.IsThreeSunflowerFree) :
    (ℱ.card : ℝ) ≤
      (12 * (4 : ℝ) ^ optShift n +
        2 * (n + 3 : ℝ) * (2 : ℝ) ^ (-(optShift n : ℝ))) * (n.choose (n / 3) : ℝ) := by
  let t := optShift n
  let rB := n / 3 - t
  let rA := n - 2 * rB
  have hrB : 2 * rB ≤ n := by omega
  have hsum : n ≤ rA + rB + rB := by omega
  have hparam : ℱ.card ≤ monomialCount n rA + layerDim n rB + layerDim n rB :=
    thm_parameterized hℱ hrB hrB hsum
  have hparamR : (ℱ.card : ℝ) ≤ (monomialCount n rA : ℝ) + 2 * (layerDim n rB : ℝ) := by
    have hnat : ℱ.card ≤ monomialCount n rA + 2 * layerDim n rB := by omega
    exact_mod_cast hnat
  have hA : (monomialCount n rA : ℝ) ≤ 12 * (4 : ℝ) ^ t * (n.choose (n / 3) : ℝ) :=
    monomialCount_third_add_le (five_mul_rA_le_two_mul (by omega))
  have hB : (layerDim n rB : ℝ) ≤
      (n + 3 : ℝ) * (2 : ℝ) ^ (-(t : ℝ)) * (n.choose (n / 3) : ℝ) :=
    layerDim_third_sub_le (optShift_le_third n)
  calc (ℱ.card : ℝ)
      ≤ (monomialCount n rA : ℝ) + 2 * (layerDim n rB : ℝ) := hparamR
    _ ≤ 12 * (4 : ℝ) ^ t * (n.choose (n / 3) : ℝ) +
          2 * ((n + 3 : ℝ) * (2 : ℝ) ^ (-(t : ℝ)) * (n.choose (n / 3) : ℝ)) := by gcongr
    _ = (12 * (4 : ℝ) ^ optShift n +
          2 * (n + 3 : ℝ) * (2 : ℝ) ^ (-(optShift n : ℝ))) * (n.choose (n / 3) : ℝ) := by ring

/-- Optimized bound in terms of `n ^ (2 / 3) * n.choose (n / 3)` for sufficiently large `n`. -/
theorem main_bound_choose_rpow :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℱ : Finset (Finset (Fin n)),
      ℱ.IsThreeSunflowerFree →
        (ℱ.card : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) * (n.choose (n / 3) : ℝ) := by
  refine ⟨20, by positivity, 512, fun n hn ℱ hℱ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨h2_le, hle_2⟩ := two_pow_optShift_bounds (by omega : 1 ≤ n)
  have h4_le : (4 : ℝ) ^ optShift n ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc (4 : ℝ) ^ optShift n
        = ((2 : ℝ) ^ optShift n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
      _ = (n : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
          norm_num
  have hneg2_le : (2 : ℝ) ^ (-(optShift n : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_neg hn_pos.le]
    have hinv : ((2 : ℝ) ^ optShift n)⁻¹ ≤ (((n : ℝ) ^ (1 / 3 : ℝ)) / 2)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      linarith
    calc ((2 : ℝ) ^ optShift n)⁻¹
        ≤ (((n : ℝ) ^ (1 / 3 : ℝ)) / 2)⁻¹ := hinv
      _ = 2 * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by ring
  have hn3_le : (n + 3 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hmul_rpow : (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num
  have hcoeff :
      12 * (4 : ℝ) ^ optShift n + 2 * (n + 3 : ℝ) * (2 : ℝ) ^ (-(optShift n : ℝ)) ≤
        20 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc 12 * (4 : ℝ) ^ optShift n + 2 * (n + 3 : ℝ) * (2 : ℝ) ^ (-(optShift n : ℝ))
        ≤ 12 * (n : ℝ) ^ (2 / 3 : ℝ) +
            2 * (2 * (n : ℝ)) * (2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by gcongr
      _ = 12 * (n : ℝ) ^ (2 / 3 : ℝ) + 8 * ((n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
      _ = 20 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [hmul_rpow]; ring
  calc (ℱ.card : ℝ)
      ≤ (12 * (4 : ℝ) ^ optShift n +
          2 * (n + 3 : ℝ) * (2 : ℝ) ^ (-(optShift n : ℝ))) * (n.choose (n / 3) : ℝ) :=
        card_le_explicit_optimized hn hℱ
    _ ≤ (20 * (n : ℝ) ^ (2 / 3 : ℝ)) * (n.choose (n / 3) : ℝ) := by gcongr
    _ = 20 * (n : ℝ) ^ (2 / 3 : ℝ) * (n.choose (n / 3) : ℝ) := by ring

/-! ### 3. Main Theorem -/

/-- **Main Theorem**: there exist `C > 0` and `N₀ : ℕ` such that every
`3`-sunflower-free family `ℱ` on `Fin n` with `n ≥ N₀` satisfies
`(ℱ.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n`. -/
theorem main_theorem :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℱ : Finset (Finset (Fin n)),
      ℱ.IsThreeSunflowerFree →
        (ℱ.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
  obtain ⟨C₁, hC₁, N₁, hbound⟩ := main_bound_choose_rpow
  let Cup : ℝ := Real.exp 1 / (2 * Real.pi) * Real.sqrt (15 / 2)
  refine ⟨C₁ * Cup, by positivity, max N₁ 3, fun n hn ℱ hℱ ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right N₁ 3) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 := hbound n (le_trans (le_max_left N₁ 3) hn) ℱ hℱ
  have h2 := choose_third_le_rpow_stirling hn3
  have hrpow_id : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  calc (ℱ.card : ℝ)
      ≤ C₁ * (n : ℝ) ^ (2 / 3 : ℝ) * (n.choose (n / 3) : ℝ) := h1
    _ ≤ C₁ * (n : ℝ) ^ (2 / 3 : ℝ) *
          (Cup * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n) := by gcongr
    _ = (C₁ * Cup) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by ring
    _ = C₁ * Cup * (n : ℝ) ^ (1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by rw [hrpow_id]

/-- Uniform extension of `main_theorem` to all `n ≥ 1`. -/
theorem main_theorem_all_pos :
    ∃ C > 0, ∀ n ≥ 1, ∀ ℱ : Finset (Finset (Fin n)),
      ℱ.IsThreeSunflowerFree →
        (ℱ.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
  obtain ⟨C₁, hC₁, N₀, hbound⟩ := main_theorem
  refine ⟨max C₁ ((2 : ℝ) ^ N₀), by positivity, fun n hn ℱ hℱ ↦ ?_⟩
  by_cases hnN : N₀ ≤ n
  · have h := hbound n hnN ℱ hℱ
    exact h.trans (by gcongr; exact le_max_left _ _)
  · have hn_lt : n < N₀ := Nat.lt_of_not_le hnN
    have hcard : ℱ.card ≤ 2 ^ n := by
      calc ℱ.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ ℱ
        _ = 2 ^ n := by simp [Fintype.card_fin]
    have hcardR : (ℱ.card : ℝ) ≤ (2 : ℝ) ^ N₀ := by
      have h2n : 2 ^ n ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by decide) hn_lt.le
      exact_mod_cast hcard.trans h2n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hbase : (1 : ℝ) ≤ 3 / (2 : ℝ) ^ (2 / 3 : ℝ) := by
      have h23 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 := by
        calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
          _ ≤ 3 := by norm_num
      exact (one_le_div (by positivity)).mpr h23
    have hpow1 : (1 : ℝ) ≤ (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := one_le_pow₀ hbase
    calc (ℱ.card : ℝ)
        ≤ (2 : ℝ) ^ N₀ := hcardR
      _ = (2 : ℝ) ^ N₀ * 1 * 1 := by ring
      _ ≤ max C₁ ((2 : ℝ) ^ N₀) * (n : ℝ) ^ (1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
          gcongr
          exact le_max_right _ _

/-- Uniform `BigO` statement of `\label{MainTheorem}`: for any sequence of `3`-sunflower-free
families `ℱ n ⊆ 2^[n]`, `(ℱ n).card =O[atTop] fun n ↦ n ^ (1 / 6) * (3 / 2 ^ (2 / 3)) ^ n`. -/
theorem main_theorem_uniform_isBigO (ℱ : ∀ n : ℕ, Finset (Finset (Fin n)))
    (hℱ : ∀ n : ℕ, (ℱ n).IsThreeSunflowerFree) :
    (fun n : ℕ ↦ ((ℱ n).card : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 : ℝ) * (3 / (2 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
  obtain ⟨C, _, hbound⟩ := main_theorem_all_pos
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact hbound n hn (ℱ n) (hℱ n)

end

end Papers.arxiv_2606_30593
