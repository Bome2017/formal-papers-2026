module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "A Rigorous Proof of a Ramanujan
   Machine Identity for $-π/4$ via Exact Recurrence Solving", arXiv:2601.08461 (v2),
   https://arxiv.org/abs/2601.08461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08461.Defs
import PaperLib.Data.Nat.DoubleFactorial
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-Fraction Reduction and Abel Summation for the Telescoping Limit

This module formalizes the first half of Step 3 of the proof of Theorem 4.1 in Chao Wang,
*A Rigorous Proof of a Ramanujan Machine Identity for $-\pi/4$ via Exact Recurrence Solving*
(`arXiv:2601.08461v2`, `amsart_minus_pi4.tex`, lines 274–303),
under standard Lean axioms:

1. **Partial-fraction reduction**: decomposing $1 / (s_{n-1} s_n)$ for $s_k = k^2 + k - 1$ to
   express `telescopingTerm n` in terms of `abelWeight n`.
2. **Abel summation & Euler Beta series**: summation by parts reduces
   $\sum_{n=1}^{\infty} D_n$ to $-\frac{1}{2} - \frac{1}{2} \mathcal{I}$, where
   $\mathcal{I} = \sum_{m=0}^{\infty} \frac{2^m B(m+1, m+1)}{(m+1)(m+2)}$, and establishes
   summability of `eulerBetaTerm`.
-/

public section

namespace Papers.arxiv_2601_08461

noncomputable section

open scoped Nat

private theorem oddDoubleFactorialZ_ne_zero (k : ℤ) : oddDoubleFactorialZ k ≠ 0 := by
  rw [oddDoubleFactorialZ_def]
  split_ifs
  · exact neg_ne_zero.mpr one_ne_zero
  · exact Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero k)

private theorem oddDoubleFactorialZ_two_mul_sub_one (m : ℕ) :
    oddDoubleFactorialZ (2 * (m : ℤ) - 1) = ((2 * m - 1)‼ : ℝ) := by
  rw [oddDoubleFactorialZ_of_neg_one_le (by omega), Nat.intDoubleFactorial_two_mul_sub_one m]

private theorem factorial_le_doubleFactorial_two_mul_sub_one (m : ℕ) :
    m ! ≤ (2 * m - 1)‼ := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.doubleFactorial_two_mul_succ_sub_one,
      Nat.doubleFactorial_add_one (2 * m)]
    exact Nat.mul_le_mul (by omega) ih

private theorem four_pow_mul_factorial_sq_le (m : ℕ) :
    4 ^ m * (m !) ^ 2 ≤ (2 * m + 1)! := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 4 * (m + 1) ^ 2 ≤ (2 * m + 3) * (2 * m + 2) := by nlinarith
    calc
      4 ^ (m + 1) * ((m + 1)!) ^ 2
        = 4 * (m + 1) ^ 2 * (4 ^ m * (m !) ^ 2) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ (2 * m + 3) * (2 * m + 2) * (2 * m + 1)! :=
          Nat.mul_le_mul hstep ih
      _ = (2 * (m + 1) + 1)! := by
          rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
            Nat.factorial_succ (2 * m + 2),
            show 2 * m + 2 = (2 * m + 1) + 1 by omega,
            Nat.factorial_succ (2 * m + 1)]
          ring

private theorem shiftedQuadSeq_ge_one {k : ℕ} (hk : 1 ≤ k) : 1 ≤ shiftedQuadSeq k := by
  rw [shiftedQuadSeq_def]
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-! ### 1. Partial-fraction reduction -/

/-- The quadratic factor $s_k = k^2 + k - 1$ is nonzero for every $k \in \mathbb{N}$. -/
theorem shiftedQuadSeq_ne_zero (k : ℕ) : shiftedQuadSeq k ≠ 0 := by
  rcases k with _ | k
  · rw [shiftedQuadSeq_zero]
    norm_num
  · exact (lt_of_lt_of_le zero_lt_one (shiftedQuadSeq_ge_one (Nat.succ_pos k))).ne'

/-- Difference between consecutive terms of `shiftedQuadSeq`: $s_n - s_{n-1} = 2n$ for $n \ge 1$.
-/
theorem shiftedQuadSeq_sub {n : ℕ} (hn : 1 ≤ n) :
    shiftedQuadSeq n - shiftedQuadSeq (n - 1) = 2 * (n : ℝ) := by
  rw [shiftedQuadSeq_def, shiftedQuadSeq_def, Nat.cast_pred hn]
  ring

/-- Partial-fraction identity $\frac{1}{s_{n-1} s_n} = \frac{1}{2n}(\frac{1}{s_{n-1}} -
\frac{1}{s_n})$ for $n \ge 1$. -/
theorem shiftedQuadSeq_partial_fraction {n : ℕ} (hn : 1 ≤ n) :
    1 / (shiftedQuadSeq (n - 1) * shiftedQuadSeq n) =
      (1 / (2 * (n : ℝ))) * (1 / shiftedQuadSeq (n - 1) - 1 / shiftedQuadSeq n) := by
  have hs1 : shiftedQuadSeq (n - 1) ≠ 0 := shiftedQuadSeq_ne_zero (n - 1)
  have hs2 : shiftedQuadSeq n ≠ 0 := shiftedQuadSeq_ne_zero n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub := shiftedQuadSeq_sub hn
  field_simp
  linarith

/-- Expressing `telescopingTerm n` as `abelWeight n * (1 / s_{n-1} - 1 / s_n)` for $n \ge 1$. -/
theorem telescopingTerm_eq_abelWeight_mul {n : ℕ} (hn : 1 ≤ n) :
    telescopingTerm n = abelWeight n * (1 / shiftedQuadSeq (n - 1) - 1 / shiftedQuadSeq n) := by
  rw [telescopingTerm_of_one_le hn, abelWeight_of_one_le hn]
  have hs1 : (n : ℝ) ^ 2 - (n : ℝ) - 1 = shiftedQuadSeq (n - 1) := by
    rw [shiftedQuadSeq_def, Nat.cast_pred hn]
    ring
  have hs2 : (n : ℝ) ^ 2 + (n : ℝ) - 1 = shiftedQuadSeq n := by
    rw [shiftedQuadSeq_def]
  rw [hs2, hs1]
  have hpf := shiftedQuadSeq_partial_fraction hn
  calc
    ((n - 1).factorial : ℝ) /
        (oddDoubleFactorialZ (2 * (n : ℤ) - 3) * shiftedQuadSeq n * shiftedQuadSeq (n - 1))
      = ((n - 1).factorial : ℝ) / oddDoubleFactorialZ (2 * (n : ℤ) - 3) *
          (1 / (shiftedQuadSeq (n - 1) * shiftedQuadSeq n)) := by
        ring
    _ = ((n - 1).factorial : ℝ) / oddDoubleFactorialZ (2 * (n : ℤ) - 3) *
          ((1 / (2 * (n : ℝ))) * (1 / shiftedQuadSeq (n - 1) - 1 / shiftedQuadSeq n)) := by
        rw [hpf]
    _ = ((n - 1).factorial : ℝ) / (2 * (n : ℝ) * oddDoubleFactorialZ (2 * (n : ℤ) - 3)) *
          (1 / shiftedQuadSeq (n - 1) - 1 / shiftedQuadSeq n) := by
        ring

/-! ### 2. Abel summation & Euler Beta series -/

/-- Finite summation-by-parts identity for `telescopingTerm` on `1..N`. -/
theorem abelWeight_sum_by_parts {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, telescopingTerm n =
      abelWeight 1 / shiftedQuadSeq 0 +
        (∑ n ∈ Finset.Ico 1 N, (abelWeight (n + 1) - abelWeight n) / shiftedQuadSeq n) -
        abelWeight N / shiftedQuadSeq N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self,
      Finset.sum_empty, add_zero]
    rw [telescopingTerm_eq_abelWeight_mul (le_refl 1), Nat.sub_self]
    ring
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not_Icc : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hk_not_Ico : k ∉ Finset.Ico 1 k := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_insert hk_not_Icc, ih, hIco, Finset.sum_insert hk_not_Ico,
      telescopingTerm_eq_abelWeight_mul (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]
    ring

/-- Boundary decay $\lim_{N \to \infty} u_N / s_N = 0$. -/
theorem tendsto_abelWeight_div_shiftedQuadSeq :
    Filter.Tendsto (fun n : ℕ ↦ abelWeight n / shiftedQuadSeq n) Filter.atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      abelWeight n / shiftedQuadSeq n ∈ Set.Icc 0 (1 / (2 * (n : ℝ))) := by
    intro n hn
    rw [abelWeight_of_one_le hn]
    have h2 : 2 * (n : ℤ) - 3 = 2 * ((n - 1 : ℕ) : ℤ) - 1 := by omega
    rw [h2, oddDoubleFactorialZ_two_mul_sub_one (n - 1)]
    have hfac : ((n - 1).factorial : ℝ) ≤ ((2 * (n - 1) - 1)‼ : ℝ) := by
      exact_mod_cast factorial_le_doubleFactorial_two_mul_sub_one (n - 1)
    have hodd_pos : (0 : ℝ) < ((2 * (n - 1) - 1)‼ : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_pos (2 * (n - 1) - 1)
    have hs_ge : 1 ≤ shiftedQuadSeq n := shiftedQuadSeq_ge_one hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hu_nonneg :
        0 ≤ ((n - 1).factorial : ℝ) / (2 * (n : ℝ) * ((2 * (n - 1) - 1)‼ : ℝ)) := by
      positivity
    have hu_le :
        ((n - 1).factorial : ℝ) / (2 * (n : ℝ) * ((2 * (n - 1) - 1)‼ : ℝ)) ≤
          1 / (2 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    constructor
    · exact div_nonneg hu_nonneg (by linarith)
    · calc
        ((n - 1).factorial : ℝ) / (2 * (n : ℝ) * ((2 * (n - 1) - 1)‼ : ℝ)) / shiftedQuadSeq n
          ≤ ((n - 1).factorial : ℝ) / (2 * (n : ℝ) * ((2 * (n - 1) - 1)‼ : ℝ)) / 1 := by
            exact div_le_div_of_nonneg_left hu_nonneg zero_lt_one hs_ge
        _ ≤ 1 / (2 * (n : ℝ)) := by simpa only [div_one] using hu_le
  have h0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  have htop : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 htop ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hbound n hn).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hbound n hn).2

/-- Initial boundary term $u_1 / s_0 = -1 / 2$. -/
theorem abelWeight_one_div_shiftedQuadSeq_zero :
    abelWeight 1 / shiftedQuadSeq 0 = -(1 / 2 : ℝ) := by
  rw [abelWeight_one, shiftedQuadSeq_zero]
  norm_num

/-- Central binomial identity $(n - 1)! / (2n - 3)!! = 2^{n-1} / \binom{2n-2}{n-1}$ for $n \ge 1$.
-/
theorem factorial_div_oddDoubleFactorialZ {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1).factorial : ℝ) / oddDoubleFactorialZ (2 * (n : ℤ) - 3) =
      (2 : ℝ) ^ (n - 1) / ((Nat.choose (2 * n - 2) (n - 1) : ℕ) : ℝ) := by
  set m := n - 1
  have hm_eq : 2 * n - 2 = 2 * m := by omega
  have hz_eq : 2 * (n : ℤ) - 3 = 2 * (m : ℤ) - 1 := by omega
  rw [hm_eq, hz_eq, oddDoubleFactorialZ_of_neg_one_le (by omega)]
  have hsplit : ((2 * m).factorial : ℝ) =
      (Int.doubleFactorial (2 * (m : ℤ) - 1) : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ) :=
    Nat.cast_factorial_two_mul_eq_intDoubleFactorial (R := ℝ) m
  have hchoose_nat : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rwa [show 2 * m - m = m by omega] at h
  have hchoose_real :
      ((Nat.choose (2 * m) m : ℕ) : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
        ((2 * m).factorial : ℝ) := by
    exact_mod_cast hchoose_nat
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hch_ne : ((Nat.choose (2 * m) m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hodd_ne : (Int.doubleFactorial (2 * (m : ℤ) - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
  rw [div_eq_div_iff hodd_ne hch_ne]
  apply mul_right_cancel₀ hfac_ne
  calc
    (m.factorial : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ) * (m.factorial : ℝ)
      = ((Nat.choose (2 * m) m : ℕ) : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) := by ring
    _ = ((2 * m).factorial : ℝ) := hchoose_real
    _ = (Int.doubleFactorial (2 * (m : ℤ) - 1) : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ) := hsplit
    _ = (2 : ℝ) ^ m * (Int.doubleFactorial (2 * (m : ℤ) - 1) : ℝ) * (m.factorial : ℝ) := by ring

/-- Algebraic simplification of consecutive Abel weights $u_{m+2} - u_{m+1}$. -/
theorem abelWeight_sub_succ (m : ℕ) :
    abelWeight (m + 2) - abelWeight (m + 1) =
      -(shiftedQuadSeq (m + 1) * (2 : ℝ) ^ m /
        (2 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * (m : ℝ) + 1) *
          ((Nat.choose (2 * m) m : ℕ) : ℝ))) := by
  rw [abelWeight_of_one_le (by omega : 1 ≤ m + 2),
    abelWeight_of_one_le (by omega : 1 ≤ m + 1)]
  have hrec :
      oddDoubleFactorialZ (2 * ((m + 2 : ℕ) : ℤ) - 3) =
        (2 * (m : ℝ) + 1) * oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3) := by
    have h1 : 2 * ((m + 1 : ℕ) : ℤ) - 3 = 2 * (m : ℤ) - 1 := by omega
    have h2 : 2 * ((m + 2 : ℕ) : ℤ) - 3 = (2 * (m : ℤ) - 1) + 2 := by omega
    rw [h1, h2, oddDoubleFactorialZ_of_neg_one_le (by omega),
      oddDoubleFactorialZ_of_neg_one_le (by omega),
      Int.cast_doubleFactorial_add_two (R := ℝ) (by omega)]
    push_cast
    ring
  have hratio :
      ((m.factorial : ℝ) / oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3)) =
        (2 : ℝ) ^ m / ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
    simpa only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.add_sub_assoc] using
      factorial_div_oddDoubleFactorialZ (n := m + 1) (by omega)
  have hs : shiftedQuadSeq (m + 1) = (m : ℝ) ^ 2 + 3 * (m : ℝ) + 1 := by
    rw [shiftedQuadSeq_def]
    push_cast
    ring
  have hfac : (((m + 2 - 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hfac1 : (((m + 1 - 1).factorial : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.add_sub_cancel]
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  have hm2_cast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; rfl
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hch : ((Nat.choose (2 * m) m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hodd : oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3) ≠ 0 :=
    oddDoubleFactorialZ_ne_zero _
  rw [hfac, hfac1, hrec]
  have hu2 :
      ((m : ℝ) + 1) * (m.factorial : ℝ) /
          (2 * ((m + 2 : ℕ) : ℝ) *
            ((2 * (m : ℝ) + 1) * oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3))) =
        ((m : ℝ) + 1) / (2 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 1)) *
          ((m.factorial : ℝ) / oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3)) := by
    rw [hm2_cast]
    field_simp
  have hu1 :
      (m.factorial : ℝ) /
          (2 * ((m + 1 : ℕ) : ℝ) * oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3)) =
        1 / (2 * ((m : ℝ) + 1)) *
          ((m.factorial : ℝ) / oddDoubleFactorialZ (2 * ((m + 1 : ℕ) : ℤ) - 3)) := by
    rw [hm1_cast]
    field_simp
  rw [hu2, hu1, hratio, hs]
  field_simp
  ring

/-- Closed form for the symmetric Beta integral at positive integers:
$\mathrm{Re}\, B(m + 1, m + 1) = (m!)^2 / (2m + 1)!$. -/
theorem betaIntegral_nat_succ_eq (m : ℕ) :
    (Complex.betaIntegral ((m : ℂ) + 1) ((m : ℂ) + 1)).re =
      (m.factorial : ℝ) ^ 2 / (((2 * m + 1).factorial : ℕ) : ℝ) := by
  have hm_re : (0 : ℝ) < ((m : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hm_re hm_re, Complex.Gamma_nat_eq_factorial m]
  have hsum : ((m : ℂ) + 1) + ((m : ℂ) + 1) = (((2 * m + 1 : ℕ) : ℂ) + 1) := by
    push_cast
    ring
  rw [hsum, Complex.Gamma_nat_eq_factorial (2 * m + 1)]
  have hcast :
      (m.factorial : ℂ) * (m.factorial : ℂ) / (((2 * m + 1).factorial : ℕ) : ℂ) =
        (((m.factorial : ℝ) ^ 2 / (((2 * m + 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]

/-- Identification of the Abel-summation summand $(u_{m+2} - u_{m+1}) / s_{m+1}$ with
$-\frac{1}{2} \cdot \mathrm{eulerBetaTerm}(m)$. -/
theorem abelWeight_diff_div_shiftedQuadSeq_eq_betaTerm (m : ℕ) :
    (abelWeight (m + 2) - abelWeight (m + 1)) / shiftedQuadSeq (m + 1) =
      -(1 / 2 : ℝ) * eulerBetaTerm m := by
  rw [abelWeight_sub_succ m, eulerBetaTerm_def m, betaIntegral_nat_succ_eq m]
  have hs : shiftedQuadSeq (m + 1) ≠ 0 := shiftedQuadSeq_ne_zero (m + 1)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hch : ((Nat.choose (2 * m) m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2m1_fac :
      (((2 * m + 1).factorial : ℕ) : ℝ) =
        (2 * (m : ℝ) + 1) * ((Nat.choose (2 * m) m : ℕ) : ℝ) * (m.factorial : ℝ) ^ 2 := by
    have hnat : (2 * m + 1).factorial = (2 * m + 1) * Nat.choose (2 * m) m * m.factorial ^ 2 := by
      have hch_nat := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      rw [show 2 * m - m = m by omega] at hch_nat
      rw [Nat.factorial_succ, ← hch_nat]
      ring
    exact_mod_cast hnat
  rw [h2m1_fac]
  field_simp

/-- Summability of `eulerBetaTerm`. -/
theorem summable_eulerBetaTerm : Summable eulerBetaTerm := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hgeom
  · rw [eulerBetaTerm_def, betaIntegral_nat_succ_eq]
    positivity
  · rw [eulerBetaTerm_def, betaIntegral_nat_succ_eq]
    have h4 : (4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 ≤ (((2 * m + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast four_pow_mul_factorial_sq_le m
    have hpow : (2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 / (((2 * m + 1).factorial : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) ^ m := by
      rw [div_le_iff₀ (by positivity)]
      calc
        (2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2
          = (1 / 2 : ℝ) ^ m * ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (1 / 2 : ℝ) ^ m * (((2 * m + 1).factorial : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have hden : (1 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    calc
      (2 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2 / (((2 * m + 1).factorial : ℕ) : ℝ)) /
          (((m : ℝ) + 1) * ((m : ℝ) + 2))
        = ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 / (((2 * m + 1).factorial : ℕ) : ℝ)) /
            (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by ring
      _ ≤ ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 / (((2 * m + 1).factorial : ℕ) : ℝ)) / 1 := by
          exact div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ ≤ (1 / 2 : ℝ) ^ m := by simpa only [div_one] using hpow

/-- Convergence of the partial sums $\sum_{n=1}^{N} D_n$ to
$-\frac{1}{2} - \frac{1}{2} \mathcal{I}$. -/
theorem tendsto_sum_telescopingTerm_eq_abel_beta :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, telescopingTerm n) Filter.atTop
      (nhds (-(1 / 2 : ℝ) - (1 / 2 : ℝ) * eulerBetaSeries)) := by
  have hsum_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range k, eulerBetaTerm m) Filter.atTop
        (nhds eulerBetaSeries) := by
    rw [eulerBetaSeries_def]
    exact summable_eulerBetaTerm.hasSum.tendsto_sum_nat
  have hsub1 : Filter.Tendsto (fun N : ℕ ↦ N - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hmid :
      Filter.Tendsto
        (fun N : ℕ ↦ -(1 / 2 : ℝ) * ∑ m ∈ Finset.range (N - 1), eulerBetaTerm m)
        Filter.atTop (nhds (-(1 / 2 : ℝ) * eulerBetaSeries)) :=
    (hsum_tendsto.comp hsub1).const_mul (-(1 / 2 : ℝ))
  have hcomb :
      Filter.Tendsto
        (fun N : ℕ ↦
          -(1 / 2 : ℝ) +
            (-(1 / 2 : ℝ) * ∑ m ∈ Finset.range (N - 1), eulerBetaTerm m) -
            abelWeight N / shiftedQuadSeq N)
        Filter.atTop
        (nhds (-(1 / 2 : ℝ) + -(1 / 2 : ℝ) * eulerBetaSeries - 0)) :=
    (tendsto_const_nhds.add hmid).sub tendsto_abelWeight_div_shiftedQuadSeq
  have hlim : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) * eulerBetaSeries - 0 =
      -(1 / 2 : ℝ) - (1 / 2 : ℝ) * eulerBetaSeries := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [abelWeight_sum_by_parts hN, abelWeight_one_div_shiftedQuadSeq_zero,
    Finset.sum_Ico_eq_sum_range]
  have hsum_eq :
      (∑ m ∈ Finset.range (N - 1),
          (abelWeight (1 + m + 1) - abelWeight (1 + m)) / shiftedQuadSeq (1 + m)) =
        -(1 / 2 : ℝ) * ∑ m ∈ Finset.range (N - 1), eulerBetaTerm m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show 1 + m = m + 1 by omega]
    exact abelWeight_diff_div_shiftedQuadSeq_eq_betaTerm m
  rw [hsum_eq]

/-- Value of the infinite telescoping series $\sum_{n=0}^{\infty} D_n =
-\frac{1}{2} - \frac{1}{2}\mathcal{I}$ given summability. -/
theorem tsum_telescopingTerm_eq_abel_beta (hs : Summable telescopingTerm) :
    ∑' n : ℕ, telescopingTerm n = -(1 / 2 : ℝ) - (1 / 2 : ℝ) * eulerBetaSeries := by
  have h1 :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), telescopingTerm n) Filter.atTop
        (nhds (∑' n : ℕ, telescopingTerm n)) :=
    hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), telescopingTerm n) Filter.atTop
        (nhds (-(1 / 2 : ℝ) - (1 / 2 : ℝ) * eulerBetaSeries)) := by
    refine tendsto_sum_telescopingTerm_eq_abel_beta.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    have hsplit : Finset.Icc 1 N = (Finset.range (N + 1)).erase 0 := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    rw [hsplit, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos N)),
      telescopingTerm_zero, sub_zero]
  exact tendsto_nhds_unique h1 h2

end

end Papers.arxiv_2601_08461
