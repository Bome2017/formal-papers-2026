module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.ShapeTransition

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Global Shape Monotonicity and Unimodality of the Record-Maximum Covariance

This module proves the global monotonicity and unimodality regimes of the record-maximum
covariance `C_q(n)` across all `n ≥ 1` in Majumdar, Sabhapandit, and Schehr
(`arXiv:2610.23217v1`), completing the shape-transition characterization from `ShapeTransition`
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.23217».covKernel`, `Papers.«arxiv-2610.23217».covKernelDiff`,
  `Papers.«arxiv-2610.23217».covKernelR`, `Papers.«arxiv-2610.23217».covKernelD`: pointwise
  series kernel and exact first- and second-difference algebraic factorizations.
- `Papers.«arxiv-2610.23217».covKernelDiff_eq_one_sub_mul`,
  `Papers.«arxiv-2610.23217».covKernelDiff_step_eq`,
  `Papers.«arxiv-2610.23217».covKernelDiff_succ_le`,
  `Papers.«arxiv-2610.23217».covKernelDiff_succ_lt`: pointwise identity
  `q Δ_n(q, g) - Δ_{n+1}(q, g) = (1 - g)^2 D_n(q, g)` and sign bounds for `0 ≤ q ≤ g ≤ 1`.
- `Papers.«arxiv-2610.23217».explicitRecordMaxCov_step_strict`: strict integrated inequality
  `C_q(n + 2) - C_q(n + 1) < q * (C_q(n + 1) - C_q(n))`.
- `Papers.«arxiv-2610.23217».explicitRecordMaxCov_strictAntiOn_of_lt_criticalDryProb`:
  for `0 < q < q_c`, `C_q(n)` is strictly decreasing on `{n | 1 ≤ n}`.
- `Papers.«arxiv-2610.23217».explicitRecordMaxCov_criticalDryProb_shape`:
  at `q = q_c`, `C_q(2) = C_q(1)` and `C_q(n)` is strictly decreasing on `{n | 2 ≤ n}`.
- `Papers.«arxiv-2610.23217».explicitRecordMaxCov_unimodal_of_gt_criticalDryProb`:
  for `q_c < q < 1`, there exists `n_star ≥ 2` such that `C_q(n)` strictly increases up to
  `n_star`, satisfies `C_q(n_star + 1) ≤ C_q(n_star)`, and strictly decreases for `n ≥ n_star + 1`.

## Source correspondence

- `Draft_prl_sub.tex`, Abstract, Introduction, Main Text, and Conclusion (`lines 61–62`,
  `118–121`, `180`, `231`, `\label{explicit_Cq}`, `\label{cond_qc}`).

-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_23217

/-! ### 1. Pointwise Kernel Identity and Inequality -/

/-- Pointwise series kernel `K_n(q, g) = ∑_{k=1}^n (q^k / k) (g^{n-k} - g^n)`. -/
def covKernel (q g : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ (n - k) - g ^ n)

/-- Definitional unfolding of `covKernel`. -/
theorem covKernel_def (q g : ℝ) (n : ℕ) :
    covKernel q g n =
      ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ (n - k) - g ^ n) := by
  rw [covKernel]

/-- At `n = 0`, `covKernel q g 0 = 0`. -/
@[simp]
theorem covKernel_zero (q g : ℝ) : covKernel q g 0 = 0 := by
  simp [covKernel]

/-- First forward difference `covKernel q g (n + 1) - covKernel q g n`. -/
def covKernelDiff (q g : ℝ) (n : ℕ) : ℝ :=
  covKernel q g (n + 1) - covKernel q g n

/-- Definitional unfolding of `covKernelDiff`. -/
theorem covKernelDiff_def (q g : ℝ) (n : ℕ) :
    covKernelDiff q g n = covKernel q g (n + 1) - covKernel q g n := by
  rw [covKernelDiff]

/-- Polynomial cofactor `R_n(q, g)` satisfying `covKernelDiff q g n = (1 - g) * R_n(q, g)`. -/
def covKernelR (q g : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ n - g ^ (n - k)) +
    (q ^ (n + 1) / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), g ^ j

/-- Definitional unfolding of `covKernelR`. -/
theorem covKernelR_def (q g : ℝ) (n : ℕ) :
    covKernelR q g n =
      ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ n - g ^ (n - k)) +
        (q ^ (n + 1) / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), g ^ j := by
  rw [covKernelR]

/-- Nonnegative cofactor `D_n(q, g)` satisfying
`q * covKernelDiff q g n - covKernelDiff q g (n + 1) = (1 - g)^2 * D_n(q, g)`. -/
def covKernelD (q g : ℝ) (n : ℕ) : ℝ :=
  g ^ n * (q ^ (n + 1) / (n + 1 : ℝ) + q ^ (n + 2) / (n + 2 : ℝ)) +
    (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
      ∑ j ∈ Finset.range n, (j + 1 : ℝ) * g ^ j +
    (g ^ n / (n + 1 : ℝ)) * ∑ k ∈ Finset.Icc 1 n, q ^ k +
    ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (k + 1) (n + 1),
      g ^ (n + k - m) * q ^ k * (g ^ (m - k) - q ^ (m - k)) / (((m - 1 : ℝ)) * (m : ℝ))

/-- Definitional unfolding of `covKernelD`. -/
theorem covKernelD_def (q g : ℝ) (n : ℕ) :
    covKernelD q g n =
      g ^ n * (q ^ (n + 1) / (n + 1 : ℝ) + q ^ (n + 2) / (n + 2 : ℝ)) +
        (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
          ∑ j ∈ Finset.range n, (j + 1 : ℝ) * g ^ j +
        (g ^ n / (n + 1 : ℝ)) * ∑ k ∈ Finset.Icc 1 n, q ^ k +
        ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (k + 1) (n + 1),
          g ^ (n + k - m) * q ^ k * (g ^ (m - k) - q ^ (m - k)) /
            (((m - 1 : ℝ)) * (m : ℝ)) := by
  rw [covKernelD]

private lemma one_sub_pow_eq_one_sub_mul_sum_range (g : ℝ) (m : ℕ) :
    1 - g ^ m = (1 - g) * ∑ j ∈ Finset.range m, g ^ j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
    ring

/-- Factorization `covKernelDiff q g n = (1 - g) * covKernelR q g n`. -/
theorem covKernelDiff_eq_one_sub_mul (q g : ℝ) (n : ℕ) :
    covKernelDiff q g n = (1 - g) * covKernelR q g n := by
  rw [covKernelDiff_def, covKernel_def, covKernel_def, covKernelR_def]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  simp only [Nat.sub_self, pow_zero]
  have h1 :
      (∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ (n + 1 - k) - g ^ (n + 1))) -
        ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ (n - k) - g ^ n) =
      (1 - g) * ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ n - g ^ (n - k)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ, pow_succ]
    ring
  rw [add_sub_right_comm, h1, one_sub_pow_eq_one_sub_mul_sum_range g (n + 1)]
  push_cast
  ring

private lemma sum_Icc_inv_mul_pred (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ m ∈ Finset.Icc (k + 1) (n + 1), (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) =
      1 / (k : ℝ) - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with hkeq | hlt
    · subst hkeq
      rw [Finset.Icc_self, Finset.sum_singleton]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [hn1, hn2]
      ring
    · have hkn' : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      rw [Finset.sum_Icc_succ_top (by omega : k + 1 ≤ n + 2), ih hkn']
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp [hk0, hn1, hn2]
      ring

private lemma swap_Icc_sum (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (k + 1) (n + 1), F k m =
      ∑ m ∈ Finset.Icc 2 (n + 1), ∑ k ∈ Finset.Icc 1 (m - 1), F k m := by
  calc
    ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (k + 1) (n + 1), F k m
      = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 2 (n + 1), if k < m then F k m else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
    _ = ∑ m ∈ Finset.Icc 2 (n + 1), ∑ k ∈ Finset.Icc 1 n, if k < m then F k m else 0 :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 2 (n + 1), ∑ k ∈ Finset.Icc 1 (m - 1), F k m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_Icc.mp hm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega

private lemma one_sub_mul_sum_Icc_pow (g : ℝ) (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n + 1) :
    (1 - g) * ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m) = g ^ (n + 1 - m) - g ^ n := by
  have haux : ∀ u, 1 ≤ u → u ≤ m - 1 →
      (1 - g) * ∑ k ∈ Finset.Icc 1 u, g ^ (n + k - m) =
        g ^ (n + 1 - m) - g ^ (n + u + 1 - m) := by
    intro u hu1 hum
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases hu0 : u = 0
      · subst hu0
        simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
        rw [show n + 1 + 1 - m = (n + 1 - m) + 1 by omega, pow_succ]
        ring
      · have hu1' : 1 ≤ u := Nat.pos_of_ne_zero hu0
        rw [Finset.sum_Icc_succ_top hu1, mul_add, ih hu1' (Nat.le_of_succ_le hum),
          show n + (u + 1) + 1 - m = (n + (u + 1) - m) + 1 by omega,
          show n + u + 1 - m = n + (u + 1) - m by omega, pow_succ]
        ring
  simpa [show n + (m - 1) + 1 - m = n by omega] using haux (m - 1) (by omega) le_rfl

private lemma one_sub_mul_sum_range_succ_mul_pow (g : ℝ) (n : ℕ) :
    (1 - g) * ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) * g ^ j =
      ∑ j ∈ Finset.range (n + 1), g ^ j - ((n : ℝ) + 1) * g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ _ (n + 1)]
    push_cast
    rw [pow_succ g (n + 1)]
    ring

private lemma covKernelD_double_sum_eq (q g : ℝ) (n : ℕ) :
    (g ^ n / (n + 1 : ℝ)) * ∑ k ∈ Finset.Icc 1 n, q ^ k +
        ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (k + 1) (n + 1),
          g ^ (n + k - m) * q ^ k * (g ^ (m - k) - q ^ (m - k)) /
            (((m - 1 : ℝ)) * (m : ℝ)) =
      (∑ k ∈ Finset.Icc 1 n, g ^ n * (q ^ k / (k : ℝ))) -
        ∑ m ∈ Finset.Icc 2 (n + 1),
          (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) *
            ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m) := by
  have hsplit :
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (k + 1) (n + 1),
        g ^ (n + k - m) * q ^ k * (g ^ (m - k) - q ^ (m - k)) / (((m - 1 : ℝ)) * (m : ℝ)) =
      (∑ k ∈ Finset.Icc 1 n, g ^ n * q ^ k * (1 / (k : ℝ) - 1 / ((n : ℝ) + 1))) -
        ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (k + 1) (n + 1),
          g ^ (n + k - m) * (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hinner :
        ∑ m ∈ Finset.Icc (k + 1) (n + 1),
          g ^ (n + k - m) * q ^ k * (g ^ (m - k) - q ^ (m - k)) / (((m - 1 : ℝ)) * (m : ℝ)) =
        ∑ m ∈ Finset.Icc (k + 1) (n + 1),
          (g ^ n * q ^ k * (1 / (((m : ℝ) - 1) * (m : ℝ))) -
            g ^ (n + k - m) * (q ^ m / (((m : ℝ) - 1) * (m : ℝ)))) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hkm, hmn⟩ := Finset.mem_Icc.mp hm
      have hg : g ^ (n + k - m) * g ^ (m - k) = g ^ n := by
        rw [← pow_add, show n + k - m + (m - k) = n by omega]
      have hq : q ^ k * q ^ (m - k) = q ^ m := by
        rw [← pow_add, show k + (m - k) = m by omega]
      calc
        g ^ (n + k - m) * q ^ k * (g ^ (m - k) - q ^ (m - k)) / (((m - 1 : ℝ)) * (m : ℝ))
          = (g ^ (n + k - m) * g ^ (m - k) * q ^ k -
              g ^ (n + k - m) * (q ^ k * q ^ (m - k))) / (((m : ℝ) - 1) * (m : ℝ)) := by ring
        _ = g ^ n * q ^ k * (1 / (((m : ℝ) - 1) * (m : ℝ))) -
              g ^ (n + k - m) * (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) := by
            rw [hg, hq]; ring
    rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_inv_mul_pred n k hk1 hkn]
  rw [hsplit, swap_Icc_sum]
  have hswap_pull :
      ∑ m ∈ Finset.Icc 2 (n + 1), ∑ k ∈ Finset.Icc 1 (m - 1),
        g ^ (n + k - m) * (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) =
      ∑ m ∈ Finset.Icc 2 (n + 1), (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) *
        ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap_pull]
  have hcancel :
      (g ^ n / (n + 1 : ℝ)) * ∑ k ∈ Finset.Icc 1 n, q ^ k +
        ∑ k ∈ Finset.Icc 1 n, g ^ n * q ^ k * (1 / (k : ℝ) - 1 / ((n : ℝ) + 1)) =
      ∑ k ∈ Finset.Icc 1 n, g ^ n * (q ^ k / (k : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

private lemma covKernelR_step_eq (q g : ℝ) (n : ℕ) :
    q * covKernelR q g n - covKernelR q g (n + 1) = (1 - g) * covKernelD q g n := by
  by_cases hn : n = 0
  · subst hn
    have hIcc0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp only [covKernelR_def, covKernelD_def, hIcc0, Finset.sum_empty, mul_zero, zero_add,
      Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, pow_one, div_one,
      Nat.sub_self, pow_zero, Finset.range_zero, Finset.range_one]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one]
    push_cast
    ring
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hD : (1 - g) * covKernelD q g n =
      (1 - g) * (g ^ n * (q ^ (n + 1) / (n + 1 : ℝ) + q ^ (n + 2) / (n + 2 : ℝ)) +
        (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
          ∑ j ∈ Finset.range n, (j + 1 : ℝ) * g ^ j) +
      ((1 - g) * ∑ k ∈ Finset.Icc 1 n, g ^ n * (q ^ k / (k : ℝ)) -
        (1 - g) * ∑ m ∈ Finset.Icc 2 (n + 1),
          (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) *
            ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m)) := by
    rw [covKernelD_def, add_assoc (g ^ n * _ + _), covKernelD_double_sum_eq]
    ring
  rw [hD]
  have hpart1 :
      (1 - g) * (g ^ n * (q ^ (n + 1) / (n + 1 : ℝ) + q ^ (n + 2) / (n + 2 : ℝ)) +
        (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
          ∑ j ∈ Finset.range n, (j + 1 : ℝ) * g ^ j) =
      (1 - g) * g ^ n * (q ^ (n + 1) / (n + 1 : ℝ)) +
        (q * (q ^ (n + 1) / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), g ^ j -
          (q ^ (n + 2) / (n + 2 : ℝ)) * ∑ j ∈ Finset.range (n + 2), g ^ j) := by
    have hcoeff :
        g ^ n * (q ^ (n + 2) / (n + 2 : ℝ)) +
          (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
            ∑ j ∈ Finset.range n, (j + 1 : ℝ) * g ^ j =
        (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
          ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) * g ^ j := by
      rw [Finset.sum_range_succ]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn1_ne, hn2_ne]
      ring
    have hmul :
        (1 - g) * ((q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
          ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) * g ^ j) =
        q * (q ^ (n + 1) / (n + 1 : ℝ)) * ∑ j ∈ Finset.range (n + 1), g ^ j -
          (q ^ (n + 2) / (n + 2 : ℝ)) * ∑ j ∈ Finset.range (n + 2), g ^ j := by
      rw [mul_left_comm, one_sub_mul_sum_range_succ_mul_pow g n, Finset.sum_range_succ _ (n + 1)]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [pow_succ q (n + 1)]
      field_simp [hn1_ne, hn2_ne]
      ring
    calc
      (1 - g) * (g ^ n * (q ^ (n + 1) / (n + 1 : ℝ) + q ^ (n + 2) / (n + 2 : ℝ)) +
          (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
            ∑ j ∈ Finset.range n, (j + 1 : ℝ) * g ^ j)
        = (1 - g) * g ^ n * (q ^ (n + 1) / (n + 1 : ℝ)) +
            (1 - g) * (g ^ n * (q ^ (n + 2) / (n + 2 : ℝ)) +
              (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
                ∑ j ∈ Finset.range n, (j + 1 : ℝ) * g ^ j) := by ring
      _ = (1 - g) * g ^ n * (q ^ (n + 1) / (n + 1 : ℝ)) +
            (1 - g) * ((q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
              ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) * g ^ j) := by rw [hcoeff]
      _ = _ := by rw [hmul]
  have hpart2 :
      -((1 - g) * ∑ m ∈ Finset.Icc 2 (n + 1),
          (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) * ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m)) =
      (∑ m ∈ Finset.Icc 2 (n + 1), (q ^ m / ((m : ℝ) - 1)) * (g ^ n - g ^ (n + 1 - m))) -
        ∑ m ∈ Finset.Icc 2 (n + 1), (q ^ m / (m : ℝ)) * (g ^ n - g ^ (n + 1 - m)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm2, hmn⟩ := Finset.mem_Icc.mp hm
    have hpow_neg :
        -(1 - g) * ((q ^ m / (((m : ℝ) - 1) * (m : ℝ))) *
          ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m)) =
        (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) * (g ^ n - g ^ (n + 1 - m)) := by
      have h1 := one_sub_mul_sum_Icc_pow g n m hm2 hmn
      calc
        -(1 - g) * ((q ^ m / (((m : ℝ) - 1) * (m : ℝ))) *
            ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m))
          = (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) *
              (-((1 - g) * ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m))) := by ring
        _ = (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) * (-(g ^ (n + 1 - m) - g ^ n)) := by rw [h1]
        _ = (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) * (g ^ n - g ^ (n + 1 - m)) := by ring
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
    calc
      -((1 - g) * ((q ^ m / (((m : ℝ) - 1) * (m : ℝ))) *
          ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m)))
        = -(1 - g) * ((q ^ m / (((m : ℝ) - 1) * (m : ℝ))) *
            ∑ k ∈ Finset.Icc 1 (m - 1), g ^ (n + k - m)) := by ring
      _ = (q ^ m / (((m : ℝ) - 1) * (m : ℝ))) * (g ^ n - g ^ (n + 1 - m)) := hpow_neg
      _ = (q ^ m / ((m : ℝ) - 1)) * (g ^ n - g ^ (n + 1 - m)) -
            (q ^ m / (m : ℝ)) * (g ^ n - g ^ (n + 1 - m)) := by
          field_simp [hm_ne, hm1_ne]; ring
  have hshift :
      ∑ m ∈ Finset.Icc 2 (n + 1), (q ^ m / ((m : ℝ) - 1)) * (g ^ n - g ^ (n + 1 - m)) =
        q * ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ n - g ^ (n - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun m ↦ m - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [show n + 1 - m = n - (m - 1) by omega]
      have hpow : q ^ m = q * q ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ']
      rw [hpow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring
  have hrem :
      (1 - g) * g ^ n * (q ^ (n + 1) / (n + 1 : ℝ)) +
        ((1 - g) * ∑ k ∈ Finset.Icc 1 n, g ^ n * (q ^ k / (k : ℝ)) -
          ∑ m ∈ Finset.Icc 2 (n + 1), (q ^ m / (m : ℝ)) * (g ^ n - g ^ (n + 1 - m))) =
      -∑ k ∈ Finset.Icc 1 (n + 1), (q ^ k / (k : ℝ)) * (g ^ (n + 1) - g ^ (n + 1 - k)) := by
    have hsplit_top :
        ∑ m ∈ Finset.Icc 2 (n + 1), (q ^ m / (m : ℝ)) * (g ^ n - g ^ (n + 1 - m)) =
          ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ n - g ^ (n + 1 - k)) +
            (q ^ (n + 1) / (n + 1 : ℝ)) * (g ^ n - 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1), Nat.sub_self, pow_zero]
      push_cast
      congr 1
      have hIcc1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp)]
      simp
    have hsum1 :
        (1 - g) * ∑ k ∈ Finset.Icc 1 n, g ^ n * (q ^ k / (k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ n - g ^ (n + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring
    have hdiff_sum :
        (∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ n - g ^ (n + 1))) -
          ∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ n - g ^ (n + 1 - k)) =
        -∑ k ∈ Finset.Icc 1 n, (q ^ k / (k : ℝ)) * (g ^ (n + 1) - g ^ (n + 1 - k)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit_top, hsum1, sub_add_eq_sub_sub, hdiff_sum,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.sub_self, pow_zero]
    push_cast
    have hlast :
        (1 - g) * g ^ n * (q ^ (n + 1) / ((n : ℝ) + 1)) -
          (q ^ (n + 1) / ((n : ℝ) + 1)) * (g ^ n - 1) =
        -((q ^ (n + 1) / ((n : ℝ) + 1)) * (g ^ (n + 1) - 1)) := by
      rw [pow_succ g n]
      ring
    linarith
  rw [hpart1, sub_eq_add_neg ((1 - g) * _), hpart2, hshift, covKernelR_def, covKernelR_def]
  push_cast at hrem ⊢
  rw [show n + 1 + 1 = n + 2 by omega, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  linarith

/-- Exact second-difference algebraic identity
`q * covKernelDiff q g n - covKernelDiff q g (n + 1) = (1 - g)^2 * covKernelD q g n`. -/
theorem covKernelDiff_step_eq (q g : ℝ) (n : ℕ) :
    q * covKernelDiff q g n - covKernelDiff q g (n + 1) = (1 - g) ^ 2 * covKernelD q g n := by
  rw [covKernelDiff_eq_one_sub_mul q g n, covKernelDiff_eq_one_sub_mul q g (n + 1)]
  calc
    q * ((1 - g) * covKernelR q g n) - (1 - g) * covKernelR q g (n + 1)
      = (1 - g) * (q * covKernelR q g n - covKernelR q g (n + 1)) := by ring
    _ = (1 - g) * ((1 - g) * covKernelD q g n) := by rw [covKernelR_step_eq]
    _ = (1 - g) ^ 2 * covKernelD q g n := by ring

private lemma covKernelD_nonneg {q g : ℝ} (hq0 : 0 ≤ q) (hqg : q ≤ g) (n : ℕ) :
    0 ≤ covKernelD q g n := by
  have hg0 : 0 ≤ g := le_trans hq0 hqg
  rw [covKernelD_def]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · positivity
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ pow_nonneg hq0 _)
  · refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun m hm ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hpow : 0 ≤ g ^ (m - k) - q ^ (m - k) := sub_nonneg.mpr (pow_le_pow_left₀ hq0 hqg _)
    exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hg0 _) (pow_nonneg hq0 _)) hpow)
      (mul_nonneg hm1 (Nat.cast_nonneg m))

private lemma covKernelD_pos {q g : ℝ} (hq0 : 0 < q) (hqg : q ≤ g) (n : ℕ) :
    0 < covKernelD q g n := by
  have hg0 : 0 < g := lt_of_lt_of_le hq0 hqg
  have h1 : 0 < g ^ n * (q ^ (n + 1) / (n + 1 : ℝ) + q ^ (n + 2) / (n + 2 : ℝ)) := by
    positivity
  have h2 :
      0 ≤ (q ^ (n + 2) / ((n + 1 : ℝ) * (n + 2 : ℝ))) *
        ∑ j ∈ Finset.range n, (j + 1 : ℝ) * g ^ j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
  have h3 : 0 ≤ (g ^ n / (n + 1 : ℝ)) * ∑ k ∈ Finset.Icc 1 n, q ^ k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ pow_nonneg (le_of_lt hq0) _)
  have h4 :
      0 ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc (k + 1) (n + 1),
        g ^ (n + k - m) * q ^ k * (g ^ (m - k) - q ^ (m - k)) / (((m - 1 : ℝ)) * (m : ℝ)) := by
    refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun m hm ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hpow : 0 ≤ g ^ (m - k) - q ^ (m - k) :=
      sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt hq0) hqg _)
    exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hg0) _)
      (pow_nonneg (le_of_lt hq0) _)) hpow) (mul_nonneg hm1 (Nat.cast_nonneg m))
  rw [covKernelD_def]
  linarith

/-- Pointwise inequality `covKernelDiff q g (n + 1) ≤ q * covKernelDiff q g n` for `0 ≤ q ≤ g`. -/
theorem covKernelDiff_succ_le {q g : ℝ} (hq0 : 0 ≤ q) (hqg : q ≤ g) (n : ℕ) :
    covKernelDiff q g (n + 1) ≤ q * covKernelDiff q g n := by
  have h := covKernelDiff_step_eq q g n
  have hd := covKernelD_nonneg hq0 hqg n
  have hsq : 0 ≤ (1 - g) ^ 2 * covKernelD q g n := mul_nonneg (sq_nonneg _) hd
  linarith

/-- Strict pointwise inequality `covKernelDiff q g (n + 1) < q * covKernelDiff q g n` for
`0 < q ≤ g < 1`. -/
theorem covKernelDiff_succ_lt {q g : ℝ} (hq0 : 0 < q) (hqg : q ≤ g) (hg1 : g < 1) (n : ℕ) :
    covKernelDiff q g (n + 1) < q * covKernelDiff q g n := by
  have h := covKernelDiff_step_eq q g n
  have hd := covKernelD_pos hq0 hqg n
  have h1g : 0 < (1 - g) ^ 2 := sq_pos_of_pos (sub_pos.mpr hg1)
  have hpos : 0 < (1 - g) ^ 2 * covKernelD q g n := mul_pos h1g hd
  linarith

/-! ### 2. Integrated Strict Step Inequality -/

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc
      1 - ((m + 1 : ℕ) : ℝ) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
        push_cast; nlinarith [sq_nonneg x]
      _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
      _ = (1 - x) ^ (m + 1) := (pow_succ _ _).symm

private lemma pow_sub_pow_bounds {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {n k : ℕ} (hkn : k ≤ n) :
    0 ≤ g ^ (n - k) - g ^ n ∧ g ^ (n - k) - g ^ n ≤ (k : ℝ) * (1 - g) := by
  have hdiff : g ^ (n - k) - g ^ n = g ^ (n - k) * (1 - g ^ k) := by
    rw [show g ^ n = g ^ (n - k) * g ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]; ring
  have h1gk : 0 ≤ 1 - g ^ k := sub_nonneg.mpr (pow_le_one₀ hg0 hg1)
  have hber : 1 - g ^ k ≤ (k : ℝ) * (1 - g) := by
    have h := one_sub_mul_le_pow_real (x := 1 - g) (by linarith) k
    rw [sub_sub_cancel] at h
    linarith
  refine ⟨by rw [hdiff]; exact mul_nonneg (pow_nonneg hg0 _) h1gk, ?_⟩
  rw [hdiff]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ hg0 hg1) h1gk) (by linarith)

private lemma mixedCdf_bounds_of_survival {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    {M : ℝ} (hsum : wetCdf f M + wetSurvival f M = 1)
    (hs0 : 0 ≤ wetSurvival f M) (hs1 : wetSurvival f M ≤ 1) :
    mixedCdf q f M = 1 - (1 - q) * wetSurvival f M ∧
      0 ≤ mixedCdf q f M ∧ q ≤ mixedCdf q f M ∧ mixedCdf q f M ≤ 1 := by
  have hg_eq := mixedCdf_eq_one_sub (q := q) hsum
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine ⟨hg_eq, ?_, ?_, ?_⟩ <;> rw [hg_eq] <;> nlinarith

private lemma integrableOn_finset_sum_mem {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hint : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioi 0)) :
    IntegrableOn (fun M ↦ ∑ i ∈ s, g i M) (Set.Ioi 0) ∧
      ∫ M in Set.Ioi (0 : ℝ), ∑ i ∈ s, g i M = ∑ i ∈ s, ∫ M in Set.Ioi (0 : ℝ), g i M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hint i (Finset.mem_insert.mpr (Or.inr hi))
    exact ⟨(hint a (Finset.mem_insert_self a s)).add h1,
      by rw [integral_add (hint a (Finset.mem_insert_self a s)) h1, h2]⟩

private lemma integrableOn_covKernel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (n : ℕ) :
    IntegrableOn (fun M ↦ covKernel q (mixedCdf q f M) n) (Set.Ioi 0) ∧
      explicitRecordMaxCov q f n = ∫ M in Set.Ioi 0, covKernel q (mixedCdf q f M) n := by
  have heq : ∀ᵐ M ∂(volume.restrict (Set.Ioi 0)),
      mixedCdf q f M = 1 - (1 - q) * wetSurvival f M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    exact mixedCdf_eq_one_sub (hsum M hM)
  have hmix : AEStronglyMeasurable (fun M ↦ mixedCdf q f M) (volume.restrict (Set.Ioi 0)) :=
    (aestronglyMeasurable_const.sub (hint.aestronglyMeasurable.const_mul _)).congr
      (EventuallyEq.symm heq)
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      IntegrableOn (fun M ↦ (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n))
        (Set.Ioi 0) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    refine ((hint.const_mul ((k : ℝ) * (1 - q))).const_mul (q ^ k / (k : ℝ))).mono'
      (((hmix.pow _).sub (hmix.pow _)).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    obtain ⟨hg_eq, hg0, _, hg1⟩ :=
      mixedCdf_bounds_of_survival hq0 hq1 (hsum M hM) (hnonneg M hM) (hle1 M hM)
    obtain ⟨hlo, hhi⟩ := pow_sub_pow_bounds hg0 hg1 hkn
    have hqpow : 0 ≤ q ^ k / (k : ℝ) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hqpow hlo)]
    calc
      (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n)
        ≤ (q ^ k / (k : ℝ)) * ((k : ℝ) * (1 - mixedCdf q f M)) :=
          mul_le_mul_of_nonneg_left hhi hqpow
      _ = (q ^ k / (k : ℝ)) * ((k : ℝ) * (1 - q) * wetSurvival f M) := by
          rw [hg_eq]; ring
  obtain ⟨hint_sum, hint_eq⟩ := integrableOn_finset_sum_mem (Finset.Icc 1 n)
    (fun k M ↦ (q ^ k / (k : ℝ)) * (mixedCdf q f M ^ (n - k) - mixedCdf q f M ^ n)) hterm
  have hint_cov : IntegrableOn (fun M ↦ covKernel q (mixedCdf q f M) n) (Set.Ioi 0) := by
    simp_rw [covKernel_def]
    exact hint_sum
  refine ⟨hint_cov, ?_⟩
  rw [explicitRecordMaxCov_def]
  simp_rw [covKernel_def]
  rw [hint_eq]
  exact Finset.sum_congr rfl fun k _ ↦ (MeasureTheory.integral_const_mul _ _).symm

private lemma explicitRecordMaxCov_diff_eq_integral {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : ℝ → ℝ} (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) (n : ℕ) :
    IntegrableOn (fun M ↦ covKernelDiff q (mixedCdf q f M) n) (Set.Ioi 0) ∧
      explicitRecordMaxCov q f (n + 1) - explicitRecordMaxCov q f n =
        ∫ M in Set.Ioi 0, covKernelDiff q (mixedCdf q f M) n := by
  obtain ⟨hi1, he1⟩ := integrableOn_covKernel hq0 hq1 hsum hnonneg hle1 hint (n + 1)
  obtain ⟨hi0, he0⟩ := integrableOn_covKernel hq0 hq1 hsum hnonneg hle1 hint n
  refine ⟨(hi1.sub hi0).congr_fun (fun M _ ↦ (covKernelDiff_def _ _ _).symm)
    measurableSet_Ioi, ?_⟩
  rw [he1, he0, ← integral_sub hi1 hi0]
  exact setIntegral_congr_fun measurableSet_Ioi fun M _ ↦ (covKernelDiff_def _ _ _).symm

private lemma secondTailMoment_le_firstTailMoment {f : ℝ → ℝ}
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0)) :
    secondTailMoment f ≤ firstTailMoment f := by
  have hint2 : IntegrableOn (fun M ↦ (wetSurvival f M) ^ 2) (Set.Ioi 0) := by
    refine hint.mono' (hint.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
    have hs0 := hnonneg M hM
    have hs1 := hle1 M hM
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  rw [secondTailMoment_def, firstTailMoment_def]
  refine setIntegral_mono_on hint2 hint measurableSet_Ioi fun M hM ↦ ?_
  have hs0 := hnonneg M hM
  have hs1 := hle1 M hM
  nlinarith

/-- Strict integrated inequality on consecutive differences of `C_q(n)`: for `0 < q < 1` and
`0 < μ_2` (which gives `0 < μ_1`), `C_q(n + 2) - C_q(n + 1) < q * (C_q(n + 1) - C_q(n))` for all
`n : ℕ` (in particular for all `n ≥ 1`). -/
theorem explicitRecordMaxCov_step_strict {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ}
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) (n : ℕ) :
    explicitRecordMaxCov q f (n + 2) - explicitRecordMaxCov q f (n + 1) <
      q * (explicitRecordMaxCov q f (n + 1) - explicitRecordMaxCov q f n) := by
  have hμ1 : 0 < firstTailMoment f :=
    lt_of_lt_of_le hμ2 (secondTailMoment_le_firstTailMoment hnonneg hle1 hint)
  obtain ⟨hi_n, he_n⟩ := explicitRecordMaxCov_diff_eq_integral (le_of_lt hq0) (le_of_lt hq1)
    hsum hnonneg hle1 hint n
  obtain ⟨hi_n1, he_n1⟩ := explicitRecordMaxCov_diff_eq_integral (le_of_lt hq0) (le_of_lt hq1)
    hsum hnonneg hle1 hint (n + 1)
  let φ : ℝ → ℝ := fun M ↦
    q * covKernelDiff q (mixedCdf q f M) n - covKernelDiff q (mixedCdf q f M) (n + 1)
  have hφ_int : IntegrableOn φ (Set.Ioi 0) := (hi_n.const_mul q).sub hi_n1
  have hφ_eq :
      q * (explicitRecordMaxCov q f (n + 1) - explicitRecordMaxCov q f n) -
        (explicitRecordMaxCov q f (n + 2) - explicitRecordMaxCov q f (n + 1)) =
      ∫ M in Set.Ioi 0, φ M := by
    rw [he_n, he_n1, ← integral_const_mul, ← integral_sub (hi_n.const_mul q) hi_n1]
  have hφ_nonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ φ M := by
    intro M hM
    obtain ⟨_, _, hqg, _⟩ := mixedCdf_bounds_of_survival (le_of_lt hq0) (le_of_lt hq1)
      (hsum M hM) (hnonneg M hM) (hle1 M hM)
    exact sub_nonneg.mpr (covKernelDiff_succ_le (le_of_lt hq0) hqg n)
  have hInt_nonneg : 0 ≤ ∫ M in Set.Ioi 0, φ M :=
    setIntegral_nonneg measurableSet_Ioi hφ_nonneg
  have hInt_pos : 0 < ∫ M in Set.Ioi 0, φ M := by
    by_contra hle
    have hzero : ∫ M in Set.Ioi 0, φ M = 0 := le_antisymm (not_lt.mp hle) hInt_nonneg
    have hae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] φ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with M hM
      exact hφ_nonneg M hM
    have hae_zero : φ =ᵐ[volume.restrict (Set.Ioi 0)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hφ_int).mp hzero
    have hsurv_zero : wetSurvival f =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_zero] with M hM hφM
      obtain ⟨hg_eq, _, hqg, _⟩ := mixedCdf_bounds_of_survival (le_of_lt hq0) (le_of_lt hq1)
        (hsum M hM) (hnonneg M hM) (hle1 M hM)
      by_contra hne
      have hs_pos : 0 < wetSurvival f M := lt_of_le_of_ne (hnonneg M hM) (Ne.symm hne)
      have hg1 : mixedCdf q f M < 1 := by
        have h1q : 0 < 1 - q := sub_pos.mpr hq1
        rw [hg_eq]
        nlinarith
      have hpos_M : 0 < φ M := sub_pos.mpr (covKernelDiff_succ_lt hq0 hqg hg1 n)
      exact ne_of_gt hpos_M hφM
    have hμ1_zero : firstTailMoment f = 0 := by
      rw [firstTailMoment_def]
      exact integral_eq_zero_of_ae hsurv_zero
    linarith
  linarith

/-! ### 3. Universal Shape-Transition Regimes -/

private lemma strictAntiOn_nat_Ici_of_succ_lt {g : ℕ → ℝ} {a : ℕ}
    (h : ∀ n, a ≤ n → g (n + 1) < g n) :
    StrictAntiOn g {n : ℕ | a ≤ n} := by
  intro m hm n hn hmn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
    · exact h m hm
    · have hak : a ≤ k := le_trans hm (le_of_lt hlt)
      exact lt_trans (h k hak) (ih hak hlt)

private lemma strictMonoOn_nat_Icc_of_lt_succ {g : ℕ → ℝ} {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → g k < g (k + 1)) :
    ∀ m n, a ≤ m → m < n → n ≤ b → g m < g n := by
  intro m n hm hmn hnb
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
    · exact h m hm hnb
    · exact lt_trans (ih hlt (Nat.le_of_succ_le hnb)) (h k (le_trans hm (le_of_lt hlt)) hnb)

/-- Stepwise strict decrease for `0 < q < q_c`: `C_q(n + 1) < C_q(n)` for every `n ≥ 1`. -/
theorem explicitRecordMaxCov_succ_lt_of_lt_criticalDryProb {f : ℝ → ℝ}
    {q : ℝ} (hq0 : 0 < q) (hq_crit : q < criticalDryProb f)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    ∀ n, 1 ≤ n → explicitRecordMaxCov q f (n + 1) < explicitRecordMaxCov q f n := by
  have hqc1 : criticalDryProb f < 1 :=
    criticalDryProb_lt_one hμ2 (secondTailMoment_le_firstTailMoment hnonneg hle1 hint)
  have hq1 : q < 1 := lt_trans hq_crit hqc1
  have h21 : explicitRecordMaxCov q f 2 < explicitRecordMaxCov q f 1 :=
    (explicitRecordMaxCov_two_lt_one_iff hq0 hq1 hsum hnonneg hle1 hint hμ2).mpr hq_crit
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact h21
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have ihk : explicitRecordMaxCov q f (k + 1) < explicitRecordMaxCov q f k := ih hk1
      have hstep := explicitRecordMaxCov_step_strict hq0 hq1 hsum hnonneg hle1 hint hμ2 k
      have hqdiff : q * (explicitRecordMaxCov q f (k + 1) - explicitRecordMaxCov q f k) < 0 :=
        mul_neg_of_pos_of_neg hq0 (sub_neg.mpr ihk)
      linarith

/-- Monotone decay regime (`q < q_c`): for `0 < q < criticalDryProb f`, `C_q(n)` is strictly
decreasing on `{n : ℕ | 1 ≤ n}` (`\label{cond_qc}`). -/
theorem explicitRecordMaxCov_strictAntiOn_of_lt_criticalDryProb {f : ℝ → ℝ}
    {q : ℝ} (hq0 : 0 < q) (hq_crit : q < criticalDryProb f)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    StrictAntiOn (explicitRecordMaxCov q f) {n : ℕ | 1 ≤ n} :=
  strictAntiOn_nat_Ici_of_succ_lt
    (explicitRecordMaxCov_succ_lt_of_lt_criticalDryProb hq0 hq_crit hsum hnonneg hle1 hint hμ2)

/-- Critical boundary shape (`q = q_c`): `C_q(2) = C_q(1)` and `C_q(n)` is strictly decreasing on
`{n : ℕ | 2 ≤ n}`. -/
theorem explicitRecordMaxCov_criticalDryProb_shape {f : ℝ → ℝ}
    {q : ℝ} (hq_eq : q = criticalDryProb f)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    explicitRecordMaxCov q f 2 = explicitRecordMaxCov q f 1 ∧
      StrictAntiOn (explicitRecordMaxCov q f) {n : ℕ | 2 ≤ n} := by
  have hq0 : 0 < q := hq_eq ▸ criticalDryProb_pos f
  have hq1 : q < 1 :=
    hq_eq ▸ criticalDryProb_lt_one hμ2 (secondTailMoment_le_firstTailMoment hnonneg hle1 hint)
  have h21 : explicitRecordMaxCov q f 2 = explicitRecordMaxCov q f 1 :=
    (explicitRecordMaxCov_two_eq_one_iff hq0 hq1 hsum hnonneg hle1 hint hμ2).mpr hq_eq
  have h32 : explicitRecordMaxCov q f 3 < explicitRecordMaxCov q f 2 := by
    have hstep := explicitRecordMaxCov_step_strict hq0 hq1 hsum hnonneg hle1 hint hμ2 1
    rw [h21, sub_self, mul_zero] at hstep
    linarith
  have hsucc : ∀ n, 2 ≤ n → explicitRecordMaxCov q f (n + 1) < explicitRecordMaxCov q f n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hn with hk2 | hk2
      · rw [← hk2]; exact h32
      · have hk2' : 2 ≤ k := Nat.lt_succ_iff.mp hk2
        have ihk : explicitRecordMaxCov q f (k + 1) < explicitRecordMaxCov q f k := ih hk2'
        have hstep := explicitRecordMaxCov_step_strict hq0 hq1 hsum hnonneg hle1 hint hμ2 k
        have hqdiff : q * (explicitRecordMaxCov q f (k + 1) - explicitRecordMaxCov q f k) < 0 :=
          mul_neg_of_pos_of_neg hq0 (sub_neg.mpr ihk)
        linarith
  exact ⟨h21, strictAntiOn_nat_Ici_of_succ_lt hsucc⟩

/-- Unimodal regime (`q_c < q < 1`): there exists a peak index `n_star ≥ 2` such that `C_q(n)`
strictly increases on `1 ≤ n ≤ n_star`, satisfies `C_q(n_star + 1) ≤ C_q(n_star)`, strictly
decreases on `n ≥ n_star + 1`, and attains its global maximum over `n ≥ 1` at `n_star` (with strict
inequality for every `n < n_star` and every `n > n_star + 1`) (`\label{cond_qc}`). -/
theorem explicitRecordMaxCov_unimodal_of_gt_criticalDryProb {f : ℝ → ℝ}
    {q : ℝ} (hq_crit : criticalDryProb f < q) (hq1 : q < 1)
    (hsum : ∀ M ∈ Set.Ioi (0 : ℝ), wetCdf f M + wetSurvival f M = 1)
    (hnonneg : ∀ M ∈ Set.Ioi (0 : ℝ), 0 ≤ wetSurvival f M)
    (hle1 : ∀ M ∈ Set.Ioi (0 : ℝ), wetSurvival f M ≤ 1)
    (hint : IntegrableOn (wetSurvival f) (Set.Ioi 0))
    (hμ2 : 0 < secondTailMoment f) :
    ∃ n_star : ℕ, 2 ≤ n_star ∧
      (∀ m n, 1 ≤ m → m < n → n ≤ n_star →
        explicitRecordMaxCov q f m < explicitRecordMaxCov q f n) ∧
      explicitRecordMaxCov q f (n_star + 1) ≤ explicitRecordMaxCov q f n_star ∧
      (∀ n, n_star + 1 ≤ n →
        explicitRecordMaxCov q f (n + 1) < explicitRecordMaxCov q f n) ∧
      StrictAntiOn (explicitRecordMaxCov q f) {n : ℕ | n_star + 1 ≤ n} ∧
      (∀ n, 1 ≤ n → explicitRecordMaxCov q f n ≤ explicitRecordMaxCov q f n_star) ∧
      (∀ n, 1 ≤ n → (n < n_star ∨ n_star + 1 < n) →
        explicitRecordMaxCov q f n < explicitRecordMaxCov q f n_star) := by
  have hq0 : 0 < q := lt_trans (criticalDryProb_pos f) hq_crit
  have h12 : explicitRecordMaxCov q f 1 < explicitRecordMaxCov q f 2 :=
    (explicitRecordMaxCov_one_lt_two_iff hq0 hq1 hsum hnonneg hle1 hint hμ2).mpr hq_crit
  have hpos1 : 0 < explicitRecordMaxCov q f 1 :=
    explicitRecordMaxCov_one_pos hq0 hq1 hsum hnonneg hle1 hint hμ2
  have hpos2 : 0 < explicitRecordMaxCov q f 2 := lt_trans hpos1 h12
  have hex : ∃ n, 1 ≤ n ∧ explicitRecordMaxCov q f (n + 1) ≤ explicitRecordMaxCov q f n := by
    by_contra hno
    push Not at hno
    have hge2 : ∀ n, 2 ≤ n → explicitRecordMaxCov q f 2 ≤ explicitRecordMaxCov q f n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hn with hk2 | hk2
        · rw [← hk2]
        · have hk2' : 2 ≤ k := Nat.lt_succ_iff.mp hk2
          exact le_trans (ih hk2') (le_of_lt (hno k (by omega)))
    have hlim := tendsto_explicitRecordMaxCov_zero hq0 hq1 hsum hnonneg hle1 hint
    have hle0 : explicitRecordMaxCov q f 2 ≤ 0 :=
      ge_of_tendsto hlim (eventually_atTop.mpr ⟨2, hge2⟩)
    linarith
  classical
  let n_star : ℕ := Nat.find hex
  have hn_spec : 1 ≤ n_star ∧
      explicitRecordMaxCov q f (n_star + 1) ≤ explicitRecordMaxCov q f n_star :=
    Nat.find_spec hex
  have hn_ne1 : n_star ≠ 1 := by
    intro heq
    have hle := hn_spec.2
    rw [heq] at hle
    linarith
  have hn2 : 2 ≤ n_star := by omega
  have hinc_lt : ∀ k, 1 ≤ k → k < n_star →
      explicitRecordMaxCov q f k < explicitRecordMaxCov q f (k + 1) := by
    intro k hk1 hklt
    by_contra hle
    push Not at hle
    exact Nat.find_min hex hklt ⟨hk1, hle⟩
  have hmono : ∀ m n, 1 ≤ m → m < n → n ≤ n_star →
      explicitRecordMaxCov q f m < explicitRecordMaxCov q f n :=
    strictMonoOn_nat_Icc_of_lt_succ hinc_lt
  have hturn : explicitRecordMaxCov q f (n_star + 2) < explicitRecordMaxCov q f (n_star + 1) := by
    have hstep := explicitRecordMaxCov_step_strict hq0 hq1 hsum hnonneg hle1 hint hμ2 n_star
    have hqle : q * (explicitRecordMaxCov q f (n_star + 1) - explicitRecordMaxCov q f n_star) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq0) (sub_nonpos.mpr hn_spec.2)
    linarith
  have hdec_succ : ∀ n, n_star + 1 ≤ n →
      explicitRecordMaxCov q f (n + 1) < explicitRecordMaxCov q f n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hn with hk | hk
      · rw [← hk]; exact hturn
      · have hk' : n_star + 1 ≤ k := Nat.lt_succ_iff.mp hk
        have ihk : explicitRecordMaxCov q f (k + 1) < explicitRecordMaxCov q f k := ih hk'
        have hstep := explicitRecordMaxCov_step_strict hq0 hq1 hsum hnonneg hle1 hint hμ2 k
        have hqdiff : q * (explicitRecordMaxCov q f (k + 1) - explicitRecordMaxCov q f k) < 0 :=
          mul_neg_of_pos_of_neg hq0 (sub_neg.mpr ihk)
        linarith
  have hanti : StrictAntiOn (explicitRecordMaxCov q f) {n : ℕ | n_star + 1 ≤ n} :=
    strictAntiOn_nat_Ici_of_succ_lt hdec_succ
  have hpeak_strict : ∀ n, 1 ≤ n → (n < n_star ∨ n_star + 1 < n) →
      explicitRecordMaxCov q f n < explicitRecordMaxCov q f n_star := by
    intro n hn hne
    rcases hne with hlt | hgt
    · exact hmono n n_star hn hlt le_rfl
    · have hn1 : n_star + 1 ≤ n := le_of_lt hgt
      have hlt_n1 : explicitRecordMaxCov q f n < explicitRecordMaxCov q f (n_star + 1) :=
        hanti (by simp : (n_star + 1) ∈ {k : ℕ | n_star + 1 ≤ k}) hn1 hgt
      exact lt_of_lt_of_le hlt_n1 hn_spec.2
  have hpeak_le : ∀ n, 1 ≤ n → explicitRecordMaxCov q f n ≤ explicitRecordMaxCov q f n_star := by
    intro n hn
    rcases lt_trichotomy n n_star with hlt | rfl | hgt
    · exact le_of_lt (hpeak_strict n hn (Or.inl hlt))
    · exact le_rfl
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt1
      · exact hn_spec.2
      · exact le_of_lt (hpeak_strict n hn (Or.inr hgt1))
  exact ⟨n_star, hn2, hmono, hn_spec.2, hdec_succ, hanti, hpeak_le, hpeak_strict⟩

end Papers.arxiv_2610_23217
