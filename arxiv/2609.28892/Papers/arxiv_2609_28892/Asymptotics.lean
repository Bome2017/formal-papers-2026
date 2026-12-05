module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2609_28892.Bijection
public import Papers.arxiv_2609_28892.NetworkBijection

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Exact Network Enumeration and Asymptotic Proportion

This module formalizes Section 5 of Hexuan Liu, *Trident Tableaux
for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux*
(`arXiv:2609.28892v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the Cardona–Zhang formula $\mathrm{TC}_{m,1} = m(2m-1)!! - 2^{m-1} m!$, the exact trident-network
enumeration $\mathrm{TR}_{m,1} = 3 \binom{m}{3} (2m-5)!!$ for $m \ge 3$, the $O(m^{-1/2})$ and
$O(m^{-1})$ error estimates, and the limiting proportion $\mathrm{TR}_{m,1} / \mathrm{TC}_{m,1}
\to 1/8$ as $m \to \infty$.

## Main declarations

- `Papers.arxiv_2609_28892.tcCount_eq`:
  $\mathrm{TC}_{m,1} = m(2m-1)!! - 2^{m-1} m!$ for `1 ≤ m`.
- `Papers.arxiv_2609_28892.trCount_eq`:
  $\mathrm{TR}_{m,1} = 3 \binom{m}{3} (2m-5)!!$ for `3 ≤ m`.
- `Papers.arxiv_2609_28892.two_pow_mul_factorial_div_mul_doubleFactorial_eq`,
  `Papers.arxiv_2609_28892.tcCount_div_mul_doubleFactorial_eq`,
  `Papers.arxiv_2609_28892.trCount_div_mul_doubleFactorial_eq`:
  exact rational-real ratio formulas.
- `Papers.arxiv_2609_28892.two_pow_mul_factorial_div_isBigO`,
  `Papers.arxiv_2609_28892.tcCount_div_sub_one_isBigO`,
  `Papers.arxiv_2609_28892.trCount_div_sub_one_div_eight_isBigO`, and
  `Papers.arxiv_2609_28892.trCount_div_tcCount_sub_one_div_eight_isBigO`: explicit
  $O(m^{-1/2})$ and $O(m^{-1})$ asymptotic bounds.
- `Papers.arxiv_2609_28892.tendsto_tcCount_div_mul_doubleFactorial`,
  `Papers.arxiv_2609_28892.tendsto_trCount_div_mul_doubleFactorial`,
  `Papers.arxiv_2609_28892.tendsto_trCount_div_tcCount`, and
  `Papers.arxiv_2609_28892.network_count`: convergence of ratios and Corollary
  `\label{cor:network-count}`.

## Source correspondence

- `arxiv.tex` §1 (lines 130–133) & §5 (`\label{cor:network-count}`, lines 442–507): `tcCount_eq`,
  `trCount_eq`, `two_pow_mul_factorial_div_mul_doubleFactorial_eq`,
  `trCount_div_mul_doubleFactorial_eq`, `two_pow_mul_factorial_div_isBigO`,
  `tcCount_div_sub_one_isBigO`, `trCount_div_sub_one_div_eight_isBigO`,
  `trCount_div_tcCount_sub_one_div_eight_isBigO`, `tendsto_trCount_div_tcCount`, `network_count`.

## Formalization Notes

None.
-/

public section

open Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2609_28892

/-! ### Exact factorial and double-factorial enumeration of `tcCount` and `trCount` -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases k with _ | j
    · simp
    · simp; ring

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, mul_add, ih, show 6 * k.choose 2 = 3 * (2 * k.choose 2) by ring,
      two_mul_choose_two]
    rcases k with _ | _ | j
    · simp
    · simp
    · simp; ring

private lemma mul_doubleFactorial_eq_add_two (k : ℕ) :
    (2 * k + 1) * (2 * k - 1)‼ = (2 * k + 1)‼ := by
  cases k with
  | zero => decide
  | succ j =>
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, Nat.doubleFactorial_add_two]

/-- Identity $\binom{2m}{m} m! = 2^m (2m - 1)!!$ for all `m : ℕ`. -/
theorem choose_two_mul_mul_factorial (m : ℕ) :
    (2 * m).choose m * Nat.factorial m = 2 ^ m * (2 * m - 1)‼ := by
  rcases m with _ | k
  · decide
  · have hch : (2 * (k + 1)).choose (k + 1) * Nat.factorial (k + 1) * Nat.factorial (k + 1) =
        Nat.factorial (2 * k + 2) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
      rwa [show 2 * (k + 1) - (k + 1) = k + 1 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega] at h
    have hfac : Nat.factorial (2 * k + 2) = (2 * (k + 1))‼ * (2 * k + 1)‼ := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    rw [Nat.doubleFactorial_two_mul (k + 1)] at hfac
    have heq : ((2 * (k + 1)).choose (k + 1) * Nat.factorial (k + 1)) * Nat.factorial (k + 1) =
        (2 ^ (k + 1) * (2 * k + 1)‼) * Nat.factorial (k + 1) := by
      rw [hch, hfac]; ring
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k + 1)) heq

/-- Dominance $2^{m-1} m! \le m (2m - 1)!!$ for every `1 ≤ m`. -/
theorem two_pow_mul_factorial_le_mul_doubleFactorial {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m - 1) * Nat.factorial m ≤ m * (2 * m - 1)‼ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h4 : 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using
      Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  have hcb : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * ((2 * k + 1) * (2 * k).choose k) := by
    have h := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    linarith
  have hle1 : 2 * 4 ^ k ≤ (k + 1) * (2 * (k + 1)).choose (k + 1) := by omega
  have hle2 := Nat.mul_le_mul_right (Nat.factorial (k + 1)) hle1
  have hlhs : 2 * 4 ^ k * Nat.factorial (k + 1) =
      2 ^ (k + 1) * (2 ^ k * Nat.factorial (k + 1)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, two_mul, pow_add]; ring
  have hrhs : (k + 1) * (2 * (k + 1)).choose (k + 1) * Nat.factorial (k + 1) =
      2 ^ (k + 1) * ((k + 1) * (2 * (k + 1) - 1)‼) := by
    rw [mul_assoc, choose_two_mul_mul_factorial (k + 1)]; ring
  rw [hlhs, hrhs] at hle2
  simpa [Nat.succ_sub_one] using
    Nat.le_of_mul_le_mul_left hle2 (pow_pos (by decide : 0 < 2) (k + 1))

/-- Cardona–Zhang closed form $\mathrm{TC}_{m,1} = m(2m - 1)!! - 2^{m-1} m!$ for `1 ≤ m`. -/
theorem tcCount_eq {m : ℕ} (hm : 1 ≤ m) :
    tcCount m = m * (2 * m - 1)‼ - 2 ^ (m - 1) * Nat.factorial m := by
  rcases m with _ | _ | k
  · omega
  · rw [tcCount_eq_zero_of_lt_two (by decide)]; decide
  · have hmul := two_pow_mul_tcCount_eq_factorial_mul_card_tridentShape (m := k + 2) (by omega)
    rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hmul
    have h2 : 2 ^ (k + 1) * tcCount (k + 2) =
        Nat.factorial (k + 2) * (2 * Fintype.card (TridentShapeTableau (k + 1))) := by
      rw [pow_succ', mul_assoc, hmul]; ring
    rw [two_mul_card_tridentShapeTableau (by omega : 1 ≤ k + 1), Nat.mul_sub] at h2
    have hterm1 : Nat.factorial (k + 2) * ((2 * (k + 1) + 1) * (2 * (k + 1)).choose (k + 1)) =
        2 ^ (k + 1) * ((k + 2) * (2 * (k + 2) - 1)‼) := by
      rw [Nat.factorial_succ]
      calc
        (k + 2) * Nat.factorial (k + 1) * ((2 * (k + 1) + 1) * (2 * (k + 1)).choose (k + 1))
          = (k + 2) * (2 * k + 3) * ((2 * (k + 1)).choose (k + 1) * Nat.factorial (k + 1)) := by
              ring
        _ = (k + 2) * (2 * k + 3) * (2 ^ (k + 1) * (2 * k + 1)‼) := by
              rw [choose_two_mul_mul_factorial (k + 1)]; rfl
        _ = 2 ^ (k + 1) * ((k + 2) * ((2 * k + 1 + 2) * (2 * k + 1)‼)) := by ring
        _ = 2 ^ (k + 1) * ((k + 2) * (2 * (k + 2) - 1)‼) := by
              rw [← Nat.doubleFactorial_add_two (2 * k + 1)]; rfl
    have hterm2 : Nat.factorial (k + 2) * 4 ^ (k + 1) =
        2 ^ (k + 1) * (2 ^ (k + 1) * Nat.factorial (k + 2)) := by
      rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]; ring
    rw [hterm1, hterm2, ← Nat.mul_sub] at h2
    simpa [Nat.succ_sub_one] using
      Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (k + 1)) h2

/-- Exact trident-network enumeration $\mathrm{TR}_{m,1} = 3 \binom{m}{3} (2m - 5)!!$ for
`3 ≤ m` (`cor:network-count`). -/
theorem trCount_eq {m : ℕ} (hm : 3 ≤ m) :
    trCount m = 3 * m.choose 3 * (2 * m - 5)‼ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hmul := two_pow_mul_trCount_eq_factorial_mul_aCount (m := k + 3) (by omega)
  rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega, aCount_eq,
    tridentFormula_add_two k] at hmul
  have hfac : Nat.factorial (k + 3) = 2 * (3 * (k + 3).choose 3) * Nat.factorial k := by
    have h6 := six_mul_choose_three (k + 3)
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at h6
    calc
      Nat.factorial (k + 3)
        = ((k + 3) * (k + 2) * (k + 1)) * Nat.factorial k := by
            rw [Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1), Nat.factorial_succ k]; ring
      _ = (6 * (k + 3).choose 3) * Nat.factorial k := by rw [h6]
      _ = 2 * (3 * (k + 3).choose 3) * Nat.factorial k := by ring
  have hrhs : Nat.factorial (k + 3) * ((2 * k + 1) * (2 * k).choose k) =
      2 ^ (k + 1) * (3 * (k + 3).choose 3 * (2 * (k + 3) - 5)‼) := by
    rw [hfac, show 2 * (k + 3) - 5 = 2 * k + 1 by omega, ← mul_doubleFactorial_eq_add_two k]
    calc
      2 * (3 * (k + 3).choose 3) * Nat.factorial k * ((2 * k + 1) * (2 * k).choose k)
        = 2 * (3 * (k + 3).choose 3) * (2 * k + 1) * ((2 * k).choose k * Nat.factorial k) := by
            ring
      _ = 2 * (3 * (k + 3).choose 3) * (2 * k + 1) * (2 ^ k * (2 * k - 1)‼) := by
            rw [choose_two_mul_mul_factorial k]
      _ = 2 ^ (k + 1) * (3 * (k + 3).choose 3 * ((2 * k + 1) * (2 * k - 1)‼)) := by
            rw [pow_succ']; ring
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (k + 1)) hmul

@[simp] theorem tcCount_two : tcCount 2 = 2 := by rw [tcCount_eq (by decide)]; decide
@[simp] theorem tcCount_three : tcCount 3 = 21 := by rw [tcCount_eq (by decide)]; decide
@[simp] theorem trCount_three : trCount 3 = 3 := by rw [trCount_eq (by decide)]; decide
@[simp] theorem trCount_four : trCount 4 = 36 := by rw [trCount_eq (by decide)]; decide

/-- Every one-reticulation tree-child network count with `2 ≤ m` leaves is positive. -/
theorem tcCount_pos {m : ℕ} (hm : 2 ≤ m) : 0 < tcCount m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [← Nat.mul_pos_iff_of_pos_left (pow_pos (by decide : 0 < 2) ((n + 2) - 2)),
    two_pow_mul_tcCount_eq_factorial_mul_card_tridentShape (by omega)]
  refine Nat.mul_pos (Nat.factorial_pos _) ?_
  have h2 := two_mul_card_tridentShapeTableau (n := n + 1) (by omega)
  have hcb : (n + 1) * (2 * (n + 1)).choose (n + 1) =
      2 * ((2 * n + 1) * (2 * n).choose n) := by
    have h := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    linarith
  have hch_pos : 0 < (2 * (n + 1)).choose (n + 1) := Nat.choose_pos (by omega)
  have h4 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h4
  have h1 : 4 ^ (n + 1) < (2 * (n + 1) + 1) * (2 * (n + 1)).choose (n + 1) := by
    have hpow : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    nlinarith
  exact Nat.pos_of_mul_pos_left (h2 ▸ Nat.sub_pos_of_lt h1)

/-! ### Ratio formulas, elementary central-binomial bound, and $O$-estimates -/

/-- Exact identity $\frac{2^{m-1} m!}{m (2m - 1)!!} = \frac{4^m}{2m \binom{2m}{m}}$ for
`1 ≤ m`. -/
theorem two_pow_mul_factorial_div_mul_doubleFactorial_eq {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (m - 1) * (Nat.factorial m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) =
      (4 : ℝ) ^ m / (2 * (m : ℝ) * ((2 * m).choose m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdf : ((2 * m - 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * m - 1)).ne'
  have hch : ((2 * m).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcast : ((2 * m).choose m : ℝ) * (Nat.factorial m : ℝ) =
      (2 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) := by
    exact_mod_cast choose_two_mul_mul_factorial m
  have hpow2 : 2 * (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hpow4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  rw [div_eq_div_iff (mul_ne_zero hm0 hdf) (by positivity)]
  calc
    (2 : ℝ) ^ (m - 1) * (Nat.factorial m : ℝ) * (2 * (m : ℝ) * ((2 * m).choose m : ℝ))
      = (2 * (2 : ℝ) ^ (m - 1)) * (m : ℝ) * (((2 * m).choose m : ℝ) * (Nat.factorial m : ℝ)) := by
          ring
    _ = (2 : ℝ) ^ m * (m : ℝ) * ((2 : ℝ) ^ m * ((2 * m - 1)‼ : ℝ)) := by
          rw [hpow2, hcast]
    _ = (4 : ℝ) ^ m * ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) := by
          linear_combination ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) * hpow4

/-- Normalized total count identity
$\frac{\mathrm{TC}_{m,1}}{m (2m - 1)!!} = 1 - \frac{4^m}{2m \binom{2m}{m}}$ for `1 ≤ m`. -/
theorem tcCount_div_mul_doubleFactorial_eq {m : ℕ} (hm : 1 ≤ m) :
    (tcCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) =
      1 - (4 : ℝ) ^ m / (2 * (m : ℝ) * ((2 * m).choose m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdf : ((2 * m - 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * m - 1)).ne'
  have hden : (m : ℝ) * ((2 * m - 1)‼ : ℝ) ≠ 0 := mul_ne_zero hm0 hdf
  have htc : (tcCount m : ℝ) =
      (m : ℝ) * ((2 * m - 1)‼ : ℝ) - (2 : ℝ) ^ (m - 1) * (Nat.factorial m : ℝ) := by
    rw [tcCount_eq hm, Nat.cast_sub (two_pow_mul_factorial_le_mul_doubleFactorial hm)]
    push_cast; rfl
  rw [htc, sub_div, div_self hden, two_pow_mul_factorial_div_mul_doubleFactorial_eq hm]

/-- Normalized trident count identity
$\frac{\mathrm{TR}_{m,1}}{m (2m - 1)!!} = \frac{(m - 1)(m - 2)}{2(2m - 1)(2m - 3)}$ for
`3 ≤ m`. -/
theorem trCount_div_mul_doubleFactorial_eq {m : ℕ} (hm : 3 ≤ m) :
    (trCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) =
      ((m : ℝ) - 1) * ((m : ℝ) - 2) / (2 * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 3)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : 2 * (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm3 : 2 * (m : ℝ) - 3 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hdf5 : ((2 * m - 5)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * m - 5)).ne'
  have hdf1 : ((2 * m - 1)‼ : ℝ) =
      (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 3) * ((2 * m - 5)‼ : ℝ) := by
    have hnat : (2 * m - 1)‼ = (2 * m - 1) * (2 * m - 3) * (2 * m - 5)‼ := by
      have h1 : 2 * m - 1 = (2 * m - 3) + 2 := by omega
      have h2 : 2 * m - 3 = (2 * m - 5) + 2 := by omega
      calc
        (2 * m - 1)‼ = ((2 * m - 3) + 2)‼ := by rw [h1]
        _ = (2 * m - 1) * (2 * m - 3)‼ := by rw [Nat.doubleFactorial_add_two, ← h1]
        _ = (2 * m - 1) * ((2 * m - 5) + 2)‼ := by rw [h2]
        _ = (2 * m - 1) * (2 * m - 3) * (2 * m - 5)‼ := by
              rw [Nat.doubleFactorial_add_two, ← h2, mul_assoc]
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    have hsub1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub3 : ((2 * m - 3 : ℕ) : ℝ) = 2 * (m : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simpa [Nat.cast_mul, hsub1, hsub3] using hcast
  have htr : (trCount m : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 2 * ((2 * m - 5)‼ : ℝ) := by
    have h6 := congrArg (Nat.cast (R := ℝ)) (six_mul_choose_three m)
    have htr' := congrArg (Nat.cast (R := ℝ)) (trCount_eq hm)
    have hsub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [Nat.cast_mul, hsub1, hsub2] at h6
    rw [Nat.cast_mul, Nat.cast_mul] at htr'
    push_cast at h6 htr'
    linear_combination htr' + ((2 * m - 5)‼ : ℝ) / 2 * h6
  rw [htr, hdf1]
  field_simp

/-- Elementary inequality $16^m \le 4 m \binom{2m}{m}^2$ for `1 ≤ m`. -/
theorem sixteen_pow_le_four_mul_choose_sq {m : ℕ} (hm : 1 ≤ m) :
    16 ^ m ≤ 4 * m * ((2 * m).choose m) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => decide
  | succ j ih =>
    have ih' := ih (by omega)
    set s := j + 1
    have hcb : (s + 1) * (2 * (s + 1)).choose (s + 1) =
        2 * (2 * s + 1) * (2 * s).choose s := by
      have h := Nat.succ_mul_centralBinom_succ s
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
      linarith
    have hsq : (s + 1) * (4 * (s + 1) * ((2 * (s + 1)).choose (s + 1)) ^ 2) =
        16 * (2 * s + 1) ^ 2 * ((2 * s).choose s) ^ 2 := by
      calc
        (s + 1) * (4 * (s + 1) * ((2 * (s + 1)).choose (s + 1)) ^ 2)
          = 4 * ((s + 1) * (2 * (s + 1)).choose (s + 1)) ^ 2 := by ring
        _ = 4 * (2 * (2 * s + 1) * (2 * s).choose s) ^ 2 := by rw [hcb]
        _ = 16 * (2 * s + 1) ^ 2 * ((2 * s).choose s) ^ 2 := by ring
    have hpoly : 4 * s * (s + 1) ≤ (2 * s + 1) ^ 2 := by nlinarith
    have hge : (s + 1) * 16 ^ (s + 1) ≤
        (s + 1) * (4 * (s + 1) * ((2 * (s + 1)).choose (s + 1)) ^ 2) := by
      rw [hsq]
      calc
        (s + 1) * 16 ^ (s + 1) = 16 * (s + 1) * 16 ^ s := by rw [pow_succ']; ring
        _ ≤ 16 * (s + 1) * (4 * s * ((2 * s).choose s) ^ 2) :=
              Nat.mul_le_mul_left (16 * (s + 1)) ih'
        _ = 16 * (4 * s * (s + 1)) * ((2 * s).choose s) ^ 2 := by ring
        _ ≤ 16 * (2 * s + 1) ^ 2 * ((2 * s).choose s) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hpoly)
    exact Nat.le_of_mul_le_mul_left hge (Nat.succ_pos s)

private lemma zero_le_four_pow_div_two_mul_choose (m : ℕ) :
    0 ≤ (4 : ℝ) ^ m / (2 * (m : ℝ) * ((2 * m).choose m : ℝ)) := by positivity

/-- Explicit bound $\frac{4^m}{2m \binom{2m}{m}} \le m^{-1/2}$ for `1 ≤ m`. -/
theorem four_pow_div_two_mul_choose_le {m : ℕ} (hm : 1 ≤ m) :
    (4 : ℝ) ^ m / (2 * (m : ℝ) * ((2 * m).choose m : ℝ)) ≤ 1 / Real.sqrt m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hch_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsq : ((4 : ℝ) ^ m) ^ 2 ≤ (2 * Real.sqrt m * ((2 * m).choose m : ℝ)) ^ 2 := by
    have h16 : (16 : ℝ) ^ m ≤ 4 * (m : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
      exact_mod_cast sixteen_pow_le_four_mul_choose_sq hm
    have h4sq : ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrhs : (2 * Real.sqrt m * ((2 * m).choose m : ℝ)) ^ 2 =
        4 * (m : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
      calc
        (2 * Real.sqrt m * ((2 * m).choose m : ℝ)) ^ 2
          = 4 * (Real.sqrt m) ^ 2 * ((2 * m).choose m : ℝ) ^ 2 := by ring
        _ = 4 * (m : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
              rw [Real.sq_sqrt hm_pos.le]
    rw [h4sq, hrhs]; exact h16
  have hle : (4 : ℝ) ^ m ≤ 2 * Real.sqrt m * ((2 * m).choose m : ℝ) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
  rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
  calc
    (4 : ℝ) ^ m * Real.sqrt m
      ≤ (2 * Real.sqrt m * ((2 * m).choose m : ℝ)) * Real.sqrt m :=
          mul_le_mul_of_nonneg_right hle hsqrt_pos.le
    _ = 2 * (Real.sqrt m) ^ 2 * ((2 * m).choose m : ℝ) := by ring
    _ = 1 * (2 * (m : ℝ) * ((2 * m).choose m : ℝ)) := by
          rw [Real.sq_sqrt hm_pos.le]; ring

private lemma one_div_sqrt_eq_rpow (m : ℕ) :
    1 / Real.sqrt m = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow, inv_eq_one_div]

/-- Asymptotic estimate $\frac{2^{m-1} m!}{m (2m - 1)!!} = O(m^{-1/2})$ as $m \to \infty$. -/
theorem two_pow_mul_factorial_div_isBigO :
    (fun m : ℕ ↦ (2 : ℝ) ^ (m - 1) * (Nat.factorial m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)))
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
  rw [two_pow_mul_factorial_div_mul_doubleFactorial_eq hm, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_four_pow_div_two_mul_choose m), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _), one_mul, ← one_div_sqrt_eq_rpow]
  exact four_pow_div_two_mul_choose_le hm

/-- Explicit error bound $\left|\frac{\mathrm{TC}_{m,1}}{m (2m - 1)!!} - 1\right| \le m^{-1/2}$
for `1 ≤ m`. -/
theorem abs_tcCount_div_sub_one_le {m : ℕ} (hm : 1 ≤ m) :
    |(tcCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) - 1| ≤ 1 / Real.sqrt m := by
  rw [tcCount_div_mul_doubleFactorial_eq hm,
    show 1 - (4 : ℝ) ^ m / (2 * (m : ℝ) * ((2 * m).choose m : ℝ)) - 1 =
      -((4 : ℝ) ^ m / (2 * (m : ℝ) * ((2 * m).choose m : ℝ))) by ring,
    abs_neg, abs_of_nonneg (zero_le_four_pow_div_two_mul_choose m)]
  exact four_pow_div_two_mul_choose_le hm

/-- Asymptotic estimate $\frac{\mathrm{TC}_{m,1}}{m (2m - 1)!!} - 1 = O(m^{-1/2})$ as
$m \to \infty$. -/
theorem tcCount_div_sub_one_isBigO :
    (fun m : ℕ ↦ (tcCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) - 1)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _), one_mul, ← one_div_sqrt_eq_rpow]
  exact abs_tcCount_div_sub_one_le hm

private lemma tendsto_const_div_sqrt_atTop_nhds_zero (C : ℝ) :
    Tendsto (fun m : ℕ ↦ C / Real.sqrt m) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Limit $\lim_{m \to \infty} \frac{\mathrm{TC}_{m,1}}{m (2m - 1)!!} = 1$. -/
theorem tendsto_tcCount_div_mul_doubleFactorial :
    Tendsto (fun m : ℕ ↦ (tcCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ))) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩) (tendsto_const_div_sqrt_atTop_nhds_zero 1)
  rw [Real.dist_eq]
  exact abs_tcCount_div_sub_one_le hm

/-- Explicit error bound $\left|\frac{\mathrm{TR}_{m,1}}{m (2m - 1)!!} - \frac{1}{8}\right| \le
\frac{1}{2m}$ for `3 ≤ m`. -/
theorem abs_trCount_div_sub_one_div_eight_le {m : ℕ} (hm : 3 ≤ m) :
    |(trCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) - 1 / 8| ≤ 1 / (2 * (m : ℝ)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_pos : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hm3_pos : 0 < 2 * (m : ℝ) - 3 := by linarith
  have hdiff : (trCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) - 1 / 8 =
      -((4 * (m : ℝ) - 5) / (8 * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 3))) := by
    rw [trCount_div_mul_doubleFactorial_eq hm, div_sub_div _ _ (by positivity) (by norm_num),
      ← neg_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hnum_nonneg : 0 ≤ 4 * (m : ℝ) - 5 := by linarith
  have hden_pos : 0 < 8 * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 3) := by positivity
  have hden_ge : 8 * (m : ℝ) * (m : ℝ) ≤ 8 * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 3) := by
    have h1 : (m : ℝ) ≤ 2 * (m : ℝ) - 1 := by linarith
    have h2 : (m : ℝ) ≤ 2 * (m : ℝ) - 3 := by linarith
    nlinarith
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
  calc
    (4 * (m : ℝ) - 5) / (8 * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 3))
      ≤ (4 * (m : ℝ)) / (8 * (m : ℝ) * (m : ℝ)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
    _ = 1 / (2 * (m : ℝ)) := by field_simp; norm_num

/-- Asymptotic estimate $\frac{\mathrm{TR}_{m,1}}{m (2m - 1)!!} - \frac{1}{8} = O(m^{-1})$ as
$m \to \infty$. -/
theorem trCount_div_sub_one_div_eight_isBigO :
    (fun m : ℕ ↦ (trCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) - 1 / 8)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1 / 2, eventually_atTop.mpr ⟨3, fun m hm ↦ ?_⟩⟩
  rw [Real.norm_eq_abs]
  conv_rhs =>
    rw [Real.norm_eq_abs, Real.rpow_neg_one, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  calc
    |(trCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) - 1 / 8|
      ≤ 1 / (2 * (m : ℝ)) := abs_trCount_div_sub_one_div_eight_le hm
    _ = 1 / 2 * (m : ℝ)⁻¹ := by ring

/-- Limit $\lim_{m \to \infty} \frac{\mathrm{TR}_{m,1}}{m (2m - 1)!!} = \frac{1}{8}$. -/
theorem tendsto_trCount_div_mul_doubleFactorial :
    Tendsto (fun m : ℕ ↦ (trCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ))) atTop (𝓝 (1 / 8)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_atTop.mpr ⟨3, fun m hm ↦ ?_⟩)
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
  rw [Real.dist_eq]
  exact (abs_trCount_div_sub_one_div_eight_le hm).trans_eq (by ring)

private lemma one_div_three_le_tcCount_div {m : ℕ} (hm : 3 ≤ m) :
    (1 : ℝ) / 3 ≤ (tcCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (3 / 2 : ℝ) ^ 2 ≤ m := by linarith
  have hsqrt : 3 / 2 ≤ Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hinv : 1 / Real.sqrt m ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hbd := (abs_le.mp (abs_tcCount_div_sub_one_le (by omega : 1 ≤ m))).1
  linarith

/-- Explicit error bound
$\left|\frac{\mathrm{TR}_{m,1}}{\mathrm{TC}_{m,1}} - \frac{1}{8}\right| \le 2 m^{-1/2}$
for `3 ≤ m`. -/
theorem abs_trCount_div_tcCount_sub_one_div_eight_le {m : ℕ} (hm : 3 ≤ m) :
    |(trCount m : ℝ) / (tcCount m : ℝ) - 1 / 8| ≤ 2 / Real.sqrt m := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hdf_pos : 0 < ((2 * m - 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos (2 * m - 1))
  have hden_pos : 0 < (m : ℝ) * ((2 * m - 1)‼ : ℝ) := mul_pos hm_pos hdf_pos
  have htc_pos : (0 : ℝ) < tcCount m := Nat.cast_pos.mpr (tcCount_pos (by omega))
  set y := (tcCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ))
  set x := (trCount m : ℝ) / ((m : ℝ) * ((2 * m - 1)‼ : ℝ))
  have hy_ge : (1 : ℝ) / 3 ≤ y := one_div_three_le_tcCount_div hm
  have hy_pos : 0 < y := by linarith
  have hratio : (trCount m : ℝ) / (tcCount m : ℝ) - 1 / 8 =
      ((x - 1 / 8) + (1 / 8) * (1 - y)) / y := by
    dsimp only [x, y]
    field_simp; ring
  have hsqrt_le_m : Real.sqrt m ≤ m := by
    have h1 : (1 : ℝ) ≤ m := by linarith
    have hsq : m ≤ (m : ℝ) ^ 2 := by nlinarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hm_pos.le] at h
  have hinv_m : 1 / (2 * (m : ℝ)) ≤ 1 / (2 * Real.sqrt m) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have htr_bd := abs_trCount_div_sub_one_div_eight_le hm
  have htc_bd : |1 - y| ≤ 1 / Real.sqrt m := by
    simpa [y, abs_sub_comm] using abs_tcCount_div_sub_one_le (by omega : 1 ≤ m)
  rw [hratio, abs_div, abs_of_pos hy_pos]
  calc
    |(x - 1 / 8) + 1 / 8 * (1 - y)| / y
      ≤ (|x - 1 / 8| + |1 / 8 * (1 - y)|) / y :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hy_pos.le
    _ = (|x - 1 / 8| + (1 / 8) * |1 - y|) / y := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    _ ≤ (1 / (2 * Real.sqrt m) + (1 / 8) * (1 / Real.sqrt m)) / (1 / 3) :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) hy_ge
    _ = (15 / 8) / Real.sqrt m := by ring
    _ ≤ 2 / Real.sqrt m := div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le

/-- Asymptotic proportion $\frac{\mathrm{TR}_{m,1}}{\mathrm{TC}_{m,1}} = \frac{1}{8} +
O(m^{-1/2})$ as $m \to \infty$. -/
theorem trCount_div_tcCount_sub_one_div_eight_isBigO :
    (fun m : ℕ ↦ (trCount m : ℝ) / (tcCount m : ℝ) - 1 / 8)
      =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine isBigO_iff.mpr ⟨2, eventually_atTop.mpr ⟨3, fun m hm ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _), ← one_div_sqrt_eq_rpow]
  calc
    |(trCount m : ℝ) / (tcCount m : ℝ) - 1 / 8| ≤ 2 / Real.sqrt m :=
      abs_trCount_div_tcCount_sub_one_div_eight_le hm
    _ = 2 * (1 / Real.sqrt m) := by ring

/-- Limiting proportion $\lim_{m \to \infty} \frac{\mathrm{TR}_{m,1}}{\mathrm{TC}_{m,1}} =
\frac{1}{8}$ (`cor:network-count`). -/
theorem tendsto_trCount_div_tcCount :
    Tendsto (fun m : ℕ ↦ (trCount m : ℝ) / (tcCount m : ℝ)) atTop (𝓝 (1 / 8)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_atTop.mpr ⟨3, fun m hm ↦ ?_⟩) (tendsto_const_div_sqrt_atTop_nhds_zero 2)
  rw [Real.dist_eq]
  exact abs_trCount_div_tcCount_sub_one_div_eight_le hm

/-- **Corollary** (`cor:network-count`): for `m ≥ 3`, $\mathrm{TR}_{m,1} = 3\binom{m}{3}(2m-5)!!$,
and $\mathrm{TR}_{m,1} / \mathrm{TC}_{m,1} \to 1/8$ as $m \to \infty$. -/
theorem network_count :
    (∀ m : ℕ, 3 ≤ m → trCount m = 3 * m.choose 3 * (2 * m - 5)‼) ∧
    Tendsto (fun m : ℕ ↦ (trCount m : ℝ) / (tcCount m : ℝ)) atTop (𝓝 (1 / 8)) :=
  ⟨fun _ hm ↦ trCount_eq hm, tendsto_trCount_div_tcCount⟩

end Papers.arxiv_2609_28892
