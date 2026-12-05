module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00916.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Violation Padding for the Generalized Damascus Inequality

This module formalizes the negative classification results of Sections 3–4 of
`arXiv:2601.00916v4`:
- Theorem 3.1 (`\label{m=3n>=4}`, Section 3): for `m = 3` and every `n ≥ 4`, there exists
  `(x, y, z) ∈ H_3` with `S_n^3(x, y, z) > 0` (`(31/20, 43/100, 2000/1333)` for `n = 4` and
  `(1/2, 3/2, 4/3)` for `n ≥ 5`).
- Theorem 4.1 (`\label{counterexample}`, Section 4): for `(m ≥ 4 ∧ n ≥ 2)` or `(m ≥ 6 ∧ n ≥ 1)`,
  the tuple `(2, ..., 2, 1/2^{m-1}) ∈ H_m` satisfies `S_n^m > 0`.
- Remark 4.2 (`\label{rmk1}`, Section 4): appending coordinates equal to `1` preserves membership in
  `H_m` and leaves `S_n^m` invariant, propagating violations from `(m, n)` to `(m + k, n)`.

## Main declarations

- `Papers.«arxiv-2601.00916».exists_violation_three_of_four_le`
- `Papers.«arxiv-2601.00916».exists_violation_of_four_le_two_le_or_six_le`
- `Papers.«arxiv-2601.00916».violationSet_snoc_one`
-/

public section

namespace Papers.arxiv_2601_00916

/-! ### Counterexamples for `m = 3, n ≥ 4` (Theorem `\label{m=3n>=4}`) -/

private lemma growth_bound_triple_five_le {n : ℕ} (hn : 5 ≤ n) :
    24 * (18 : ℝ) ^ n + 20 * (16 : ℝ) ^ n < 10 * (24 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h18 : (18 : ℝ) ^ (k + 1) = 18 * (18 : ℝ) ^ k := by ring
    have h16 : (16 : ℝ) ^ (k + 1) = 16 * (16 : ℝ) ^ k := by ring
    have h24 : (24 : ℝ) ^ (k + 1) = 24 * (24 : ℝ) ^ k := by ring
    rw [h18, h16, h24]
    have h16_nonneg : 0 ≤ (16 : ℝ) ^ k := by positivity
    have h24_nonneg : 0 ≤ (24 : ℝ) ^ k := by positivity
    nlinarith

/-- For every `n ≥ 5`, the triple `(1/2, 3/2, 4/3)` lies in `I_n^3`. -/
theorem vec3_half_three_halves_four_thirds_mem_violationSet {n : ℕ} (hn : 5 ≤ n) :
    vec3 (1 / 2) (3 / 2) (4 / 3) ∈ violationSet 3 n := by
  rw [mem_violationSet_iff, vec3_mem_constraintHypersurface_iff, damascusSum_vec3]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  simp only [damascusTerm_def]
  have hd1 : 0 < (1 / 2 : ℝ) ^ (n + 1) + 1 := by positivity
  have hd2 : 0 < (3 / 2 : ℝ) ^ (n + 1) + 1 := by positivity
  have hd3 : 0 < (4 / 3 : ℝ) ^ (n + 1) + 1 := by positivity
  have h1 : ((1 / 2 : ℝ) ^ n - 1) / ((1 / 2 : ℝ) ^ (n + 1) + 1) =
      (2 - 2 * (2 : ℝ) ^ n) / (1 + (2 : ℝ) ^ (n + 1)) := by
    have hpow1 : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := one_div_pow 2 n
    have hpow2 : (1 / 2 : ℝ) ^ (n + 1) = 1 / (2 : ℝ) ^ (n + 1) := one_div_pow 2 (n + 1)
    rw [hpow1, hpow2]
    have hp : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [hp]
    field_simp [h2n]
  have h2 : ((3 / 2 : ℝ) ^ n - 1) / ((3 / 2 : ℝ) ^ (n + 1) + 1) =
      (2 * (3 : ℝ) ^ n - 2 * (2 : ℝ) ^ n) / ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1)) := by
    rw [div_pow, div_pow]
    have hp2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    have hp3 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by ring
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [hp2, hp3]
    field_simp [h2n]
  have h3 : ((4 / 3 : ℝ) ^ n - 1) / ((4 / 3 : ℝ) ^ (n + 1) + 1) =
      (3 * (4 : ℝ) ^ n - 3 * (3 : ℝ) ^ n) / ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1)) := by
    rw [div_pow, div_pow]
    have hp3 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by ring
    have hp4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
    have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [hp3, hp4]
    field_simp [h3n]
  rw [h1, h2, h3]
  have hq1 : 0 < 1 + (2 : ℝ) ^ (n + 1) := by positivity
  have hq2 : 0 < (3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) := by positivity
  have hq3 : 0 < (4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1) := by positivity
  have hnum_id :
      (2 - 2 * (2 : ℝ) ^ n) * ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1)) *
          ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1)) +
        (2 * (3 : ℝ) ^ n - 2 * (2 : ℝ) ^ n) * (1 + (2 : ℝ) ^ (n + 1)) *
          ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1)) +
        (3 * (4 : ℝ) ^ n - 3 * (3 : ℝ) ^ n) * (1 + (2 : ℝ) ^ (n + 1)) *
          ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1)) =
      14 * (8 : ℝ) ^ n - 20 * (16 : ℝ) ^ n + 5 * (12 : ℝ) ^ n +
        10 * (24 : ℝ) ^ n + 15 * (9 : ℝ) ^ n - 24 * (18 : ℝ) ^ n := by
    have hp2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    have hp3 : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by ring
    have hp4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
    have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h8 : (8 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h16 : (16 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 4 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h9 : (9 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h12 : (12 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 * (3 : ℝ) ^ n := by
      rw [← h4, ← mul_pow]; norm_num
    have h18 : (18 : ℝ) ^ n = (2 : ℝ) ^ n * ((3 : ℝ) ^ n) ^ 2 := by
      rw [← h9, ← mul_pow]; norm_num
    have h24 : (24 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 3 * (3 : ℝ) ^ n := by
      rw [← h8, ← mul_pow]; norm_num
    rw [hp2, hp3, hp4, h4, h8, h16, h9, h12, h18, h24]
    ring
  have hnum_pos :
      0 < (2 - 2 * (2 : ℝ) ^ n) * ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1)) *
            ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1)) +
          (2 * (3 : ℝ) ^ n - 2 * (2 : ℝ) ^ n) * (1 + (2 : ℝ) ^ (n + 1)) *
            ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1)) +
          (3 * (4 : ℝ) ^ n - 3 * (3 : ℝ) ^ n) * (1 + (2 : ℝ) ^ (n + 1)) *
            ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1)) := by
    rw [hnum_id]
    have hgrowth := growth_bound_triple_five_le hn
    have h8 : 0 < (8 : ℝ) ^ n := by positivity
    have h12 : 0 < (12 : ℝ) ^ n := by positivity
    have h9 : 0 < (9 : ℝ) ^ n := by positivity
    linarith
  have hcomb :
      (2 - 2 * (2 : ℝ) ^ n) / (1 + (2 : ℝ) ^ (n + 1)) +
        (2 * (3 : ℝ) ^ n - 2 * (2 : ℝ) ^ n) / ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1)) +
        (3 * (4 : ℝ) ^ n - 3 * (3 : ℝ) ^ n) / ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1)) =
      ((2 - 2 * (2 : ℝ) ^ n) * ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1)) *
          ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1)) +
        (2 * (3 : ℝ) ^ n - 2 * (2 : ℝ) ^ n) * (1 + (2 : ℝ) ^ (n + 1)) *
          ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1)) +
        (3 * (4 : ℝ) ^ n - 3 * (3 : ℝ) ^ n) * (1 + (2 : ℝ) ^ (n + 1)) *
          ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1))) /
        ((1 + (2 : ℝ) ^ (n + 1)) * ((3 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1)) *
          ((4 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1))) := by
    field_simp [hq1.ne', hq2.ne', hq3.ne']
  rw [hcomb]
  exact div_pos hnum_pos (by positivity)

/-- Theorem `\label{m=3n>=4}`: for every `n ≥ 4`, there exists `(x, y, z) ∈ H_3` such that
`S_n^3(x, y, z) > 0`. -/
theorem exists_violation_three_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ x ∈ constraintHypersurface 3, 0 < damascusSum 3 n x := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · refine ⟨vec3 (31 / 20) (43 / 100) (2000 / 1333), ?_, ?_⟩
    · rw [vec3_mem_constraintHypersurface_iff]
      norm_num
    · rw [damascusSum_vec3]
      simp only [damascusTerm_def]
      norm_num
  · obtain ⟨hmem, hpos⟩ := vec3_half_three_halves_four_thirds_mem_violationSet (by omega : 5 ≤ n)
    exact ⟨vec3 (1 / 2) (3 / 2) (4 / 3), hmem, hpos⟩

/-! ### Counterexamples for `m ≥ 4, n ≥ 2` and `m ≥ 6, n ≥ 1` (Theorem `\label{counterexample}`) -/

/-- Counterexample tuple `(2, ..., 2, 1 / 2^{m-1}) ∈ H_m` for `m ≥ 1`. -/
noncomputable def twoPowerCounterexample (m : ℕ) : Fin m → ℝ :=
  fun j ↦ if (j : ℕ) + 1 < m then 2 else (1 / 2 : ℝ) ^ (m - 1)

/-- For `1 ≤ m`, `twoPowerCounterexample m = (2, ..., 2, 1 / 2^{m-1})` lies in `H_m`. -/
theorem twoPowerCounterexample_mem_constraintHypersurface {m : ℕ} (hm : 1 ≤ m) :
    twoPowerCounterexample m ∈ constraintHypersurface m := by
  rw [mem_constraintHypersurface_iff]
  refine ⟨?_, ?_⟩
  · intro j
    dsimp only [twoPowerCounterexample]
    split_ifs <;> positivity
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Fin.prod_univ_castSucc]
    have hfront : ∀ i : Fin k, twoPowerCounterexample (k + 1) i.castSucc = 2 := by
      intro i
      dsimp only [twoPowerCounterexample]
      simp [i.isLt]
    have hlast : twoPowerCounterexample (k + 1) (Fin.last k) = (1 / 2 : ℝ) ^ k := by
      dsimp only [twoPowerCounterexample]
      simp
    simp only [hfront, hlast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [one_div_pow, mul_one_div_cancel (by positivity)]

/-- Explicit formula for `S_n^m(twoPowerCounterexample m)` when `1 ≤ m`. -/
theorem damascusSum_twoPowerCounterexample (m n : ℕ) (hm : 1 ≤ m) :
    damascusSum m n (twoPowerCounterexample m) =
      ((m : ℝ) - 1) * ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ (n + 1) + 1) +
        (((1 / 2 : ℝ) ^ (m - 1)) ^ n - 1) / (((1 / 2 : ℝ) ^ (m - 1)) ^ (n + 1) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [damascusSum_def, Fin.sum_univ_castSucc]
  have hfront : ∀ i : Fin k, damascusTerm n (twoPowerCounterexample (k + 1) i.castSucc) =
      ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ (n + 1) + 1) := by
    intro i
    dsimp only [twoPowerCounterexample]
    rw [damascusTerm_def]
    simp [i.isLt]
  have hlast : damascusTerm n (twoPowerCounterexample (k + 1) (Fin.last k)) =
      (((1 / 2 : ℝ) ^ k) ^ n - 1) / (((1 / 2 : ℝ) ^ k) ^ (n + 1) + 1) := by
    dsimp only [twoPowerCounterexample]
    rw [damascusTerm_def]
    simp
  simp only [hfront, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Theorem `\label{counterexample}`: if `(m ≥ 4 ∧ n ≥ 2)` or `(m ≥ 6 ∧ n ≥ 1)`, there exists
`x ∈ H_m` with `S_n^m(x) > 0`. -/
theorem exists_violation_of_four_le_two_le_or_six_le {m n : ℕ}
    (h : (4 ≤ m ∧ 2 ≤ n) ∨ (6 ≤ m ∧ 1 ≤ n)) :
    ∃ x ∈ constraintHypersurface m, 0 < damascusSum m n x := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨twoPowerCounterexample m, twoPowerCounterexample_mem_constraintHypersurface hm1, ?_⟩
  rw [damascusSum_twoPowerCounterexample m n hm1]
  set k := m - 1
  have hk_cast : (m : ℝ) - 1 = (k : ℝ) := by
    have : m = k + 1 := by omega
    rw [this]; push_cast; ring
  rw [hk_cast]
  have hp1 : ((1 / 2 : ℝ) ^ k) ^ n = 1 / ((2 : ℝ) ^ k) ^ n := by
    rw [← pow_mul, one_div_pow, ← pow_mul]
  have hp2 : ((1 / 2 : ℝ) ^ k) ^ (n + 1) = 1 / ((2 : ℝ) ^ k) ^ (n + 1) := by
    rw [← pow_mul, one_div_pow, ← pow_mul]
  rw [hp1, hp2]
  have ha : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlast_eq : (1 / ((2 : ℝ) ^ k) ^ n - 1) / (1 / ((2 : ℝ) ^ k) ^ (n + 1) + 1) =
      ((2 : ℝ) ^ k - ((2 : ℝ) ^ k) ^ (n + 1)) / (1 + ((2 : ℝ) ^ k) ^ (n + 1)) := by
    have ha_n : ((2 : ℝ) ^ k) ^ n ≠ 0 := by positivity
    have hp_succ : ((2 : ℝ) ^ k) ^ (n + 1) = ((2 : ℝ) ^ k) ^ n * (2 : ℝ) ^ k := by rw [pow_succ]
    rw [hp_succ]
    field_simp [ha_n, ha.ne']
  rw [hlast_eq]
  have hd1 : 0 < (2 : ℝ) ^ (n + 1) + 1 := by positivity
  have hd2 : 0 < 1 + ((2 : ℝ) ^ k) ^ (n + 1) := by positivity
  have hcomb :
      (k : ℝ) * ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ (n + 1) + 1) +
        ((2 : ℝ) ^ k - ((2 : ℝ) ^ k) ^ (n + 1)) / (1 + ((2 : ℝ) ^ k) ^ (n + 1)) =
      ((k : ℝ) * ((2 : ℝ) ^ n - 1) * (1 + ((2 : ℝ) ^ k) ^ (n + 1)) +
        ((2 : ℝ) ^ k - ((2 : ℝ) ^ k) ^ (n + 1)) * ((2 : ℝ) ^ (n + 1) + 1)) /
        (((2 : ℝ) ^ (n + 1) + 1) * (1 + ((2 : ℝ) ^ k) ^ (n + 1))) := by
    field_simp [hd1.ne', hd2.ne']
  rw [hcomb]
  refine div_pos ?_ (mul_pos hd1 hd2)
  set A := ((2 : ℝ) ^ k) ^ n
  set B := (2 : ℝ) ^ n
  set C := (2 : ℝ) ^ k
  have h2n1 : (2 : ℝ) ^ (n + 1) = 2 * B := by dsimp only [B]; ring
  have hA_succ : ((2 : ℝ) ^ k) ^ (n + 1) = A * C := by dsimp only [A, C]; rw [pow_succ]
  have hident :
      (k : ℝ) * (B - 1) * (1 + A * C) + (C - A * C) * (2 * B + 1) =
      (k : ℝ) * (B - 1) + A * C * (((k : ℝ) - 2) * (B - 1) - 3) + C * (2 * B + 1) := by
    ring
  rw [h2n1, hA_succ, hident]
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hk_sub : 3 ≤ ((k : ℝ) - 2) * (B - 1) := by
    rcases h with ⟨hm4, hn2⟩ | ⟨hm6, hn1⟩
    · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
      have hB4 : (4 : ℝ) ≤ B := by
        dsimp only [B]
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
      nlinarith
    · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 5 ≤ k)
      have hB2 : (2 : ℝ) ≤ B := by
        dsimp only [B]
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
      nlinarith
  have hB_gt1 : 1 < B := by
    have hn1 : 1 ≤ n := by omega
    dsimp only [B]
    calc
      (1 : ℝ) < 2 := by norm_num
      _ = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
  have h1 : 0 < (k : ℝ) * (B - 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact mul_pos hk_pos (by linarith)
  have h2 : 0 ≤ A * C * (((k : ℝ) - 2) * (B - 1) - 3) :=
    mul_nonneg (mul_nonneg hA_pos.le hC_pos.le) (by linarith)
  have h3 : 0 < C * (2 * B + 1) := by positivity
  linarith

/-! ### Propagation of violations by padding coordinates equal to `1` (Remark `\label{rmk1}`) -/

/-- Remark `\label{rmk1}`: appending a coordinate equal to `1` preserves `constraintHypersurface`
and leaves `damascusSum` unchanged, so `x ∈ I_n^m` implies `Fin.snoc x 1 ∈ I_n^{m+1}`. -/
theorem violationSet_snoc_one {m n : ℕ} {x : Fin m → ℝ} (hx : x ∈ violationSet m n) :
    Fin.snoc x 1 ∈ violationSet (m + 1) n := by
  rw [mem_violationSet_iff] at hx ⊢
  obtain ⟨⟨hpos, hprod⟩, hsum⟩ := hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp [hpos i]
  · rw [Fin.prod_univ_castSucc]
    simp [hprod]
  · rw [damascusSum_def, Fin.sum_univ_castSucc]
    simp [← damascusSum_def, hsum]

end Papers.arxiv_2601_00916
