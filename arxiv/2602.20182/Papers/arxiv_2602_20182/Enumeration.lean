module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoro Okubo, Yuzuri Kashiwagi, Nobumitsu
   Niida, "Recursive Patterns in the Chocolate Game", arXiv:2602.20182,
   https://arxiv.org/abs/2602.20182. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20182.Recurrence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Closed-Form Enumeration of P-Positions in the Square Chocolate Game

This module formalizes Theorems 4.2 and 4.3 in Section 4 (*Enumeration of P-Positions*) of Tomoro
Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the Chocolate Game"*
(`arXiv:2602.20182`), proved in Lean under standard Lean axioms.

## Mathematical Overview

1. **2-Adic Fiber Decomposition and Odd-Index Sum (`sum_pCount_odd`)**:
   - Grouping integers `1 ≤ m ≤ 2 ^ k - 1` by `twoVal m = r` (`0 ≤ r < k`) partitions
     `Finset.Icc 1 (2 ^ k - 1)` into fibers `m = 2 ^ r * (2 * j - 1)` of size `2 ^ (k - 1 - r)`.
   - Strong induction on `k` gives the odd-index sum
     `∑ m ∈ Finset.Icc 1 (2 ^ (n - 1)), pCount (2 * m - 1) = 6 ^ (n - 1)` for `0 < n`.

2. **Prefix and Total Sums (`sum_pCount_sub_one`, `sum_pCount`, `sum_pCount_real`)**:
   - Strict prefix sum:
     `∑ m ∈ Finset.Icc 1 (2 ^ n - 1), pCount m = 2 ^ (n - 1) * (3 ^ n - 2 ^ n)`.
   - Total sum:
     `∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = (4 ^ n + 6 ^ n) / 2`.

## Main declarations

- `Papers.arxiv_2602_20182.card_filter_twoVal_eq`,
  `Papers.arxiv_2602_20182.sum_pCount_sub_one_eq_sum_twoVal`,
  `Papers.arxiv_2602_20182.sum_pCount_odd`
- `Papers.arxiv_2602_20182.sum_pCount_sub_one`,
  `Papers.arxiv_2602_20182.two_mul_sum_pCount`,
  `Papers.arxiv_2602_20182.sum_pCount`,
  `Papers.arxiv_2602_20182.sum_pCount_real`
- `Papers.arxiv_2602_20182.enumeration_nonvacuity_witness`

## Source correspondence

- `main.tex` (Section 4, lines 429–484):
  - Theorem 4.2 (`\label{thm:odd-sum}`, lines 429–466): `card_filter_twoVal_eq`,
    `sum_pCount_sub_one_eq_sum_twoVal`, `sum_pCount_odd`.
  - Theorem 4.3 (`\label{thm:total-sum}`, lines 468–484): `sum_pCount_sub_one`,
    `two_mul_sum_pCount`, `sum_pCount`, `sum_pCount_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

open Function Set

/-! ### 1. 2-Adic Valuation Fiber Decomposition and Odd-Index Sum -/

section OddSum

private lemma two_pow_mul_odd_mem_Icc {k r j : ℕ} (hr : r < k) (hj1 : 1 ≤ j)
    (hjub : j ≤ 2 ^ (k - 1 - r)) :
    2 ^ r * (2 * j - 1) ∈ Finset.Icc 1 (2 ^ k - 1) := by
  rw [Finset.mem_Icc]
  have hlo : 1 ≤ 2 ^ r * (2 * j - 1) := Nat.mul_pos (by positivity) (by omega)
  have h2j : 2 * j ≤ 2 ^ (k - r) := by
    have hexp : k - r = (k - 1 - r) + 1 := by omega
    rw [hexp, pow_succ']
    exact Nat.mul_le_mul_left 2 hjub
  have hmul : 2 ^ r * (2 * j - 1) + 2 ^ r ≤ 2 ^ k := by
    calc
      2 ^ r * (2 * j - 1) + 2 ^ r = 2 ^ r * (2 * j - 1 + 1) := by ring
      _ = 2 ^ r * (2 * j) := by rw [Nat.sub_add_cancel (by omega)]
      _ ≤ 2 ^ r * 2 ^ (k - r) := Nat.mul_le_mul_left (2 ^ r) h2j
      _ = 2 ^ (r + (k - r)) := (pow_add 2 r (k - r)).symm
      _ = 2 ^ k := by rw [Nat.add_sub_cancel' hr.le]
  have hpow_r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  exact ⟨hlo, by omega⟩

private lemma exists_twoVal_odd_factor {k m : ℕ} (hm : m ∈ Finset.Icc 1 (2 ^ k - 1)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ^ (k - 1 - twoVal m) ∧ twoVal m < k ∧
      m = 2 ^ twoVal m * (2 * j - 1) := by
  rw [Finset.mem_Icc] at hm
  have hm_pos : 0 < m := by omega
  have hpow_k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm_lt : m < 2 ^ k := by omega
  set r := twoVal m
  obtain ⟨q, hq⟩ := pow_twoVal_dvd m
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp at hq; omega
    · exact hq_pos
  have hq_odd : ¬ 2 ∣ q := by
    rintro ⟨t, rfl⟩
    apply not_pow_succ_twoVal_dvd hm_pos
    refine ⟨t, ?_⟩
    conv_lhs => rw [hq]
    rw [pow_succ']
    ring
  set j := (q + 1) / 2
  have hj1 : 1 ≤ j := by omega
  have hqj : q = 2 * j - 1 := by omega
  rw [hqj] at hq
  have hrk : r < k := by
    have hle : 2 ^ r ≤ m := by
      rw [hq]
      exact Nat.le_mul_of_pos_right (2 ^ r) (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hle hm_lt)
  have hjub : j ≤ 2 ^ (k - 1 - r) := by
    have hk_eq : 2 ^ k = 2 ^ r * (2 * 2 ^ (k - 1 - r)) := by
      have hexp : k = r + (1 + (k - 1 - r)) := by omega
      conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
    have hlt : 2 ^ r * (2 * j - 1) < 2 ^ r * (2 * 2 ^ (k - 1 - r)) := by
      rw [← hq, ← hk_eq]
      exact hm_lt
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  exact ⟨j, hj1, hjub, hrk, hq⟩

/-- For `r < k`, the number of integers `x ∈ {1, ..., 2 ^ k - 1}` with 2-adic valuation
`twoVal x = r` equals `2 ^ (k - 1 - r)`. -/
theorem card_filter_twoVal_eq (k r : ℕ) (hr : r < k) :
    ((Finset.Icc 1 (2 ^ k - 1)).filter fun x ↦ twoVal x = r).card = 2 ^ (k - 1 - r) := by
  have hbij : (Finset.Icc 1 (2 ^ (k - 1 - r))).card =
      ((Finset.Icc 1 (2 ^ k - 1)).filter fun x ↦ twoVal x = r).card := by
    refine Finset.card_bij (fun j _ ↦ 2 ^ r * (2 * j - 1)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter]
      refine ⟨two_pow_mul_odd_mem_Icc hr hj.1 hj.2, ?_⟩
      rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, twoVal_two_pow_mul r (by omega),
        twoVal_two_mul_add_one, add_zero]
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Icc] at hj₁ hj₂
      have hmul := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r) heq
      omega
    · intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨j, hj1, hjub, _, hq⟩ := exists_twoVal_odd_factor hm.1
      rw [hm.2] at hjub hq
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjub⟩, hq.symm⟩
  rw [← hbij, Nat.card_Icc]
  have hpow : 1 ≤ 2 ^ (k - 1 - r) := Nat.one_le_two_pow
  omega

/-- Grouping `∑ m ∈ Finset.Icc 1 (2 ^ k - 1), pCount m` by the 2-adic valuation `twoVal m = r`
(`0 ≤ r < k`). -/
theorem sum_pCount_sub_one_eq_sum_twoVal (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 (2 ^ k - 1), pCount m =
      ∑ r ∈ Finset.range k, 4 ^ r * ∑ j ∈ Finset.Icc 1 (2 ^ (k - 1 - r)), pCount (2 * j - 1) := by
  let S := (Finset.range k).sigma fun r ↦ Finset.Icc 1 (2 ^ (k - 1 - r))
  have hsigma : ∑ x ∈ S, pCount (2 ^ x.1 * (2 * x.2 - 1)) =
      ∑ m ∈ Finset.Icc 1 (2 ^ k - 1), pCount m := by
    refine Finset.sum_bij (fun x _ ↦ 2 ^ x.1 * (2 * x.2 - 1)) ?_ ?_ ?_ ?_
    · rintro ⟨r, j⟩ hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
      exact two_pow_mul_odd_mem_Icc hx.1 hx.2.1 hx.2.2
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨r₁, j₁⟩
      rcases x₂ with ⟨r₂, j₂⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx₁ hx₂
      dsimp only at hx₁ hx₂ heq
      have hv1 : twoVal (2 ^ r₁ * (2 * j₁ - 1)) = r₁ := by
        rw [show 2 * j₁ - 1 = 2 * (j₁ - 1) + 1 by omega, twoVal_two_pow_mul r₁ (by omega),
          twoVal_two_mul_add_one, add_zero]
      have hv2 : twoVal (2 ^ r₂ * (2 * j₂ - 1)) = r₂ := by
        rw [show 2 * j₂ - 1 = 2 * (j₂ - 1) + 1 by omega, twoVal_two_pow_mul r₂ (by omega),
          twoVal_two_mul_add_one, add_zero]
      have hr : r₁ = r₂ := by rw [← hv1, ← hv2, heq]
      subst hr
      have hmul := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r₁) heq
      have hj : j₁ = j₂ := by omega
      subst hj
      rfl
    · intro m hm
      obtain ⟨j, hj1, hjub, hrk, hq⟩ := exists_twoVal_odd_factor hm
      refine ⟨⟨twoVal m, j⟩, ?_, hq.symm⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      exact ⟨hrk, hj1, hjub⟩
    · intro _ _
      rfl
  rw [← hsigma, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [pCount_two_pow_mul, ← Finset.mul_sum]

private lemma two_mul_geomSum46 (k : ℕ) :
    2 * (∑ r ∈ Finset.range k, 4 ^ r * 6 ^ (k - 1 - r)) = 6 ^ k - 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have htop : 4 ^ k * 6 ^ ((k + 1) - 1 - k) = 4 ^ k := by simp
    have hrest : ∑ r ∈ Finset.range k, 4 ^ r * 6 ^ ((k + 1) - 1 - r) =
        6 * ∑ r ∈ Finset.range k, 4 ^ r * 6 ^ (k - 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hexp : (k + 1) - 1 - r = (k - 1 - r) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [htop, hrest, mul_add, ← mul_assoc 2 6, mul_comm 2 6, mul_assoc 6 2, ih]
    have h46 : 4 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by decide) k
    calc
      6 * (6 ^ k - 4 ^ k) + 2 * 4 ^ k
        = (6 * 6 ^ k - 6 * 4 ^ k) + 2 * 4 ^ k := by rw [Nat.mul_sub_left_distrib]
      _ = 6 ^ (k + 1) - 4 ^ (k + 1) := by
          have hle : 6 * 4 ^ k ≤ 6 * 6 ^ k := Nat.mul_le_mul_left 6 h46
          rw [pow_succ' 6 k, pow_succ' 4 k]
          omega

private lemma sum_pCount_odd_eq_two_mul_add (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 (2 ^ k), pCount (2 * m - 1) =
      2 * (∑ m ∈ Finset.Icc 1 (2 ^ k - 1), pCount m) + pCount (2 ^ k) := by
  set N := 2 ^ k
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hsplit1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  have hsplitN : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotN : N ∉ Finset.Icc 1 (N - 1) := by
    simp only [Finset.mem_Icc, not_and]
    omega
  have hshift_odd : ∑ m ∈ Finset.Icc 2 N, pCount (2 * m - 1) =
      ∑ r ∈ Finset.Icc 1 (N - 1), pCount (2 * r + 1) := by
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
  have hshift_succ : ∑ r ∈ Finset.Icc 1 (N - 1), pCount (r + 1) =
      ∑ m ∈ Finset.Icc 2 N, pCount m := by
    refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      omega
    · intro r₁ _ r₂ _ heq
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  calc
    ∑ m ∈ Finset.Icc 1 N, pCount (2 * m - 1)
      = pCount 1 + ∑ m ∈ Finset.Icc 2 N, pCount (2 * m - 1) := by
          rw [hsplit1, Finset.sum_insert hnot1]
    _ = pCount 1 + ∑ r ∈ Finset.Icc 1 (N - 1), pCount (2 * r + 1) := by
          rw [hshift_odd]
    _ = pCount 1 + ∑ r ∈ Finset.Icc 1 (N - 1), (pCount r + pCount (r + 1)) := by
          simp_rw [pCount_two_mul_add_one_all]
    _ = (∑ r ∈ Finset.Icc 1 (N - 1), pCount r) +
          (pCount 1 + ∑ r ∈ Finset.Icc 1 (N - 1), pCount (r + 1)) := by
          rw [Finset.sum_add_distrib]
          ring
    _ = (∑ r ∈ Finset.Icc 1 (N - 1), pCount r) + ∑ m ∈ Finset.Icc 1 N, pCount m := by
          rw [hshift_succ, ← Finset.sum_insert hnot1, ← hsplit1]
    _ = (∑ r ∈ Finset.Icc 1 (N - 1), pCount r) +
          ((∑ r ∈ Finset.Icc 1 (N - 1), pCount r) + pCount N) := by
          rw [hsplitN, Finset.sum_insert hnotN, add_comm (pCount N)]
    _ = 2 * (∑ r ∈ Finset.Icc 1 (N - 1), pCount r) + pCount N := by
          ring

private lemma sum_pCount_odd_and_sub_one_aux (k : ℕ) :
    (∑ m ∈ Finset.Icc 1 (2 ^ k), pCount (2 * m - 1) = 6 ^ k) ∧
      (2 * ∑ m ∈ Finset.Icc 1 (2 ^ k - 1), pCount m = 6 ^ k - 4 ^ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hsub : ∑ m ∈ Finset.Icc 1 (2 ^ k - 1), pCount m =
        ∑ r ∈ Finset.range k, 4 ^ r * 6 ^ (k - 1 - r) := by
      rw [sum_pCount_sub_one_eq_sum_twoVal]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [(ih (k - 1 - r) (by omega)).1]
    have htwo : 2 * ∑ m ∈ Finset.Icc 1 (2 ^ k - 1), pCount m = 6 ^ k - 4 ^ k := by
      rw [hsub, two_mul_geomSum46]
    refine ⟨?_, htwo⟩
    rw [sum_pCount_odd_eq_two_mul_add, htwo, pCount_pow_two]
    have h46 : 4 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by decide) k
    omega

/-- **Odd-Index Sum of Square Chocolate Game P-Positions.** For any positive integer `n`,
`∑ m ∈ Finset.Icc 1 (2 ^ (n - 1)), pCount (2 * m - 1) = 6 ^ (n - 1)`. -/
theorem sum_pCount_odd {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ Finset.Icc 1 (2 ^ (n - 1)), pCount (2 * m - 1) = 6 ^ (n - 1) := by
  rcases n with _ | k
  · exact absurd hn (lt_irrefl 0)
  exact (sum_pCount_odd_and_sub_one_aux k).1

end OddSum

/-! ### 2. Total Sum of P-Positions -/

section TotalSum

/-- **Strict Prefix Sum of Square Chocolate Game P-Positions.** For any positive integer `n`,
`∑ m ∈ Finset.Icc 1 (2 ^ n - 1), pCount m = 2 ^ (n - 1) * (3 ^ n - 2 ^ n)`. -/
theorem sum_pCount_sub_one {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ Finset.Icc 1 (2 ^ n - 1), pCount m = 2 ^ (n - 1) * (3 ^ n - 2 ^ n) := by
  rcases n with _ | k
  · exact absurd hn (lt_irrefl 0)
  have htwo := (sum_pCount_odd_and_sub_one_aux (k + 1)).2
  have h6 : 2 ^ (k + 1) * 3 ^ (k + 1) = 6 ^ (k + 1) := by rw [← mul_pow]; norm_num
  have h4 : 2 ^ (k + 1) * 2 ^ (k + 1) = 4 ^ (k + 1) := by rw [← mul_pow]; norm_num
  have hrhs : 2 * (2 ^ ((k + 1) - 1) * (3 ^ (k + 1) - 2 ^ (k + 1))) =
      6 ^ (k + 1) - 4 ^ (k + 1) := by
    calc
      2 * (2 ^ ((k + 1) - 1) * (3 ^ (k + 1) - 2 ^ (k + 1)))
        = (2 * 2 ^ k) * (3 ^ (k + 1) - 2 ^ (k + 1)) := by
            rw [Nat.succ_sub_one]
            ring
      _ = 2 ^ (k + 1) * (3 ^ (k + 1) - 2 ^ (k + 1)) := by rw [← pow_succ']
      _ = 2 ^ (k + 1) * 3 ^ (k + 1) - 2 ^ (k + 1) * 2 ^ (k + 1) :=
          Nat.mul_sub_left_distrib _ _ _
      _ = 6 ^ (k + 1) - 4 ^ (k + 1) := by rw [h6, h4]
  omega

/-- **Doubled Total Sum of Square Chocolate Game P-Positions.** For any positive integer `n`,
`2 * ∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = 4 ^ n + 6 ^ n`. -/
theorem two_mul_sum_pCount {n : ℕ} (hn : 0 < n) :
    2 * ∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = 4 ^ n + 6 ^ n := by
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hsplit : Finset.Icc 1 (2 ^ n) = insert (2 ^ n) (Finset.Icc 1 (2 ^ n - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (2 ^ n : ℕ) ∉ Finset.Icc 1 (2 ^ n - 1) := by
    simp only [Finset.mem_Icc, not_and]
    omega
  rw [hsplit, Finset.sum_insert hnot, mul_add, sum_pCount_sub_one hn, pCount_pow_two]
  have h2n : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have hexp : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ']
  have h6 : 2 ^ n * 3 ^ n = 6 ^ n := by rw [← mul_pow]; norm_num
  have h4 : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  have hrhs : 2 * (2 ^ (n - 1) * (3 ^ n - 2 ^ n)) = 6 ^ n - 4 ^ n := by
    calc
      2 * (2 ^ (n - 1) * (3 ^ n - 2 ^ n)) = (2 * 2 ^ (n - 1)) * (3 ^ n - 2 ^ n) := by ring
      _ = 2 ^ n * (3 ^ n - 2 ^ n) := by rw [h2n]
      _ = 2 ^ n * 3 ^ n - 2 ^ n * 2 ^ n := Nat.mul_sub_left_distrib _ _ _
      _ = 6 ^ n - 4 ^ n := by rw [h6, h4]
  have h46 : 4 ^ n ≤ 6 ^ n := Nat.pow_le_pow_left (by decide) n
  omega

/-- **Total Sum of Square Chocolate Game P-Positions (Natural Number Form).** For any positive
integer `n`, `∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = (4 ^ n + 6 ^ n) / 2`. -/
theorem sum_pCount {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = (4 ^ n + 6 ^ n) / 2 := by
  have h := two_mul_sum_pCount hn
  omega

/-- **Total Sum of Square Chocolate Game P-Positions (Real Form).** For any positive integer `n`,
`((∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m : ℕ) : ℝ) = (4 ^ n + 6 ^ n) / 2`. -/
theorem sum_pCount_real {n : ℕ} (hn : 0 < n) :
    ((∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m : ℕ) : ℝ) = (4 ^ n + 6 ^ n) / 2 := by
  have h : (2 : ℝ) * ((∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m : ℕ) : ℝ) =
      (4 : ℝ) ^ n + (6 : ℝ) ^ n := by
    exact_mod_cast two_mul_sum_pCount hn
  linarith

end TotalSum

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness verifying `pCount` for `m ∈ {1, 2, 3, 4}`, `twoVal 12 = 2`,
`twoVal 12 = padicValNat 2 12`, `pCount 11 = 4 * pCount 3 + pCount 5`, and the odd-index and
total sum formulas at `n = 2`. -/
theorem enumeration_nonvacuity_witness :
    pCount 1 = 1 ∧
      pCount 2 = 4 ∧
      pCount 3 = 5 ∧
      pCount 4 = 16 ∧
      pCount 11 = 4 * pCount 3 + pCount 5 ∧
      twoVal 12 = 2 ∧
      twoVal 12 = padicValNat 2 12 ∧
      ∑ m ∈ Finset.Icc 1 (2 ^ (2 - 1)), pCount (2 * m - 1) = 6 ^ (2 - 1) ∧
      ∑ m ∈ Finset.Icc 1 (2 ^ 2 - 1), pCount m = 2 ^ (2 - 1) * (3 ^ 2 - 2 ^ 2) ∧
      2 * ∑ m ∈ Finset.Icc 1 (2 ^ 2), pCount m = 4 ^ 2 + 6 ^ 2 ∧
      ∑ m ∈ Finset.Icc 1 (2 ^ 2), pCount m = (4 ^ 2 + 6 ^ 2) / 2 ∧
      ((∑ m ∈ Finset.Icc 1 (2 ^ 2), pCount m : ℕ) : ℝ) = (4 ^ 2 + 6 ^ 2) / 2 := by
  have h1 : pCount 1 = 1 := pCount_one
  have h2 : pCount 2 = 4 := by
    rw [show 2 = 2 * 1 by rfl, pCount_two_mul (by omega), h1]
  have h3 : pCount 3 = 5 := by
    rw [show 3 = 2 * 1 + 1 by rfl, pCount_two_mul_add_one (by omega), h1, h2]
  have h4 : pCount 4 = 16 := by
    rw [show 4 = 2 * 2 by rfl, pCount_two_mul (by omega), h2]
  have h11 : pCount 11 = 4 * pCount 3 + pCount 5 := by
    simpa [show (2 : ℕ) ^ 3 + 3 = 11 by decide, show (2 : ℕ) ^ 3 - 3 = 5 by decide] using
      pCount_two_pow_add (p := 3) (s := 3) (by decide)
  have hv12 : twoVal 12 = 2 := by
    rw [twoVal_eq_iff (by decide)]
    decide
  refine ⟨h1, h2, h3, h4, h11, hv12, twoVal_eq_padicValNat 12, sum_pCount_odd (by decide),
    sum_pCount_sub_one (by decide), two_mul_sum_pCount (by decide), sum_pCount (by decide),
    sum_pCount_real (by decide)⟩

end Witness

end Papers.arxiv_2602_20182
