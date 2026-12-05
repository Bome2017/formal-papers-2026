module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import Papers.arxiv_2607_02085.Recurrence

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-!
# Example 5, Table 1, and Remark 6 Row-Sum Identity (Section 2)

Formalization of Example 5, Table 1, and Remark 6 of Section 2
(`SnailRaceProblem_with_author_details.tex:147-211`) in Yu Chen and Wenxiang Zhu, *A Snail Race
Problem* (`arXiv:2607.02085`), including all entries $r_2(n, k)$ and $J_n$ for $0 \le n \le 9$ and
both the counterexample and repaired identity for the line-164 typo in $r_2(5, 2)$.

## Main declarations

- `Papers.arxiv_2607_02085.table1_row0`..`table1_row9`: all entries of Table 1.
- `Papers.arxiv_2607_02085.example5_recurrence_k012`: recurrence specialization of
  `\eqref{recur1}` at $m = 2$, $n = 5$ for $k \in \{0, 1, 2\}$.
- `Papers.arxiv_2607_02085.example5_r2_5_1_expansion`: numerical expansion
  $\binom{5}{1} r_2(4, 1) + \sum_{i=2}^5 \binom{5}{i} r_2(5 - i, 0) = 311$.
- `Papers.arxiv_2607_02085.example4_five_values`: $r_2(5,0) = 120$, $r_2(5,1) = 311$,
  $r_2(5,2) = 110$.
- `Papers.arxiv_2607_02085.example4_line164_counterexample`,
  `Papers.arxiv_2607_02085.example4_line164_repaired`: disproof of the literal line-164 RHS
  ($30 \ne 110$) and sharp repaired identity.
- `Papers.arxiv_2607_02085.orderedBell_five_to_nine`,
  `Papers.arxiv_2607_02085.table1_orderedBell_all`: ordered Bell column $J_n$ of Table 1
  for $0 \le n \le 9$ ($1, 1, 3, 13, 75, 541, 4683, 47293, 545835, 7087261$).
- `Papers.arxiv_2607_02085.remark_orderedBell_eq_sum_snailRaceCount`: Remark 6 row-sum identity.

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - Example 5 (`lines 147–170`): `example5_recurrence_k012`, `example5_r2_5_1_expansion`,
    `example4_five_values`, `example4_line164_counterexample`, `example4_line164_repaired`.
  - Table 1 (`\label{table1}`, `lines 171–200`): `table1_row0`..`table1_row9`,
    `orderedBell_five_to_nine`, `table1_orderedBell_all`.
  - Remark 6 (`lines 203–211`): `remark_orderedBell_eq_sum_snailRaceCount`.

## Formalization notes

In Example 5 (`SnailRaceProblem_with_author_details.tex:164`), the displayed formula for
$r_2(5,2)$ writes $\binom{5}{1} r_2(4,2) + \sum_{i=2}^5 \binom{5}{i} r_2(5-i,2)$, which
evaluates to $30 \ne 110$ (typo for $r_2(5-i,1)$). Logged in `README.md` under
`## Formalization Notes`.
-/

public section

open Finset

namespace Papers.arxiv_2607_02085

private lemma snailRaceCount_two_succ_succ (n k : ℕ) :
    snailRaceCount 2 (n + 1) (k + 1) =
      (n + 1) * snailRaceCount 2 n (k + 1) +
        ∑ i ∈ Finset.Icc 2 (n + 1), (n + 1).choose i * snailRaceCount 2 (n + 1 - i) k := by
  rw [snailRaceCount_recurrence_succ (by omega) (by omega) k]
  simp

private lemma sum_Icc_two_eq (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 2 (m + 2), f i = ∑ j ∈ Finset.range (m + 1), f (j + 2) := by
  refine Finset.sum_bij (fun i _ ↦ i - 2) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    congr 1
    omega

/-- Values of $r_2(0, k)$ for all $k \ge 0$: $r_2(0, 0) = 1$ and $r_2(0, k) = 0$ for $k \ge 1$. -/
theorem table1_row0 :
    snailRaceCount 2 0 0 = 1 ∧ ∀ k ≥ 1, snailRaceCount 2 0 k = 0 :=
  ⟨snailRaceCount_zero_zero 2, fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩

/-- Values of $r_2(1, k)$ for all $k \ge 0$: $r_2(1, 0) = 1$ and $r_2(1, k) = 0$ for $k \ge 1$. -/
theorem table1_row1 :
    snailRaceCount 2 1 0 = 1 ∧ ∀ k ≥ 1, snailRaceCount 2 1 k = 0 :=
  ⟨by rw [snailRaceCount_two_zero]; decide, fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩

/-- Values of $r_2(2, k)$ for all $k \ge 0$: $r_2(2, 0) = 2$, $r_2(2, 1) = 1$, and $r_2(2, k) = 0$
for $k \ge 2$. -/
theorem table1_row2 :
    snailRaceCount 2 2 0 = 2 ∧ snailRaceCount 2 2 1 = 1 ∧
      ∀ k ≥ 2, snailRaceCount 2 2 k = 0 := by
  refine ⟨by rw [snailRaceCount_two_zero]; decide, ?_,
    fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩
  rw [snailRaceCount_two_succ_succ 1 0, table1_row1.2 1 le_rfl,
    Finset.Icc_self, Finset.sum_singleton, table1_row0.1]
  decide

/-- Values of $r_2(3, k)$ for all $k \ge 0$: $r_2(3, 0) = 6$, $r_2(3, 1) = 7$, and $r_2(3, k) = 0$
for $k \ge 2$. -/
theorem table1_row3 :
    snailRaceCount 2 3 0 = 6 ∧ snailRaceCount 2 3 1 = 7 ∧
      ∀ k ≥ 2, snailRaceCount 2 3 k = 0 := by
  refine ⟨by rw [snailRaceCount_two_zero]; decide, ?_,
    fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩
  rw [snailRaceCount_two_succ_succ 2 0, table1_row2.2.1, sum_Icc_two_eq 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [table1_row1.1, table1_row0.1]
  decide

/-- Values of $r_2(4, k)$ for all $k \ge 0$: $r_2(4, 0) = 24$, $r_2(4, 1) = 45$, $r_2(4, 2) = 6$,
and $r_2(4, k) = 0$ for $k \ge 3$. -/
theorem table1_row4 :
    snailRaceCount 2 4 0 = 24 ∧ snailRaceCount 2 4 1 = 45 ∧ snailRaceCount 2 4 2 = 6 ∧
      ∀ k ≥ 3, snailRaceCount 2 4 k = 0 := by
  have r41 : snailRaceCount 2 4 1 = 45 := by
    rw [snailRaceCount_two_succ_succ 3 0, table1_row3.2.1, sum_Icc_two_eq 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row2.1, table1_row1.1, table1_row0.1]
    decide
  have r42 : snailRaceCount 2 4 2 = 6 := by
    rw [snailRaceCount_two_succ_succ 3 1, table1_row3.2.2 2 le_rfl, sum_Icc_two_eq 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row2.2.1, table1_row1.2 1 le_rfl, table1_row0.2 1 le_rfl]
    decide
  exact ⟨by rw [snailRaceCount_two_zero]; decide, r41, r42,
    fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩

/-- Values of $r_2(5, k)$ for all $k \ge 0$: $r_2(5, 0) = 120$, $r_2(5, 1) = 311$,
$r_2(5, 2) = 110$, and $r_2(5, k) = 0$ for $k \ge 3$. -/
theorem table1_row5 :
    snailRaceCount 2 5 0 = 120 ∧ snailRaceCount 2 5 1 = 311 ∧ snailRaceCount 2 5 2 = 110 ∧
      ∀ k ≥ 3, snailRaceCount 2 5 k = 0 := by
  have r51 : snailRaceCount 2 5 1 = 311 := by
    rw [snailRaceCount_two_succ_succ 4 0, table1_row4.2.1, sum_Icc_two_eq 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row3.1, table1_row2.1, table1_row1.1, table1_row0.1]
    decide
  have r52 : snailRaceCount 2 5 2 = 110 := by
    rw [snailRaceCount_two_succ_succ 4 1, table1_row4.2.2.1, sum_Icc_two_eq 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row3.2.1, table1_row2.2.1, table1_row1.2 1 le_rfl, table1_row0.2 1 le_rfl]
    decide
  exact ⟨by rw [snailRaceCount_two_zero]; decide, r51, r52,
    fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩

/-- Recurrence specialization at $m = 2$, $n = 5$ for $k \in \{0, 1, 2\}$:
$$r_2(5, k) = \binom{5}{1} r_2(4, k) + \sum_{i=2}^5 \binom{5}{i} r_2(5 - i, k - 1).$$ -/
theorem example5_recurrence_k012 :
    ∀ k ∈ ({0, 1, 2} : Finset ℕ),
      snailRaceCountInt 2 5 k =
        (5 : ℕ).choose 1 * snailRaceCountInt 2 4 k +
          ∑ i ∈ Finset.Icc 2 5, (5 : ℕ).choose i * snailRaceCountInt 2 (5 - i) ((k : ℤ) - 1) := by
  intro k _
  have h := snailRaceCountInt_recurrence (m := 2) (n := 5) (by decide) (by decide) k
  simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat,
    Nat.cast_one, Int.reduceSub] at h
  exact h

/-- Explicit recurrence expansion for $r_2(5, 1) = 311$:
$r_2(5, 1) = \binom{5}{1} r_2(4, 1) + \sum_{i=2}^5 \binom{5}{i} r_2(5 - i, 0)
  = 5 \cdot 45 + 10 \cdot 6 + 10 \cdot 2 + 5 \cdot 1 + 1 \cdot 1 = 311$. -/
theorem example5_r2_5_1_expansion :
    snailRaceCount 2 5 1 =
        (5 : ℕ).choose 1 * snailRaceCount 2 4 1 +
          ∑ i ∈ Finset.Icc 2 5, (5 : ℕ).choose i * snailRaceCount 2 (5 - i) 0 ∧
      (5 : ℕ).choose 1 * snailRaceCount 2 4 1 +
          ∑ i ∈ Finset.Icc 2 5, (5 : ℕ).choose i * snailRaceCount 2 (5 - i) 0 =
        5 * 45 + 10 * 6 + 10 * 2 + 5 * 1 + 1 * 1 ∧
      5 * 45 + 10 * 6 + 10 * 2 + 5 * 1 + 1 * 1 = 311 := by
  refine ⟨by simpa using snailRaceCount_two_succ_succ 4 0, ?_, by decide⟩
  rw [sum_Icc_two_eq 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [table1_row4.2.1, table1_row3.1, table1_row2.1, table1_row1.1, table1_row0.1]
  decide

/-- Explicit evaluation of $r_2(5, 0) = 120$, $r_2(5, 1) = 311$, and $r_2(5, 2) = 110$. -/
theorem example4_five_values :
    snailRaceCount 2 5 0 = 120 ∧ snailRaceCount 2 5 1 = 311 ∧ snailRaceCount 2 5 2 = 110 :=
  ⟨table1_row5.1, table1_row5.2.1, table1_row5.2.2.1⟩

/-- Counterexample showing that $\binom{5}{1} r_2(4, 2) + \sum_{i=2}^5 \binom{5}{i} r_2(5-i, 2)$
evaluates to $30$, contradicting $r_2(5, 2) = 110$. -/
theorem example4_line164_counterexample :
    (5 : ℕ).choose 1 * snailRaceCount 2 4 2 +
        ∑ i ∈ Finset.Icc 2 5, (5 : ℕ).choose i * snailRaceCount 2 (5 - i) 2 = 30 ∧
      30 ≠ snailRaceCount 2 5 2 := by
  rw [sum_Icc_two_eq 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [table1_row4.2.2.1, table1_row3.2.2 2 le_rfl, table1_row2.2.2 2 le_rfl,
    table1_row1.2 2 (by omega), table1_row0.2 2 (by omega), table1_row5.2.2.1]
  decide

/-- Repaired recurrence expansion for $r_2(5, 2)$: replacing $r_2(5-i, 2)$ by $r_2(5-i, 1)$ in the
summation yields
$\binom{5}{1} r_2(4, 2) + \sum_{i=2}^5 \binom{5}{i} r_2(5-i, 1) = r_2(5, 2)
  = 5 \cdot 6 + 10 \cdot 7 + 10 \cdot 1 + 5 \cdot 0 + 1 \cdot 0 = 110$. -/
theorem example4_line164_repaired :
    (5 : ℕ).choose 1 * snailRaceCount 2 4 2 +
          ∑ i ∈ Finset.Icc 2 5, (5 : ℕ).choose i * snailRaceCount 2 (5 - i) 1 =
        snailRaceCount 2 5 2 ∧
      (5 : ℕ).choose 1 * snailRaceCount 2 4 2 +
          ∑ i ∈ Finset.Icc 2 5, (5 : ℕ).choose i * snailRaceCount 2 (5 - i) 1 =
        5 * 6 + 10 * 7 + 10 * 1 + 5 * 0 + 1 * 0 ∧
      5 * 6 + 10 * 7 + 10 * 1 + 5 * 0 + 1 * 0 = 110 := by
  refine ⟨by simpa using (snailRaceCount_two_succ_succ 4 1).symm, ?_, by decide⟩
  rw [sum_Icc_two_eq 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [table1_row4.2.2.1, table1_row3.2.1, table1_row2.2.1, table1_row1.2 1 le_rfl,
    table1_row0.2 1 le_rfl]
  decide

/-- Values of $r_2(6, k)$ for all $k \ge 0$: $r_2(6, 0) = 720$, $r_2(6, 1) = 2383$,
$r_2(6, 2) = 1490$, $r_2(6, 3) = 90$, and $r_2(6, k) = 0$ for $k \ge 4$. -/
theorem table1_row6 :
    snailRaceCount 2 6 0 = 720 ∧ snailRaceCount 2 6 1 = 2383 ∧
      snailRaceCount 2 6 2 = 1490 ∧ snailRaceCount 2 6 3 = 90 ∧
      ∀ k ≥ 4, snailRaceCount 2 6 k = 0 := by
  have r61 : snailRaceCount 2 6 1 = 2383 := by
    rw [snailRaceCount_two_succ_succ 5 0, table1_row5.2.1, sum_Icc_two_eq 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row4.1, table1_row3.1, table1_row2.1, table1_row1.1, table1_row0.1]
    decide
  have r62 : snailRaceCount 2 6 2 = 1490 := by
    rw [snailRaceCount_two_succ_succ 5 1, table1_row5.2.2.1, sum_Icc_two_eq 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row4.2.1, table1_row3.2.1, table1_row2.2.1, table1_row1.2 1 le_rfl,
      table1_row0.2 1 le_rfl]
    decide
  have r63 : snailRaceCount 2 6 3 = 90 := by
    rw [snailRaceCount_two_succ_succ 5 2, table1_row5.2.2.2 3 le_rfl, sum_Icc_two_eq 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row4.2.2.1, table1_row3.2.2 2 le_rfl, table1_row2.2.2 2 le_rfl,
      table1_row1.2 2 (by omega), table1_row0.2 2 (by omega)]
    decide
  exact ⟨by rw [snailRaceCount_two_zero]; decide, r61, r62, r63,
    fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩

/-- Values of $r_2(7, k)$ for all $k \ge 0$: $r_2(7, 0) = 5040$, $r_2(7, 1) = 20301$,
$r_2(7, 2) = 18802$, $r_2(7, 3) = 3150$, and $r_2(7, k) = 0$ for $k \ge 4$. -/
theorem table1_row7 :
    snailRaceCount 2 7 0 = 5040 ∧ snailRaceCount 2 7 1 = 20301 ∧
      snailRaceCount 2 7 2 = 18802 ∧ snailRaceCount 2 7 3 = 3150 ∧
      ∀ k ≥ 4, snailRaceCount 2 7 k = 0 := by
  have r71 : snailRaceCount 2 7 1 = 20301 := by
    rw [snailRaceCount_two_succ_succ 6 0, table1_row6.2.1, sum_Icc_two_eq 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row5.1, table1_row4.1, table1_row3.1, table1_row2.1, table1_row1.1, table1_row0.1]
    decide
  have r72 : snailRaceCount 2 7 2 = 18802 := by
    rw [snailRaceCount_two_succ_succ 6 1, table1_row6.2.2.1, sum_Icc_two_eq 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row5.2.1, table1_row4.2.1, table1_row3.2.1, table1_row2.2.1,
      table1_row1.2 1 le_rfl, table1_row0.2 1 le_rfl]
    decide
  have r73 : snailRaceCount 2 7 3 = 3150 := by
    rw [snailRaceCount_two_succ_succ 6 2, table1_row6.2.2.2.1, sum_Icc_two_eq 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row5.2.2.1, table1_row4.2.2.1, table1_row3.2.2 2 le_rfl, table1_row2.2.2 2 le_rfl,
      table1_row1.2 2 (by omega), table1_row0.2 2 (by omega)]
    decide
  exact ⟨by rw [snailRaceCount_two_zero]; decide, r71, r72, r73,
    fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩

/-- Values of $r_2(8, k)$ for all $k \ge 0$: $r_2(8, 0) = 40320$, $r_2(8, 1) = 191369$,
$r_2(8, 2) = 238126$, $r_2(8, 3) = 73500$, $r_2(8, 4) = 2520$, and $r_2(8, k) = 0$ for $k \ge 5$.
-/
theorem table1_row8 :
    snailRaceCount 2 8 0 = 40320 ∧ snailRaceCount 2 8 1 = 191369 ∧
      snailRaceCount 2 8 2 = 238126 ∧ snailRaceCount 2 8 3 = 73500 ∧
      snailRaceCount 2 8 4 = 2520 ∧ ∀ k ≥ 5, snailRaceCount 2 8 k = 0 := by
  have r81 : snailRaceCount 2 8 1 = 191369 := by
    rw [snailRaceCount_two_succ_succ 7 0, table1_row7.2.1, sum_Icc_two_eq 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row6.1, table1_row5.1, table1_row4.1, table1_row3.1, table1_row2.1,
      table1_row1.1, table1_row0.1]
    decide
  have r82 : snailRaceCount 2 8 2 = 238126 := by
    rw [snailRaceCount_two_succ_succ 7 1, table1_row7.2.2.1, sum_Icc_two_eq 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row6.2.1, table1_row5.2.1, table1_row4.2.1, table1_row3.2.1, table1_row2.2.1,
      table1_row1.2 1 le_rfl, table1_row0.2 1 le_rfl]
    decide
  have r83 : snailRaceCount 2 8 3 = 73500 := by
    rw [snailRaceCount_two_succ_succ 7 2, table1_row7.2.2.2.1, sum_Icc_two_eq 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row6.2.2.1, table1_row5.2.2.1, table1_row4.2.2.1, table1_row3.2.2 2 le_rfl,
      table1_row2.2.2 2 le_rfl, table1_row1.2 2 (by omega), table1_row0.2 2 (by omega)]
    decide
  have r84 : snailRaceCount 2 8 4 = 2520 := by
    rw [snailRaceCount_two_succ_succ 7 3, table1_row7.2.2.2.2 4 le_rfl, sum_Icc_two_eq 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row6.2.2.2.1, table1_row5.2.2.2 3 le_rfl, table1_row4.2.2.2 3 le_rfl,
      table1_row3.2.2 3 (by omega), table1_row2.2.2 3 (by omega), table1_row1.2 3 (by omega),
      table1_row0.2 3 (by omega)]
    decide
  exact ⟨by rw [snailRaceCount_two_zero]; decide, r81, r82, r83, r84,
    fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩

/-- Values of $r_2(9, k)$ for all $k \ge 0$: $r_2(9, 0) = 362880$, $r_2(9, 1) = 1982971$,
$r_2(9, 2) = 3119622$, $r_2(9, 3) = 1478148$, $r_2(9, 4) = 143640$, and $r_2(9, k) = 0$ for
$k \ge 5$. -/
theorem table1_row9 :
    snailRaceCount 2 9 0 = 362880 ∧ snailRaceCount 2 9 1 = 1982971 ∧
      snailRaceCount 2 9 2 = 3119622 ∧ snailRaceCount 2 9 3 = 1478148 ∧
      snailRaceCount 2 9 4 = 143640 ∧ ∀ k ≥ 5, snailRaceCount 2 9 k = 0 := by
  have r91 : snailRaceCount 2 9 1 = 1982971 := by
    rw [snailRaceCount_two_succ_succ 8 0, table1_row8.2.1, sum_Icc_two_eq 7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row7.1, table1_row6.1, table1_row5.1, table1_row4.1, table1_row3.1,
      table1_row2.1, table1_row1.1, table1_row0.1]
    decide
  have r92 : snailRaceCount 2 9 2 = 3119622 := by
    rw [snailRaceCount_two_succ_succ 8 1, table1_row8.2.2.1, sum_Icc_two_eq 7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row7.2.1, table1_row6.2.1, table1_row5.2.1, table1_row4.2.1, table1_row3.2.1,
      table1_row2.2.1, table1_row1.2 1 le_rfl, table1_row0.2 1 le_rfl]
    decide
  have r93 : snailRaceCount 2 9 3 = 1478148 := by
    rw [snailRaceCount_two_succ_succ 8 2, table1_row8.2.2.2.1, sum_Icc_two_eq 7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row7.2.2.1, table1_row6.2.2.1, table1_row5.2.2.1, table1_row4.2.2.1,
      table1_row3.2.2 2 le_rfl, table1_row2.2.2 2 le_rfl, table1_row1.2 2 (by omega),
      table1_row0.2 2 (by omega)]
    decide
  have r94 : snailRaceCount 2 9 4 = 143640 := by
    rw [snailRaceCount_two_succ_succ 8 3, table1_row8.2.2.2.2.1, sum_Icc_two_eq 7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [table1_row7.2.2.2.1, table1_row6.2.2.2.1, table1_row5.2.2.2 3 le_rfl,
      table1_row4.2.2.2 3 le_rfl, table1_row3.2.2 3 (by omega), table1_row2.2.2 3 (by omega),
      table1_row1.2 3 (by omega), table1_row0.2 3 (by omega)]
    decide
  exact ⟨by rw [snailRaceCount_two_zero]; decide, r91, r92, r93, r94,
    fun _ hk ↦ snailRaceCount_eq_zero_of_mul_lt (by omega)⟩

/-- Ordered Bell totals $J_5 = 541, J_6 = 4683, J_7 = 47293, J_8 = 545835, J_9 = 7087261$
(extending $J_0 = 1, J_1 = 1, J_2 = 3, J_3 = 13, J_4 = 75$ in `PaperLib`). -/
theorem orderedBell_five_to_nine :
    Nat.orderedBell 5 = 541 ∧ Nat.orderedBell 6 = 4683 ∧ Nat.orderedBell 7 = 47293 ∧
      Nat.orderedBell 8 = 545835 ∧ Nat.orderedBell 9 = 7087261 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← sum_snailRaceCount_eq_orderedBell (m := 2) (by omega) 5]
    simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [table1_row5.1, table1_row5.2.1, table1_row5.2.2.1]
  · rw [← sum_snailRaceCount_eq_orderedBell (m := 2) (by omega) 6]
    simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [table1_row6.1, table1_row6.2.1, table1_row6.2.2.1, table1_row6.2.2.2.1]
  · rw [← sum_snailRaceCount_eq_orderedBell (m := 2) (by omega) 7]
    simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [table1_row7.1, table1_row7.2.1, table1_row7.2.2.1, table1_row7.2.2.2.1]
  · rw [← sum_snailRaceCount_eq_orderedBell (m := 2) (by omega) 8]
    simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [table1_row8.1, table1_row8.2.1, table1_row8.2.2.1, table1_row8.2.2.2.1,
      table1_row8.2.2.2.2.1]
  · rw [← sum_snailRaceCount_eq_orderedBell (m := 2) (by omega) 9]
    simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [table1_row9.1, table1_row9.2.1, table1_row9.2.2.1, table1_row9.2.2.2.1,
      table1_row9.2.2.2.2.1]

/-- Ordered Bell numbers $J_n$ for $0 \le n \le 9$:
$1, 1, 3, 13, 75, 541, 4683, 47293, 545835, 7087261$. -/
theorem table1_orderedBell_all :
    Nat.orderedBell 0 = 1 ∧ Nat.orderedBell 1 = 1 ∧ Nat.orderedBell 2 = 3 ∧
      Nat.orderedBell 3 = 13 ∧ Nat.orderedBell 4 = 75 ∧ Nat.orderedBell 5 = 541 ∧
      Nat.orderedBell 6 = 4683 ∧ Nat.orderedBell 7 = 47293 ∧
      Nat.orderedBell 8 = 545835 ∧ Nat.orderedBell 9 = 7087261 :=
  ⟨Nat.orderedBell_zero, Nat.orderedBell_one, Nat.orderedBell_two, Nat.orderedBell_three,
    Nat.orderedBell_four, orderedBell_five_to_nine.1, orderedBell_five_to_nine.2.1,
    orderedBell_five_to_nine.2.2.1, orderedBell_five_to_nine.2.2.2.1,
    orderedBell_five_to_nine.2.2.2.2⟩

/-- For every $m \ge 1$ and $n \ge 0$, $J_n$ equals both the finite truncated sum
$\sum_{k=0}^{\lfloor n/m \rfloor} r_m(n,k)$ and the infinite series $\sum_{k=0}^\infty r_m(n,k)$.
-/
theorem remark_orderedBell_eq_sum_snailRaceCount {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Nat.orderedBell n = ∑ k ∈ Finset.range (n / m + 1), snailRaceCount m n k ∧
      HasSum (fun k ↦ (snailRaceCount m n k : ℝ)) (Nat.orderedBell n : ℝ) :=
  ⟨(sum_snailRaceCount_eq_orderedBell hm n).symm, hasSum_snailRaceCount_eq_orderedBell hm n⟩

end Papers.arxiv_2607_02085
