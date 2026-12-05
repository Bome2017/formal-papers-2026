module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17713.SecondFPTAS
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Running-Time Work Bounds for the Color-by-Color FPTAS

This module formalizes Section 6 (Part C) of Ciccarelli and Furini (`arXiv:2609.17713v1`),
establishing the $O(n^2 \Pi)$ inner-phase bound, the $O(n^3 \Pi^2)$ outer-phase bound, and the
worst-case $O(n^5 / \varepsilon^2)$ (nonnegative profits) and $O(n^7 / \varepsilon^2)$ (general
integer profits) work bounds of Algorithm 6.2 (Theorem 6.3 `\label{thm:secondDPtime}`) under
standard Lean axioms.

## Main declarations

- `ColoredKnapsack.profitLevels`: number of scaled profit levels
  $\Pi = |\mathcal{Z}| = z_{\max} - z_{\min} + 1$.
- `ColoredKnapsack.secondFPTASInnerWork`, `ColoredKnapsack.secondFPTASOuterWork`,
  `ColoredKnapsack.secondFPTASWork`: inner, outer, and combined DP transition counts of
  Algorithm 6.2.
- `ColoredKnapsack.secondFPTAS_inner_work_le`, `ColoredKnapsack.secondFPTAS_outer_work_le`,
  `ColoredKnapsack.secondFPTAS_profitLevels_nonneg_le`,
  `ColoredKnapsack.secondFPTAS_profitLevels_general_le`,
  `ColoredKnapsack.secondFPTAS_work_bound_nonneg`,
  `ColoredKnapsack.secondFPTAS_work_bound_general`: Theorem 6.3.

## Source correspondence

- `\label{thm:secondDPtime}` (`manuscript.tex`, lines 1123–1137):
  `ColoredKnapsack.profitLevels`, `ColoredKnapsack.secondFPTASInnerWork`,
  `ColoredKnapsack.secondFPTASOuterWork`, `ColoredKnapsack.secondFPTASWork`,
  `ColoredKnapsack.secondFPTAS_inner_work_le`, `ColoredKnapsack.secondFPTAS_outer_work_le`,
  `ColoredKnapsack.secondFPTAS_profitLevels_nonneg_le`,
  `ColoredKnapsack.secondFPTAS_profitLevels_general_le`,
  `ColoredKnapsack.secondFPTAS_work_bound_nonneg`,
  `ColoredKnapsack.secondFPTAS_work_bound_general`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Running-Time Work Bounds -/

/-- Number of profit levels $\Pi = |\mathcal{Z}| = z_{\max} - z_{\min} + 1$ in Algorithm 6.2. -/
noncomputable def profitLevels [NeZero n] (LB : ℤ) (ε : ℝ) : ℕ :=
  (Finset.Icc (I.zMin LB ε) (I.zMax LB ε)).card

/-- Total number of inner DP state updates across all color classes $c \in \mathcal{C}$. -/
noncomputable def secondFPTASInnerWork [NeZero n] (LB : ℤ) (ε : ℝ) : ℕ :=
  ∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) * I.profitLevels LB ε

/-- Total number of outer DP state-pair combinations across all color classes
$c \in \mathcal{C}$. -/
noncomputable def secondFPTASOuterWork [NeZero n] (LB : ℤ) (ε : ℝ) : ℕ :=
  ∑ c : Fin m,
    (n + 1) ^ 2 * I.profitLevels LB ε * (((I.colorClass c).card + 1) * I.profitLevels LB ε)

/-- Combined DP work (inner and outer transitions) of Algorithm 6.2. -/
noncomputable def secondFPTASWork [NeZero n] (LB : ℤ) (ε : ℝ) : ℕ :=
  I.secondFPTASInnerWork LB ε + I.secondFPTASOuterWork LB ε

private theorem sum_colorClass_card_eq : ∑ c : Fin m, (I.colorClass c).card = n := by
  have h := I.sum_colorCount Finset.univ
  have hcc : ∀ c : Fin m, I.colorCount Finset.univ c = (I.colorClass c).card := fun c ↦ by
    simp [colorCount_def]
  simpa [hcc] using h

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc f a ^ 2 + ∑ i ∈ s, f i ^ 2
          ≤ f a ^ 2 + (∑ i ∈ s, f i) ^ 2 := Nat.add_le_add_left ih _
        _ ≤ f a ^ 2 + 2 * f a * ∑ x ∈ s, f x + (∑ x ∈ s, f x) ^ 2 := by omega
        _ = (f a + ∑ x ∈ s, f x) ^ 2 := by ring

private theorem sum_colorClass_card_sq_le : ∑ c : Fin m, (I.colorClass c).card ^ 2 ≤ n ^ 2 := by
  calc ∑ c : Fin m, (I.colorClass c).card ^ 2
      ≤ (∑ c : Fin m, (I.colorClass c).card) ^ 2 := sum_sq_le_sq_sum _ _
    _ = n ^ 2 := by rw [I.sum_colorClass_card_eq]

/-- Inner phase work bound $O(n^2 \Pi)$ in Theorem 6.3. -/
theorem secondFPTAS_inner_work_le [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.secondFPTASInnerWork LB ε ≤ 2 * n ^ 2 * I.profitLevels LB ε := by
  unfold secondFPTASInnerWork
  have hterm : ∀ c : Fin m,
      (I.colorClass c).card * ((I.colorClass c).card + 1) * I.profitLevels LB ε ≤
        2 * (I.colorClass c).card ^ 2 * I.profitLevels LB ε := by
    intro c
    have h1 : (I.colorClass c).card * ((I.colorClass c).card + 1) ≤
        2 * (I.colorClass c).card ^ 2 := by
      rcases Nat.eq_zero_or_pos (I.colorClass c).card with h0 | hpos
      · simp [h0]
      · nlinarith
    exact Nat.mul_le_mul_right _ h1
  calc ∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) * I.profitLevels LB ε
      ≤ ∑ c : Fin m, 2 * (I.colorClass c).card ^ 2 * I.profitLevels LB ε :=
        Finset.sum_le_sum fun c _ ↦ hterm c
    _ = 2 * (∑ c : Fin m, (I.colorClass c).card ^ 2) * I.profitLevels LB ε := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ ≤ 2 * n ^ 2 * I.profitLevels LB ε :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 I.sum_colorClass_card_sq_le)

/-- Outer phase work bound $O(n^3 \Pi^2)$ when every color class is nonempty, in Theorem 6.3. -/
theorem secondFPTAS_outer_work_le [NeZero n] (LB : ℤ) (ε : ℝ)
    (hne : ∀ c : Fin m, (I.colorClass c).Nonempty) :
    I.secondFPTASOuterWork LB ε ≤ 8 * n ^ 3 * (I.profitLevels LB ε) ^ 2 := by
  unfold secondFPTASOuterWork
  have hn1 : n + 1 ≤ 2 * n := by
    have := NeZero.pos n
    omega
  have hterm : ∀ c : Fin m,
      (n + 1) ^ 2 * I.profitLevels LB ε * (((I.colorClass c).card + 1) * I.profitLevels LB ε) ≤
        8 * n ^ 2 * (I.colorClass c).card * (I.profitLevels LB ε) ^ 2 := by
    intro c
    have hc1 : (I.colorClass c).card + 1 ≤ 2 * (I.colorClass c).card := by
      have := (hne c).card_pos
      omega
    have hsq : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 * I.profitLevels LB ε *
            (((I.colorClass c).card + 1) * I.profitLevels LB ε)
        = (n + 1) ^ 2 * ((I.colorClass c).card + 1) * (I.profitLevels LB ε) ^ 2 := by ring
      _ ≤ (4 * n ^ 2) * (2 * (I.colorClass c).card) * (I.profitLevels LB ε) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hsq hc1)
      _ = 8 * n ^ 2 * (I.colorClass c).card * (I.profitLevels LB ε) ^ 2 := by ring
  calc ∑ c : Fin m,
        (n + 1) ^ 2 * I.profitLevels LB ε * (((I.colorClass c).card + 1) * I.profitLevels LB ε)
      ≤ ∑ c : Fin m, 8 * n ^ 2 * (I.colorClass c).card * (I.profitLevels LB ε) ^ 2 :=
        Finset.sum_le_sum fun c _ ↦ hterm c
    _ = 8 * n ^ 2 * (∑ c : Fin m, (I.colorClass c).card) * (I.profitLevels LB ε) ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = 8 * n ^ 3 * (I.profitLevels LB ε) ^ 2 := by
        rw [I.sum_colorClass_card_eq]
        ring

private theorem profitLevels_le_cast_sub [NeZero n] (LB : ℤ) (ε : ℝ) :
    (I.profitLevels LB ε : ℝ) ≤ max ((I.zMax LB ε : ℝ) - (I.zMin LB ε : ℝ) + 1) 0 := by
  unfold profitLevels
  rw [Int.card_Icc]
  have hcast : (((I.zMax LB ε + 1 - I.zMin LB ε).toNat : ℤ) : ℝ) ≤
      max ((I.zMax LB ε : ℝ) - (I.zMin LB ε : ℝ) + 1) 0 := by
    rcases le_or_gt 0 (I.zMax LB ε + 1 - I.zMin LB ε) with h | h
    · rw [Int.toNat_of_nonneg h]
      push_cast
      linarith [le_max_left ((I.zMax LB ε : ℝ) - (I.zMin LB ε : ℝ) + 1) 0]
    · have h0 : (I.zMax LB ε + 1 - I.zMin LB ε).toNat = 0 := Int.toNat_of_nonpos (le_of_lt h)
      simp [h0]
  exact_mod_cast hcast

/-- Profit axis bound $\Pi = O(n / \varepsilon)$ when all item profits are nonnegative. -/
theorem secondFPTAS_profitLevels_nonneg_le [NeZero n] {LB : ℤ} {ε : ℝ}
    (hLB : 0 < LB) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hnonneg : ∀ i : Fin n, 0 ≤ I.profit i) :
    (I.profitLevels LB ε : ℝ) ≤ 5 * (n : ℝ) / ε := by
  have hlam : 0 < I.scaleFactor LB ε := I.scaleFactor_pos hLB hε_pos
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have hLB' : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB
  have hzMin : I.zMin LB ε = 0 := by simp [zMin_def, hnonneg]
  have hzMax : (I.zMax LB ε : ℝ) < 3 * (n : ℝ) / ε + 1 := by
    rw [zMax_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hnonneg hnot]
    have hceil := Int.ceil_lt_add_one (((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε)
    have hdiv : ((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε = 3 * (n : ℝ) / ε := by
      rw [scaleFactor_def]
      push_cast
      field_simp [ne_of_gt hLB', ne_of_gt hε_pos]
    linarith
  have hsub : (I.zMax LB ε : ℝ) - (I.zMin LB ε : ℝ) + 1 ≤ 5 * (n : ℝ) / ε := by
    rw [hzMin, Int.cast_zero, sub_zero]
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / ε := by
      rw [le_div_iff₀ hε_pos]
      nlinarith
    have hsplit : 5 * (n : ℝ) / ε = 3 * (n : ℝ) / ε + 2 * (n : ℝ) / ε := by ring
    linarith
  exact le_trans (I.profitLevels_le_cast_sub LB ε) (max_le hsub (by positivity))

/-- Profit axis bound $\Pi = O(n^2 / \varepsilon)$ for arbitrary integer profits. -/
theorem secondFPTAS_profitLevels_general_le [NeZero n] {LB : ℤ} {ε : ℝ}
    (hrange : I.HasBoundedProfitRange) (hLB : I.pMax ≤ LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (I.profitLevels LB ε : ℝ) ≤ 8 * (n : ℝ) ^ 2 / ε := by
  have hp_pos : 0 < I.pMax := hrange.1
  have hp' : (0 : ℝ) < (I.pMax : ℝ) := Int.cast_pos.mpr hp_pos
  have hLB_pos : 0 < LB := lt_of_lt_of_le hp_pos hLB
  have hlam : 0 < I.scaleFactor LB ε := I.scaleFactor_pos hLB_pos hε_pos
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have hLB' : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB_pos
  have hp_le_LB : (I.pMax : ℝ) ≤ (LB : ℝ) := by exact_mod_cast hLB
  have hzMin_ge : -(n : ℝ) * (I.pMax : ℝ) / I.scaleFactor LB ε - 1 ≤ (I.zMin LB ε : ℝ) := by
    simp only [zMin_def]
    split_ifs
    · have h0 : -(n : ℝ) * (I.pMax : ℝ) / I.scaleFactor LB ε ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hlam)
        nlinarith
      linarith
    · exact le_of_lt (Int.sub_one_lt_floor _)
  have hzMax_le : (I.zMax LB ε : ℝ) ≤
      (((3 * LB : ℤ) + (n : ℤ) * I.pMax : ℤ) : ℝ) / I.scaleFactor LB ε + 1 := by
    simp only [zMax_def]
    split_ifs
    · have hceil :=
        le_of_lt (Int.ceil_lt_add_one (((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε))
      have hnum : ((3 * LB : ℤ) : ℝ) ≤ (((3 * LB : ℤ) + (n : ℤ) * I.pMax : ℤ) : ℝ) := by
        push_cast
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hlam)
      linarith
    · exact le_of_lt (Int.ceil_lt_add_one _)
  have hsub : (I.zMax LB ε : ℝ) - (I.zMin LB ε : ℝ) + 1 ≤ 8 * (n : ℝ) ^ 2 / ε := by
    have hdiff : (I.zMax LB ε : ℝ) - (I.zMin LB ε : ℝ) + 1 ≤
        (3 * (LB : ℝ) + 2 * (n : ℝ) * (I.pMax : ℝ)) / I.scaleFactor LB ε + 3 := by
      have hcombine : (((3 * LB : ℤ) + (n : ℤ) * I.pMax : ℤ) : ℝ) / I.scaleFactor LB ε -
          -(n : ℝ) * (I.pMax : ℝ) / I.scaleFactor LB ε =
          (3 * (LB : ℝ) + 2 * (n : ℝ) * (I.pMax : ℝ)) / I.scaleFactor LB ε := by
        push_cast
        ring
      linarith
    have hnum : 3 * (LB : ℝ) + 2 * (n : ℝ) * (I.pMax : ℝ) ≤ 5 * (n : ℝ) * (LB : ℝ) := by
      nlinarith
    have hdiv1 : (3 * (LB : ℝ) + 2 * (n : ℝ) * (I.pMax : ℝ)) / I.scaleFactor LB ε ≤
        5 * (n : ℝ) ^ 2 / ε := by
      calc (3 * (LB : ℝ) + 2 * (n : ℝ) * (I.pMax : ℝ)) / I.scaleFactor LB ε
          ≤ (5 * (n : ℝ) * (LB : ℝ)) / I.scaleFactor LB ε :=
            div_le_div_of_nonneg_right hnum (le_of_lt hlam)
        _ = 5 * (n : ℝ) ^ 2 / ε := by
            rw [scaleFactor_def]
            field_simp [ne_of_gt hLB', ne_of_gt hε_pos]
    have h3 : (3 : ℝ) ≤ 3 * (n : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε_pos]
      nlinarith
    have hsplit : 8 * (n : ℝ) ^ 2 / ε = 5 * (n : ℝ) ^ 2 / ε + 3 * (n : ℝ) ^ 2 / ε := by ring
    linarith
  exact le_trans (I.profitLevels_le_cast_sub LB ε) (max_le hsub (by positivity))

private theorem secondFPTASWork_le_ten_cube [NeZero n] (LB : ℤ) (ε : ℝ)
    (hne : ∀ c : Fin m, (I.colorClass c).Nonempty) :
    (I.secondFPTASWork LB ε : ℝ) ≤ 10 * (n : ℝ) ^ 3 * (I.profitLevels LB ε : ℝ) ^ 2 := by
  have h1 := I.secondFPTAS_inner_work_le LB ε
  have h2 := I.secondFPTAS_outer_work_le LB ε hne
  have htot : I.secondFPTASWork LB ε ≤ 10 * n ^ 3 * (I.profitLevels LB ε) ^ 2 := by
    have hn : 1 ≤ n := NeZero.one_le
    have hinner_le :
        2 * n ^ 2 * I.profitLevels LB ε ≤ 2 * n ^ 3 * (I.profitLevels LB ε) ^ 2 := by
      rcases Nat.eq_zero_or_pos (I.profitLevels LB ε) with hp0 | hppos
      · simp [hp0]
      · have hn_le : n ^ 2 ≤ n ^ 3 := by
          calc n ^ 2 = n ^ 2 * 1 := by ring
            _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
            _ = n ^ 3 := by ring
        have hp_le : I.profitLevels LB ε ≤ (I.profitLevels LB ε) ^ 2 := by
          calc I.profitLevels LB ε = I.profitLevels LB ε * 1 := by ring
            _ ≤ I.profitLevels LB ε * I.profitLevels LB ε := Nat.mul_le_mul_left _ hppos
            _ = (I.profitLevels LB ε) ^ 2 := by ring
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn_le) hp_le
    calc I.secondFPTASWork LB ε
        = I.secondFPTASInnerWork LB ε + I.secondFPTASOuterWork LB ε := rfl
      _ ≤ 2 * n ^ 3 * (I.profitLevels LB ε) ^ 2 + 8 * n ^ 3 * (I.profitLevels LB ε) ^ 2 :=
          Nat.add_le_add (le_trans h1 hinner_le) h2
      _ = 10 * n ^ 3 * (I.profitLevels LB ε) ^ 2 := by ring
  exact_mod_cast htot

/-- Theorem 6.3, nonnegative-profit case: Algorithm 6.2 executes in
$O(n^5 / \varepsilon^2)$ DP operations. -/
theorem secondFPTAS_work_bound_nonneg [NeZero n] {LB : ℤ} {ε : ℝ}
    (hne : ∀ c : Fin m, (I.colorClass c).Nonempty)
    (hLB : 0 < LB) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hnonneg : ∀ i : Fin n, 0 ≤ I.profit i) :
    (I.secondFPTASWork LB ε : ℝ) ≤ 250 * (n : ℝ) ^ 5 / ε ^ 2 := by
  have hbase := I.secondFPTASWork_le_ten_cube LB ε hne
  have hpi := I.secondFPTAS_profitLevels_nonneg_le hLB hε_pos hε_lt hnonneg
  have hpi_sq : (I.profitLevels LB ε : ℝ) ^ 2 ≤ (5 * (n : ℝ) / ε) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hpi 2
  calc (I.secondFPTASWork LB ε : ℝ)
      ≤ 10 * (n : ℝ) ^ 3 * (I.profitLevels LB ε : ℝ) ^ 2 := hbase
    _ ≤ 10 * (n : ℝ) ^ 3 * (5 * (n : ℝ) / ε) ^ 2 :=
        mul_le_mul_of_nonneg_left hpi_sq (by positivity)
    _ = 250 * (n : ℝ) ^ 5 / ε ^ 2 := by ring

/-- Theorem 6.3, general case: Algorithm 6.2 executes in
$O(n^7 / \varepsilon^2)$ DP operations for arbitrary integer profits. -/
theorem secondFPTAS_work_bound_general [NeZero n] {LB : ℤ} {ε : ℝ}
    (hne : ∀ c : Fin m, (I.colorClass c).Nonempty)
    (hrange : I.HasBoundedProfitRange) (hLB : I.pMax ≤ LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (I.secondFPTASWork LB ε : ℝ) ≤ 640 * (n : ℝ) ^ 7 / ε ^ 2 := by
  have hbase := I.secondFPTASWork_le_ten_cube LB ε hne
  have hpi := I.secondFPTAS_profitLevels_general_le hrange hLB hε_pos hε_lt
  have hpi_sq : (I.profitLevels LB ε : ℝ) ^ 2 ≤ (8 * (n : ℝ) ^ 2 / ε) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hpi 2
  calc (I.secondFPTASWork LB ε : ℝ)
      ≤ 10 * (n : ℝ) ^ 3 * (I.profitLevels LB ε : ℝ) ^ 2 := hbase
    _ ≤ 10 * (n : ℝ) ^ 3 * (8 * (n : ℝ) ^ 2 / ε) ^ 2 :=
        mul_le_mul_of_nonneg_left hpi_sq (by positivity)
    _ = 640 * (n : ℝ) ^ 7 / ε ^ 2 := by ring

end ColoredKnapsack

end Papers.arxiv_2609_17713
