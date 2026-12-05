module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody Baker, Moshe Cohen, Henry Dam, Rebecca
   Felber, Neal Madras, Ritvik Saha, Daisy Thackrah, "A central limit theorem for the signatures
   of 2-bridge knots", arXiv:2604.21107, https://arxiv.org/abs/2604.21107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21107.SignatureRecursion

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum

/-!
# Closed-Form Binomial Formulas for 2-Bridge Knot Signature Counts

This module formalizes Section 3 and Theorem 1.2 of Baker–Cohen–Dam–Felber–Madras–Saha–Thackrah
(`arXiv:2604.21107`), proved entirely under standard Lean axioms:

1. Named closed-form binomial sums `evenSigSum` and `oddSigSum` with definitional equations.
2. Base cases for crossing numbers `3, 4, 5` (Example 3.2).
3. Parity-alternating induction steps: odd-to-even (Subsection 3.1) and even-to-odd
   (Subsection 3.2).
4. Exact closed-form binomial sums for `sigCount (2 * m) (2 * n)` and `sigCount (2 * m + 1) (2 * n)`
   (Theorem 1.2).
5. Explicit verification for crossing number `10` (Example 3.1 and Table 1).
6. Ergonomic `Finset.range` and `k`-indexed corollaries for the asymptotic analysis.
-/

public section

namespace Papers.arxiv_2604_21107

/-! ### 1. Closed-Form Sum Expressions -/

/-- Closed-form binomial column sum for even crossing number `2 * m` and signature `2 * n`. -/
def evenSigSum (m : ℕ) (n : ℤ) : ℕ :=
  ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - |n| - 2),
    Nat.choose (2 * (m : ℤ) - 4 - 2 * i).toNat ((m : ℤ) + n - 2 - i).toNat

/-- Definitional equation for `evenSigSum`. -/
theorem evenSigSum_def (m : ℕ) (n : ℤ) :
    evenSigSum m n =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - |n| - 2),
        Nat.choose (2 * (m : ℤ) - 4 - 2 * i).toNat ((m : ℤ) + n - 2 - i).toNat := by
  rfl

/-- Closed-form binomial column sum (without the extra `1` at `n = 1`) for odd crossing number
`2 * m + 1` and signature `2 * n`. -/
def oddSigSum (m : ℕ) (n : ℤ) : ℕ :=
  ∑ i ∈ Finset.Icc (0 : ℤ) (min ((m : ℤ) + n - 3) ((m : ℤ) - n)),
    Nat.choose (2 * (m : ℤ) - 3 - 2 * i).toNat ((m : ℤ) + n - 3 - i).toNat

/-- Definitional equation for `oddSigSum`. -/
theorem oddSigSum_def (m : ℕ) (n : ℤ) :
    oddSigSum m n =
      ∑ i ∈ Finset.Icc (0 : ℤ) (min ((m : ℤ) + n - 3) ((m : ℤ) - n)),
        Nat.choose (2 * (m : ℤ) - 3 - 2 * i).toNat ((m : ℤ) + n - 3 - i).toNat := by
  rfl

/-! ### Private Helpers for Integer Intervals and Binomial Symmetry -/

private theorem sum_Icc_int_split_right {b : ℤ} (hb : 0 ≤ b) (f : ℤ → ℕ) :
    ∑ i ∈ Finset.Icc (0 : ℤ) b, f i = f b + ∑ i ∈ Finset.Icc (0 : ℤ) (b - 1), f i := by
  have hIcc : Finset.Icc (0 : ℤ) b = insert b (Finset.Icc (0 : ℤ) (b - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : b ∉ Finset.Icc (0 : ℤ) (b - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]

private theorem Icc_int_eq_empty {b : ℤ} (hb : b < 0) : Finset.Icc (0 : ℤ) b = ∅ := by
  ext x
  simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
  omega

private theorem evenSigSum_neg (m : ℕ) (n : ℤ) : evenSigSum m (-n) = evenSigSum m n := by
  rw [evenSigSum_def, evenSigSum_def, abs_neg]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have habs : |n| ≤ (m : ℤ) - 2 - i := by omega
  have hlo : (m : ℤ) + n - 2 - i ≥ 0 := by
    have := neg_abs_le n
    omega
  have hhi : (m : ℤ) + -n - 2 - i ≥ 0 := by
    have := le_abs_self n
    omega
  have hle : ((m : ℤ) + -n - 2 - i).toNat ≤ (2 * (m : ℤ) - 4 - 2 * i).toNat := by omega
  rw [← Nat.choose_symm hle]
  congr 1
  omega

private theorem oddSigSum_two_eq_one (m : ℕ) : oddSigSum m 2 = oddSigSum m 1 := by
  rw [oddSigSum_def, oddSigSum_def]
  have hmin :
      min ((m : ℤ) + 2 - 3) ((m : ℤ) - 2) = min ((m : ℤ) + 1 - 3) ((m : ℤ) - 1) := by
    omega
  rw [hmin]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hle : ((m : ℤ) + 2 - 3 - i).toNat ≤ (2 * (m : ℤ) - 3 - 2 * i).toNat := by omega
  rw [← Nat.choose_symm hle]
  congr 1
  omega

/-! ### 2. Base Cases (`c = 3, 4, 5`) -/

/-- Base case `c = 3` (`m = 1`): `sigCount 3 (2 * n)` matches the odd closed formula. -/
theorem sigCount_three_eq_oddSigSum (n : ℤ) :
    sigCount 3 (2 * n) = (if n = 1 then 1 else 0) + oddSigSum 1 n := by
  rw [sigCount_three, oddSigSum_def]
  have hmin : min ((1 : ℤ) + n - 3) ((1 : ℤ) - n) < 0 := by omega
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Icc_int_eq_empty hmin, Finset.sum_empty, add_zero]
  by_cases hn : n = 1
  · subst hn; simp
  · have h2n : (2 * n : ℤ) ≠ 2 := by omega
    simp [hn, h2n]

/-- Base case `c = 4` (`m = 2`): `sigCount 4 (2 * n)` matches the even closed formula. -/
theorem sigCount_four_eq_evenSigSum (n : ℤ) :
    sigCount 4 (2 * n) = evenSigSum 2 n := by
  rw [sigCount_four, evenSigSum_def]
  by_cases hn : n = 0
  · subst hn
    have hIcc : Finset.Icc (0 : ℤ) (((2 : ℕ) : ℤ) - |(0 : ℤ)| - 2) = {0} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton, abs_zero]; omega
    rw [hIcc, Finset.sum_singleton]
    decide
  · have h2n : (2 * n : ℤ) ≠ 0 := by omega
    have hlt : ((2 : ℕ) : ℤ) - |n| - 2 < 0 := by
      have hpos : 0 < |n| := abs_pos.mpr hn
      omega
    rw [Icc_int_eq_empty hlt, Finset.sum_empty]
    simp [h2n]

/-- Base case `c = 5` (`m = 2`): `sigCount 5 (2 * n)` matches the odd closed formula. -/
theorem sigCount_five_eq_oddSigSum (n : ℤ) :
    sigCount 5 (2 * n) = (if n = 1 then 1 else 0) + oddSigSum 2 n := by
  rw [sigCount_five, oddSigSum_def]
  by_cases h1 : n = 1
  · subst h1
    have hIcc : Finset.Icc (0 : ℤ) (min (((2 : ℕ) : ℤ) + 1 - 3) (((2 : ℕ) : ℤ) - 1)) = {0} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_singleton]
    decide
  · by_cases h2 : n = 2
    · subst h2
      have hIcc :
          Finset.Icc (0 : ℤ) (min (((2 : ℕ) : ℤ) + 2 - 3) (((2 : ℕ) : ℤ) - 2)) = {0} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [hIcc, Finset.sum_singleton]
      decide
    · have hlt : min (((2 : ℕ) : ℤ) + n - 3) (((2 : ℕ) : ℤ) - n) < 0 := by omega
      have h2n2 : (2 * n : ℤ) ≠ 2 := by omega
      have h2n4 : (2 * n : ℤ) ≠ 4 := by omega
      rw [Icc_int_eq_empty hlt, Finset.sum_empty, add_zero]
      simp [h1, h2n2, h2n4]

/-! ### 3. Parity-Alternating Induction Steps -/

private theorem sigCount_even_step_of_odd_pos {m : ℕ} (hm : 1 ≤ m)
    (hodd : ∀ n : ℤ, sigCount (2 * m + 1) (2 * n) = (if n = 1 then 1 else 0) + oddSigSum m n)
    {n : ℤ} (hn : 1 ≤ n) :
    sigCount (2 * (m + 1)) (2 * n) = evenSigSum (m + 1) n := by
  have hev : Even (2 * (m + 1)) := ⟨m + 1, by omega⟩
  have hrec := sigCount_rec_even_ne (c := 2 * (m + 1)) (by omega) hev (σ := 2 * n) (by omega)
  have hcsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h1 : 2 * n + 2 = 2 * (n + 1) := by ring
  have h2 : 2 * n + 4 = 2 * (n + 2) := by ring
  rw [hrec, hcsub, h1, h2, hodd (n + 1), hodd (n + 2)]
  have hne1 : n + 1 ≠ 1 := by omega
  have hne2 : n + 2 ≠ 1 := by omega
  simp only [hne1, hne2, ↓reduceIte, zero_add]
  rw [oddSigSum_def, oddSigSum_def, evenSigSum_def]
  have habs : |n| = n := abs_of_nonneg (by omega)
  have hmin1 : min ((m : ℤ) + (n + 1) - 3) ((m : ℤ) - (n + 1)) = (m : ℤ) - n - 1 := by omega
  have hmin2 : min ((m : ℤ) + (n + 2) - 3) ((m : ℤ) - (n + 2)) = (m : ℤ) - n - 2 := by omega
  have htop : ((m + 1 : ℕ) : ℤ) - |n| - 2 = (m : ℤ) - n - 1 := by push_cast; omega
  rw [hmin1, hmin2, htop]
  by_cases hbound : (m : ℤ) - n - 1 < 0
  · have hbound2 : (m : ℤ) - n - 2 < 0 := by omega
    rw [Icc_int_eq_empty hbound, Icc_int_eq_empty hbound2]
    simp
  · have hge : 0 ≤ (m : ℤ) - n - 1 := by omega
    rw [sum_Icc_int_split_right hge, sum_Icc_int_split_right hge]
    have hsub : (m : ℤ) - n - 1 - 1 = (m : ℤ) - n - 2 := by ring
    rw [hsub, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · have ha1 : (2 * (m : ℤ) - 3 - 2 * ((m : ℤ) - n - 1)).toNat = (2 * n - 1).toNat := by
        congr 1; ring
      have hb1 : ((m : ℤ) + (n + 1) - 3 - ((m : ℤ) - n - 1)).toNat = (2 * n - 1).toNat := by
        congr 1; ring
      have ha2 :
          (2 * ((m + 1 : ℕ) : ℤ) - 4 - 2 * ((m : ℤ) - n - 1)).toNat = (2 * n).toNat := by
        congr 1; push_cast; ring
      have hb2 :
          (((m + 1 : ℕ) : ℤ) + n - 2 - ((m : ℤ) - n - 1)).toNat = (2 * n).toNat := by
        congr 1; push_cast; ring
      rw [ha1, hb1, ha2, hb2, Nat.choose_self, Nat.choose_self]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have htop_eq :
          (2 * ((m + 1 : ℕ) : ℤ) - 4 - 2 * i).toNat =
            (2 * (m : ℤ) - 3 - 2 * i).toNat + 1 := by
        push_cast; omega
      have hbot_eq :
          (((m + 1 : ℕ) : ℤ) + n - 2 - i).toNat =
            ((m : ℤ) + (n + 1) - 3 - i).toNat + 1 := by
        push_cast; omega
      have hbot2_eq :
          ((m : ℤ) + (n + 2) - 3 - i).toNat =
            ((m : ℤ) + (n + 1) - 3 - i).toNat + 1 := by
        omega
      rw [htop_eq, hbot_eq, hbot2_eq, Nat.choose_succ_succ]

/-- Odd-to-even induction step: assuming the closed formula at odd crossing number `2 * m + 1`,
the closed formula holds at even crossing number `2 * (m + 1)`. -/
theorem sigCount_even_step_of_odd {m : ℕ} (hm : 1 ≤ m)
    (hodd : ∀ n : ℤ, sigCount (2 * m + 1) (2 * n) = (if n = 1 then 1 else 0) + oddSigSum m n)
    (n : ℤ) :
    sigCount (2 * (m + 1)) (2 * n) = evenSigSum (m + 1) n := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · have hev : Even (2 * (m + 1)) := ⟨m + 1, by omega⟩
    rw [sigCount_even_sym hev (2 * n), show -(2 * n) = 2 * (-n) by ring,
      sigCount_even_step_of_odd_pos hm hodd (by omega), evenSigSum_neg]
  · have hev : Even (2 * (m + 1)) := ⟨m + 1, by omega⟩
    have hrec := sigCount_rec_even_ne (c := 2 * (m + 1)) (by omega) hev (σ := 0) (by omega)
    have hcsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [mul_zero, hrec, hcsub]
    have h1 := hodd 1
    have h2 := hodd 2
    norm_num at h1 h2
    rw [zero_add, zero_add, h1, h2, oddSigSum_def, oddSigSum_def, evenSigSum_def]
    have hmin1 : min ((m : ℤ) + 1 - 3) ((m : ℤ) - 1) = (m : ℤ) - 2 := by omega
    have hmin2 : min ((m : ℤ) + 2 - 3) ((m : ℤ) - 2) = (m : ℤ) - 2 := by omega
    have htop : ((m + 1 : ℕ) : ℤ) - |(0 : ℤ)| - 2 = (m : ℤ) - 1 := by
      rw [abs_zero]; push_cast; omega
    rw [hmin1, hmin2, htop]
    have hge : 0 ≤ (m : ℤ) - 1 := by omega
    rw [sum_Icc_int_split_right hge]
    have hsub : (m : ℤ) - 1 - 1 = (m : ℤ) - 2 := by ring
    rw [hsub, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · have ha : (2 * ((m + 1 : ℕ) : ℤ) - 4 - 2 * ((m : ℤ) - 1)).toNat = 0 := by
        push_cast; omega
      have hb : (((m + 1 : ℕ) : ℤ) + 0 - 2 - ((m : ℤ) - 1)).toNat = 0 := by
        push_cast; omega
      rw [ha, hb, Nat.choose_zero_right]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have htop_eq :
          (2 * ((m + 1 : ℕ) : ℤ) - 4 - 2 * i).toNat =
            (2 * (m : ℤ) - 3 - 2 * i).toNat + 1 := by
        push_cast; omega
      have hbot_eq :
          (((m + 1 : ℕ) : ℤ) + 0 - 2 - i).toNat =
            ((m : ℤ) + 1 - 3 - i).toNat + 1 := by
        push_cast; omega
      have hbot2_eq :
          ((m : ℤ) + 2 - 3 - i).toNat = ((m : ℤ) + 1 - 3 - i).toNat + 1 := by
        omega
      rw [htop_eq, hbot_eq, hbot2_eq, Nat.choose_succ_succ]
  · exact sigCount_even_step_of_odd_pos hm hodd (by omega)

private theorem sigCount_odd_step_of_even_ge_two {m : ℕ} (hm : 2 ≤ m)
    (heven : ∀ n : ℤ, sigCount (2 * m) (2 * n) = evenSigSum m n) {n : ℤ} (hn : 2 ≤ n) :
    sigCount (2 * m + 1) (2 * n) = oddSigSum m n := by
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hrec := sigCount_rec_odd (c := 2 * m + 1) (by omega) hodd (2 * n)
  have hcsub : 2 * m + 1 - 1 = 2 * m := by omega
  have h1 : 2 * n - 2 = 2 * (n - 1) := by ring
  have h2 : 2 * n - 4 = 2 * (n - 2) := by ring
  have hne : (2 * n : ℤ) ≠ 2 := by omega
  rw [hrec, hcsub, h1, h2, heven (n - 1), heven (n - 2)]
  simp only [hne, ↓reduceIte, add_zero]
  rw [evenSigSum_def, evenSigSum_def, oddSigSum_def]
  have habs1 : |n - 1| = n - 1 := abs_of_nonneg (by omega)
  have habs2 : |n - 2| = n - 2 := abs_of_nonneg (by omega)
  have htop1 : (m : ℤ) - |n - 1| - 2 = (m : ℤ) - n - 1 := by rw [habs1]; ring
  have htop2 : (m : ℤ) - |n - 2| - 2 = (m : ℤ) - n := by rw [habs2]; ring
  have hmin : min ((m : ℤ) + n - 3) ((m : ℤ) - n) = (m : ℤ) - n := by omega
  rw [htop1, htop2, hmin]
  by_cases hbound : (m : ℤ) - n < 0
  · have hbound1 : (m : ℤ) - n - 1 < 0 := by omega
    rw [Icc_int_eq_empty hbound, Icc_int_eq_empty hbound1]
    simp
  · have hge : 0 ≤ (m : ℤ) - n := by omega
    rw [sum_Icc_int_split_right hge, sum_Icc_int_split_right hge]
    rw [← add_assoc, add_comm (∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - n - 1), _), add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    · have ha1 : (2 * (m : ℤ) - 4 - 2 * ((m : ℤ) - n)).toNat = (2 * n - 4).toNat := by
        congr 1; ring
      have hb1 : ((m : ℤ) + (n - 2) - 2 - ((m : ℤ) - n)).toNat = (2 * n - 4).toNat := by
        congr 1; ring
      have ha2 : (2 * (m : ℤ) - 3 - 2 * ((m : ℤ) - n)).toNat = (2 * n - 3).toNat := by
        congr 1; ring
      have hb2 : ((m : ℤ) + n - 3 - ((m : ℤ) - n)).toNat = (2 * n - 3).toNat := by
        congr 1; ring
      rw [ha1, hb1, ha2, hb2, Nat.choose_self, Nat.choose_self]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have htop_eq :
          (2 * (m : ℤ) - 3 - 2 * i).toNat = (2 * (m : ℤ) - 4 - 2 * i).toNat + 1 := by
        omega
      have hbot_eq :
          ((m : ℤ) + n - 3 - i).toNat = ((m : ℤ) + (n - 2) - 2 - i).toNat + 1 := by
        omega
      have hbot1_eq :
          ((m : ℤ) + (n - 1) - 2 - i).toNat = ((m : ℤ) + (n - 2) - 2 - i).toNat + 1 := by
        omega
      rw [htop_eq, hbot_eq, hbot1_eq, add_comm, Nat.choose_succ_succ]

/-- Even-to-odd induction step: assuming the closed formula at even crossing number `2 * m`,
the closed formula holds at odd crossing number `2 * m + 1`. -/
theorem sigCount_odd_step_of_even {m : ℕ} (hm : 2 ≤ m)
    (heven : ∀ n : ℤ, sigCount (2 * m) (2 * n) = evenSigSum m n) (n : ℤ) :
    sigCount (2 * m + 1) (2 * n) = (if n = 1 then 1 else 0) + oddSigSum m n := by
  by_cases h2 : 2 ≤ n
  · have hne : n ≠ 1 := by omega
    simp only [hne, ↓reduceIte, zero_add]
    exact sigCount_odd_step_of_even_ge_two hm heven h2
  · by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte, mul_one]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [sigCount_odd_two_eq_four_add_one (by omega) hodd,
        show (4 : ℤ) = 2 * 2 by norm_num,
        sigCount_odd_step_of_even_ge_two hm heven (by omega), oddSigSum_two_eq_one, add_comm]
    · have hle : n ≤ 0 := by omega
      have hne : n ≠ 1 := h1
      simp only [hne, ↓reduceIte, zero_add]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      have hrec := sigCount_rec_odd (c := 2 * m + 1) (by omega) hodd (2 * n)
      have hcsub : 2 * m + 1 - 1 = 2 * m := by omega
      have h1' : 2 * n - 2 = 2 * (n - 1) := by ring
      have h2' : 2 * n - 4 = 2 * (n - 2) := by ring
      have h2ne : (2 * n : ℤ) ≠ 2 := by omega
      rw [hrec, hcsub, h1', h2', heven (n - 1), heven (n - 2)]
      simp only [h2ne, ↓reduceIte, add_zero]
      rw [evenSigSum_def, evenSigSum_def, oddSigSum_def]
      have habs1 : |n - 1| = -(n - 1) := abs_of_nonpos (by omega)
      have habs2 : |n - 2| = -(n - 2) := abs_of_nonpos (by omega)
      have htop1 : (m : ℤ) - |n - 1| - 2 = (m : ℤ) + n - 3 := by rw [habs1]; ring
      have htop2 : (m : ℤ) - |n - 2| - 2 = (m : ℤ) + n - 4 := by rw [habs2]; ring
      have hmin : min ((m : ℤ) + n - 3) ((m : ℤ) - n) = (m : ℤ) + n - 3 := by omega
      rw [htop1, htop2, hmin]
      by_cases hbound : (m : ℤ) + n - 3 < 0
      · have hbound2 : (m : ℤ) + n - 4 < 0 := by omega
        rw [Icc_int_eq_empty hbound, Icc_int_eq_empty hbound2]
        simp
      · have hge : 0 ≤ (m : ℤ) + n - 3 := by omega
        rw [sum_Icc_int_split_right hge, sum_Icc_int_split_right hge]
        have hsub : (m : ℤ) + n - 3 - 1 = (m : ℤ) + n - 4 := by ring
        rw [hsub, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · have hb1 : ((m : ℤ) + (n - 1) - 2 - ((m : ℤ) + n - 3)).toNat = 0 := by omega
          have hb2 : ((m : ℤ) + n - 3 - ((m : ℤ) + n - 3)).toNat = 0 := by omega
          rw [hb1, hb2, Nat.choose_zero_right, Nat.choose_zero_right]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have htop_eq :
              (2 * (m : ℤ) - 3 - 2 * i).toNat = (2 * (m : ℤ) - 4 - 2 * i).toNat + 1 := by
            omega
          have hbot_eq :
              ((m : ℤ) + n - 3 - i).toNat = ((m : ℤ) + (n - 2) - 2 - i).toNat + 1 := by
            omega
          have hbot1_eq :
              ((m : ℤ) + (n - 1) - 2 - i).toNat = ((m : ℤ) + (n - 2) - 2 - i).toNat + 1 := by
            omega
          rw [htop_eq, hbot_eq, hbot1_eq, add_comm, Nat.choose_succ_succ]

/-! ### 4. Closed-Form Binomial Formulas for All Crossing Numbers -/

/-- Closed-form signature count formula for odd crossing numbers `2 * m + 1` (`m ≥ 1`). -/
theorem sigCount_odd_formula {m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    sigCount (2 * m + 1) (2 * n) = (if n = 1 then 1 else 0) + oddSigSum m n := by
  induction m, hm using Nat.le_induction generalizing n with
  | base => exact sigCount_three_eq_oddSigSum n
  | succ k hk ih =>
    have heven : ∀ r : ℤ, sigCount (2 * (k + 1)) (2 * r) = evenSigSum (k + 1) r :=
      sigCount_even_step_of_odd hk ih
    exact sigCount_odd_step_of_even (by omega) heven n

/-- Closed-form signature count formula for even crossing numbers `2 * m` (`m ≥ 2`). -/
theorem sigCount_even_formula {m : ℕ} (hm : 2 ≤ m) (n : ℤ) :
    sigCount (2 * m) (2 * n) =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - |n| - 2),
        Nat.choose (2 * (m : ℤ) - 4 - 2 * i).toNat ((m : ℤ) + n - 2 - i).toNat := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← evenSigSum_def]
  exact sigCount_even_step_of_odd (by omega) (sigCount_odd_formula (by omega)) n

/-- Closed-form signature count formula for odd crossing numbers `2 * m + 1` (`m ≥ 1`)
when `n ≠ 1`. -/
theorem sigCount_odd_formula_ne_one {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : n ≠ 1) :
    sigCount (2 * m + 1) (2 * n) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (min ((m : ℤ) + n - 3) ((m : ℤ) - n)),
        Nat.choose (2 * (m : ℤ) - 3 - 2 * i).toNat ((m : ℤ) + n - 3 - i).toNat := by
  rw [sigCount_odd_formula hm n, oddSigSum_def]
  simp [hn]

/-- Closed-form signature count formula for odd crossing numbers `2 * m + 1` (`m ≥ 1`)
at signature `2` (`n = 1`). -/
theorem sigCount_odd_formula_one {m : ℕ} (hm : 1 ≤ m) :
    sigCount (2 * m + 1) 2 =
      1 + ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - 2),
        Nat.choose (2 * (m : ℤ) - 3 - 2 * i).toNat ((m : ℤ) - 2 - i).toNat := by
  have h := sigCount_odd_formula hm 1
  simp only [mul_one, ↓reduceIte, oddSigSum_def] at h
  rw [h]
  have hmin : min ((m : ℤ) + 1 - 3) ((m : ℤ) - 1) = (m : ℤ) - 2 := by omega
  rw [hmin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  ring

/-! ### 5. Crossing Number 10 Verification -/

/-- Explicit verification of the center column sum `s(10, 0) = 29`. -/
theorem example_ten_zero :
    sigCount 10 0 =
      Nat.choose 6 3 + Nat.choose 4 2 + Nat.choose 2 1 + Nat.choose 0 0 ∧
    sigCount 10 0 = 29 := by
  have h : sigCount 10 0 =
      ∑ i ∈ Finset.Icc (0 : ℤ) (((5 : ℕ) : ℤ) - |(0 : ℤ)| - 2),
        Nat.choose (2 * ((5 : ℕ) : ℤ) - 4 - 2 * i).toNat (((5 : ℕ) : ℤ) + 0 - 2 - i).toNat :=
    sigCount_even_formula (m := 5) (by omega) 0
  have h1 :
      sigCount 10 0 = Nat.choose 6 3 + Nat.choose 4 2 + Nat.choose 2 1 + Nat.choose 0 0 := by
    rw [h]
    decide
  exact ⟨h1, by rw [h1]; decide⟩

/-- Explicit verification of the entire signature-count row for crossing number `10`. -/
theorem example_ten_row :
    sigCount 10 (-6) = 1 ∧ sigCount 10 (-4) = 7 ∧ sigCount 10 (-2) = 20 ∧
    sigCount 10 0 = 29 ∧ sigCount 10 2 = 20 ∧ sigCount 10 4 = 7 ∧ sigCount 10 6 = 1 := by
  have h0 : sigCount 10 0 = 29 := example_ten_zero.2
  have h2 : sigCount 10 2 = 20 := by
    have h := sigCount_even_formula (m := 5) (by omega) 1
    change sigCount 10 2 = _ at h
    rw [h]
    decide
  have h4 : sigCount 10 4 = 7 := by
    have h := sigCount_even_formula (m := 5) (by omega) 2
    change sigCount 10 4 = _ at h
    rw [h]
    decide
  have h6 : sigCount 10 6 = 1 := by
    have h := sigCount_even_formula (m := 5) (by omega) 3
    change sigCount 10 6 = _ at h
    rw [h]
    decide
  have hev : Even 10 := ⟨5, rfl⟩
  have hm2 : sigCount 10 (-2) = 20 := by
    rw [sigCount_even_sym hev (-2), neg_neg, h2]
  have hm4 : sigCount 10 (-4) = 7 := by
    rw [sigCount_even_sym hev (-4), neg_neg, h4]
  have hm6 : sigCount 10 (-6) = 1 := by
    rw [sigCount_even_sym hev (-6), neg_neg, h6]
  exact ⟨hm6, hm4, hm2, h0, h2, h4, h6⟩

/-! ### 6. Ergonomic `Finset.range` and `k`-Indexed Corollaries -/

/-- Natural-number `Finset.range` version of the even crossing-number closed formula. -/
theorem sigCount_even_eq_sum_range {m : ℕ} (hm : 2 ≤ m) (n : ℤ) :
    sigCount (2 * m) (2 * n) =
      ∑ i ∈ Finset.range (m - n.natAbs - 1),
        Nat.choose (2 * m - 4 - 2 * i) ((m : ℤ) + n - 2 - i).toNat := by
  rw [sigCount_even_formula hm n]
  symm
  refine Finset.sum_bij (fun i _ ↦ (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    have habs : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
    omega
  · intro i₁ _ i₂ _ h
    exact Int.ofNat.inj h
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have habs : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
    refine ⟨j.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hj.1⟩
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    omega

/-- Natural-number `Finset.range` closed formula for even crossing numbers and non-positive `n`. -/
theorem sigCount_even_eq_sum_range_of_nonpos {m : ℕ} (hm : 2 ≤ m) {n : ℤ} (hn : n ≤ 0) :
    sigCount (2 * m) (2 * n) =
      ∑ i ∈ Finset.range ((m : ℤ) + n - 1).toNat,
        Nat.choose (2 * m - 4 - 2 * i) ((m : ℤ) + n - 2 - i).toNat := by
  rw [sigCount_even_eq_sum_range hm n]
  have hlen : m - n.natAbs - 1 = ((m : ℤ) + n - 1).toNat := by
    have habs : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
    have hneg : |n| = -n := abs_of_nonpos hn
    omega
  rw [hlen]

/-- Re-indexed closed formula for even crossing numbers over `k ∈ Finset.range (m - 1)`,
corresponding to `k = m - 2 - i`. -/
theorem sigCount_even_eq_sum_k {m : ℕ} (hm : 2 ≤ m) (n : ℤ) :
    sigCount (2 * m) (2 * n) =
      ∑ k ∈ Finset.range (m - 1),
        if 0 ≤ (k : ℤ) + n then Nat.choose (2 * k) ((k : ℤ) + n).toNat else 0 := by
  rw [sigCount_even_eq_sum_range hm n]
  symm
  have hrefl :
      ∑ k ∈ Finset.range (m - 1),
        (if 0 ≤ (k : ℤ) + n then Nat.choose (2 * k) ((k : ℤ) + n).toNat else 0) =
      ∑ i ∈ Finset.range (m - 1),
        (if 0 ≤ ((m - 2 - i : ℕ) : ℤ) + n
          then Nat.choose (2 * (m - 2 - i)) (((m - 2 - i : ℕ) : ℤ) + n).toNat
          else 0) := by
    refine Finset.sum_bij (fun k _ ↦ m - 2 - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_range] at hk₁ hk₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨m - 2 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hkk : m - 2 - (m - 2 - k) = k := by omega
      rw [hkk]
  rw [hrefl]
  have hsub : Finset.range (m - n.natAbs - 1) ⊆ Finset.range (m - 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have habs : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
    have hlo : 0 ≤ ((m - 2 - i : ℕ) : ℤ) + n := by
      have := neg_abs_le n
      omega
    simp only [hlo, ↓reduceIte]
    congr 1
    · omega
    · congr 1; omega
  · intro i hi hni
    rw [Finset.mem_range] at hi hni
    have habs : |n| = (n.natAbs : ℤ) := Int.abs_eq_natAbs n
    split_ifs with hlo
    · refine Nat.choose_eq_zero_of_lt ?_
      have : 0 ≤ n := by
        by_contra hneg
        push Not at hneg
        have hneg' : |n| = -n := abs_of_neg hneg
        omega
      have hpos' : |n| = n := abs_of_nonneg this
      omega
    · rfl

/-- Vanishing of `sigCount (2 * m) (2 * n)` outside the support `|n| ≤ m - 2`. -/
theorem sigCount_even_eq_zero_of_gt {m : ℕ} (hm : 2 ≤ m) {n : ℤ} (hn : m - 2 < n.natAbs) :
    sigCount (2 * m) (2 * n) = 0 := by
  rw [sigCount_even_eq_sum_range hm n]
  have hzero : m - n.natAbs - 1 = 0 := by omega
  rw [hzero, Finset.range_zero, Finset.sum_empty]

end Papers.arxiv_2604_21107
