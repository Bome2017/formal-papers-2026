/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Arrays and Laguerre Polynomial Identities for `\mathbb{B}_n`

Formalization of the recursive integer arrays `s_{n,k}`, `b_{n,r}`, `s_n`, `b_n`, their
recurrence uniqueness theorems, and the Laguerre polynomial / closed-form double-sum identities of
Section 4 in Reginald Koo
and Zhenheng Li, *Enumeration of Upper Triangular Symplectic Renner Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Recursive integer arrays and uniqueness**:
  `recSCount`, `recSCount_def`, `recSCount_succ_eq`, `recSCount_eq_zero_of_lt`, `recSCount_self`,
  `recBCount`, `recBCount_def`, `recSTotal`, `recSTotal_def`, `recSTotal_eq_sum_recSCount`,
  `recBTotal`, `recBTotal_def`, `eq_recBCount_of_recurrence`, `eq_recBCount_of_recurrence'`,
  `eq_recBCount_of_int_recurrence`.
- **Laguerre block polynomials and binomial convolution**:
  `laguerreBlockCoeff`, `laguerreBlockCoeff_def`, `laguerreBlockCoeff_succ`,
  `laguerreBlockPoly`, `laguerreBlockPoly_def`, `coeff_laguerreBlockPoly`,
  `laguerreBlockPoly_eq_laguerre_comp`, `sympSumCoeff`, `sympSumCoeff_def`,
  `sympSumCoeff_succ`, `recSCount_eq_sympSumCoeff`.
- **Closed-form double sums and Laguerre polynomial formulas for `recSTotal` and `recBTotal`**:
  `recSTotal_closed_formula_rat`, `recBTotal_closed_formula_rat`,
  `recBTotal_closed_formula_real`, `recSTotal_eq_laguerre_rat`,
  `recBTotal_eq_laguerre_rat`, `recBTotal_eq_laguerre_real`.

## Source correspondence

- Equation `(8)` (`\label{snk}`, lines 1186–1193): `recSCount`, `recBCount`, `recSTotal`,
  `recBTotal`, `eq_recBCount_of_recurrence`, `eq_recBCount_of_int_recurrence`.
- Theorem `\label{formula:bn}` (lines 1292–1327): `recBTotal_closed_formula_rat`,
  `recBTotal_closed_formula_real`.
- Corollary `\label{coro:LaguerrePolynomial}` (lines 1330–1338): `recBTotal_eq_laguerre_rat`,
  `recBTotal_eq_laguerre_real`.

## Formalization Notes

None (the editorial note referring to the Laguerre OGF as an EGF in the proof of
`\label{formula:bn}` is recorded in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

open PaperLib
open scoped Nat PowerSeries

/-! ### 1. Canonical recursive and closed-form integer arrays -/

/-- Canonical triangular array `recSCount n k = s_{n,k} = b_{n,n-k}` defined by the reversed
recurrence for upper triangular symplectic rook counts. -/
def recSCount : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 3 * recSCount n 0 + 4 * recSCount n 1
  | n + 1, k + 1 =>
    recSCount n k + (4 * (k + 1) + 3) * recSCount n (k + 1) +
      4 * (k + 2) ^ 2 * recSCount n (k + 2)

/-- Definitional unfolding of `recSCount` by pattern matching. -/
theorem recSCount_def (n k : ℕ) :
    recSCount n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => 3 * recSCount n 0 + 4 * recSCount n 1
      | n + 1, k + 1 =>
        recSCount n k + (4 * (k + 1) + 3) * recSCount n (k + 1) +
          4 * (k + 2) ^ 2 * recSCount n (k + 2) := by
  cases n <;> cases k <;> rfl

/-- Base value `recSCount 0 0 = 1`. -/
@[simp, grind =] theorem recSCount_zero_zero : recSCount 0 0 = 1 := rfl

/-- Boundary vanishing `recSCount 0 (k + 1) = 0`. -/
@[simp, grind =] theorem recSCount_zero_succ (k : ℕ) : recSCount 0 (k + 1) = 0 := rfl

/-- Left-edge step recurrence `recSCount (n + 1) 0 = 3 * recSCount n 0 + 4 * recSCount n 1`. -/
@[simp, grind =] theorem recSCount_succ_zero (n : ℕ) :
    recSCount (n + 1) 0 = 3 * recSCount n 0 + 4 * recSCount n 1 := rfl

/-- Interior step recurrence for `recSCount (n + 1) (k + 1)`. -/
@[simp, grind =] theorem recSCount_succ_succ (n k : ℕ) :
    recSCount (n + 1) (k + 1) =
      recSCount n k + (4 * (k + 1) + 3) * recSCount n (k + 1) +
        4 * (k + 2) ^ 2 * recSCount n (k + 2) := rfl

/-- Unified step recurrence for `recSCount (n + 1) k` valid for all `k : ℕ`. -/
theorem recSCount_succ_eq (n k : ℕ) :
    recSCount (n + 1) k =
      (if k = 0 then 0 else recSCount n (k - 1)) +
        (4 * k + 3) * recSCount n k + 4 * (k + 1) ^ 2 * recSCount n (k + 1) := by
  cases k <;> simp

/-- `recSCount n k` vanishes whenever `n < k`. -/
theorem recSCount_eq_zero_of_lt {n k : ℕ} (h : n < k) : recSCount n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ m =>
      simp [ih (by omega : n < m), ih (by omega : n < m + 1), ih (by omega : n < m + 2)]

/-- Diagonal value `recSCount n n = 1` for every `n : ℕ`. -/
@[simp] theorem recSCount_self (n : ℕ) : recSCount n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [ih, recSCount_eq_zero_of_lt (by omega : n < n + 1),
      recSCount_eq_zero_of_lt (by omega : n < n + 2)]

/-- Rank-`r` upper triangular symplectic rook count `b_{n,r} = s_{n, n - r}` for `r ≤ n` and
`0` for `n < r`. -/
def recBCount (n r : ℕ) : ℕ := if r ≤ n then recSCount n (n - r) else 0

/-- Definitional unfolding of `recBCount`. -/
theorem recBCount_def (n r : ℕ) :
    recBCount n r = if r ≤ n then recSCount n (n - r) else 0 := rfl

/-- Evaluation of `recBCount n r` for `r ≤ n`. -/
@[simp, grind =] theorem recBCount_of_le {n r : ℕ} (hr : r ≤ n) :
    recBCount n r = recSCount n (n - r) := by simp [recBCount_def, hr]

/-- Vanishing of `recBCount n r` above the diagonal `n < r`. -/
@[simp, grind =] theorem recBCount_eq_zero_of_lt {n r : ℕ} (hr : n < r) :
    recBCount n r = 0 := by simp [recBCount_def, Nat.not_le_of_gt hr]

/-- Base value `recBCount n 0 = 1` for every `n : ℕ`. -/
theorem recBCount_zero_right (n : ℕ) : recBCount n 0 = 1 := by simp

/-- Reversal identity `recSCount n k = recBCount n (n - k)` for `k ≤ n`. -/
theorem recSCount_eq_recBCount_of_le {n k : ℕ} (hk : k ≤ n) :
    recSCount n k = recBCount n (n - k) := by
  rw [recBCount_of_le (Nat.sub_le n k), Nat.sub_sub_self hk]

/-- Sum of proper symplectic rook counts `s_n = ∑_{r=0}^n b_{n,r}`. -/
def recSTotal (n : ℕ) : ℕ := ∑ r ∈ Finset.range (n + 1), recBCount n r

/-- Definitional unfolding of `recSTotal`. -/
theorem recSTotal_def (n : ℕ) : recSTotal n = ∑ r ∈ Finset.range (n + 1), recBCount n r := rfl

/-- Reindexing `recSTotal n` as the row sum `∑_{k=0}^n recSCount n k`. -/
theorem recSTotal_eq_sum_recSCount (n : ℕ) :
    recSTotal n = ∑ k ∈ Finset.range (n + 1), recSCount n k := by
  rw [recSTotal_def, ← Finset.sum_range_reflect (fun k ↦ recSCount n k) (n + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [recBCount_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), Nat.add_sub_cancel]

/-- Base value `recSTotal 0 = 1`. -/
@[simp] theorem recSTotal_zero : recSTotal 0 = 1 := by simp [recSTotal_def]

/-- Total monoid size `b_n = 1 + s_n` including the identity element. -/
def recBTotal (n : ℕ) : ℕ := 1 + recSTotal n

/-- Definitional unfolding of `recBTotal`. -/
theorem recBTotal_def (n : ℕ) : recBTotal n = 1 + recSTotal n := rfl

/-- Uniqueness of `recBCount`: any sequence `b : ℕ → ℕ → ℕ` with `b 0 0 = 1`, vanishing for
`n < r`, and satisfying the rank recurrence on `1 ≤ n`, `r ≤ n` coincides with `recBCount` on
`r ≤ n`. -/
theorem eq_recBCount_of_recurrence (b : ℕ → ℕ → ℕ)
    (hb0 : b 0 0 = 1) (hb_gt : ∀ n r, n < r → b n r = 0)
    (hrec : ∀ n r, 1 ≤ n → r ≤ n →
      b n r = b (n - 1) r +
        (4 * (n - r) + 3) * (if 1 ≤ r then b (n - 1) (r - 1) else 0) +
        4 * (n - r + 1) ^ 2 * (if 2 ≤ r then b (n - 1) (r - 2) else 0)) :
    ∀ n r, r ≤ n → b n r = recBCount n r := by
  intro n
  induction n with
  | zero => intro r hr; obtain rfl : r = 0 := Nat.le_zero.mp hr; simpa using hb0
  | succ n ih =>
    intro r hr
    rw [hrec (n + 1) r (Nat.succ_pos n) hr, Nat.add_sub_cancel, recBCount_of_le hr]
    have h2 : (if 1 ≤ r then b n (r - 1) else 0) = recSCount n (n + 1 - r) := by
      split_ifs with hr1
      · rw [ih (r - 1) (by omega), recBCount_of_le (by omega),
          show n - (r - 1) = n + 1 - r by omega]
      · obtain rfl : r = 0 := by omega
        exact (recSCount_eq_zero_of_lt (by omega)).symm
    have h3 : (if 2 ≤ r then b n (r - 2) else 0) = recSCount n (n + 1 - r + 1) := by
      split_ifs with hr2
      · rw [ih (r - 2) (by omega), recBCount_of_le (by omega),
          show n - (r - 2) = n + 1 - r + 1 by omega]
      · exact (recSCount_eq_zero_of_lt (by omega)).symm
    have hk : (if n + 1 - r = 0 then 0 else recSCount n (n + 1 - r - 1)) = b n r := by
      split_ifs with hk0
      · obtain rfl : r = n + 1 := by omega
        exact (hb_gt n (n + 1) (Nat.lt_succ_self n)).symm
      · rw [ih r (by omega), recBCount_of_le (by omega), show n + 1 - r - 1 = n - r by omega]
    rw [recSCount_succ_eq n (n + 1 - r), ← hk, h2, h3]

/-- Full-grid uniqueness of `recBCount` for arrays `b : ℕ → ℕ → ℕ` vanishing above `n < r`. -/
theorem eq_recBCount_of_recurrence' (b : ℕ → ℕ → ℕ)
    (hb0 : b 0 0 = 1) (hb_gt : ∀ n r, n < r → b n r = 0)
    (hrec : ∀ n r, 1 ≤ n → r ≤ n →
      b n r = b (n - 1) r +
        (4 * (n - r) + 3) * (if 1 ≤ r then b (n - 1) (r - 1) else 0) +
        4 * (n - r + 1) ^ 2 * (if 2 ≤ r then b (n - 1) (r - 2) else 0)) :
    ∀ n r, b n r = recBCount n r := by
  intro n r
  rcases le_or_gt r n with hle | hlt
  · exact eq_recBCount_of_recurrence b hb0 hb_gt hrec n r hle
  · rw [hb_gt n r hlt, recBCount_eq_zero_of_lt hlt]

/-- Integer-indexed recurrence uniqueness for `recBCount`, matching the paper's convention
`b_{j,k} = 0` when `k < 0` or `j < k`. -/
theorem eq_recBCount_of_int_recurrence (b : ℕ → ℤ → ℕ)
    (hb0 : b 0 0 = 1) (hb_out : ∀ (n : ℕ) (r : ℤ), r < 0 ∨ (n : ℤ) < r → b n r = 0)
    (hrec : ∀ n r : ℕ, 1 ≤ n → r ≤ n →
      b n r = b (n - 1) r +
        (4 * (n - r) + 3) * b (n - 1) ((r : ℤ) - 1) +
        4 * (n - r + 1) ^ 2 * b (n - 1) ((r : ℤ) - 2)) :
    ∀ n r : ℕ, r ≤ n → b n r = recBCount n r := by
  refine eq_recBCount_of_recurrence (fun n r ↦ b n r) hb0 ?_ ?_
  · exact fun n r hnr ↦ hb_out n r (Or.inr (Int.ofNat_lt.mpr hnr))
  · intro n r hn hr
    have h1 : (if 1 ≤ r then b (n - 1) ((r - 1 : ℕ) : ℤ) else 0) = b (n - 1) ((r : ℤ) - 1) := by
      split_ifs with hr1
      · rw [Int.ofNat_sub hr1]; rfl
      · obtain rfl : r = 0 := by omega
        exact (hb_out (n - 1) (-1) (Or.inl (by decide))).symm
    have h2 : (if 2 ≤ r then b (n - 1) ((r - 2 : ℕ) : ℤ) else 0) = b (n - 1) ((r : ℤ) - 2) := by
      split_ifs with hr2
      · rw [Int.ofNat_sub hr2]; rfl
      · exact (hb_out (n - 1) ((r : ℤ) - 2) (Or.inl (by omega))).symm
    rw [h1, h2]; exact hrec n r hn hr

/-! ### 2. Polynomial and Laguerre equivalence -/

/-- Block coefficients `(m.choose k)^2 * (m - k)! * 2^(m - k)` for `k ≤ m` and `0` otherwise. -/
def laguerreBlockCoeff (m k : ℕ) : ℕ :=
  if k ≤ m then m.choose k ^ 2 * (m - k).factorial * 2 ^ (m - k) else 0

/-- Definitional unfolding of `laguerreBlockCoeff`. -/
theorem laguerreBlockCoeff_def (m k : ℕ) :
    laguerreBlockCoeff m k =
      if k ≤ m then m.choose k ^ 2 * (m - k).factorial * 2 ^ (m - k) else 0 := rfl

/-- Evaluation of `laguerreBlockCoeff m k` for `k ≤ m`. -/
@[simp, grind =] theorem laguerreBlockCoeff_of_le {m k : ℕ} (hk : k ≤ m) :
    laguerreBlockCoeff m k = m.choose k ^ 2 * (m - k).factorial * 2 ^ (m - k) := by
  simp [laguerreBlockCoeff_def, hk]

/-- Vanishing of `laguerreBlockCoeff m k` when `m < k`. -/
@[simp, grind =] theorem laguerreBlockCoeff_eq_zero_of_lt {m k : ℕ} (hk : m < k) :
    laguerreBlockCoeff m k = 0 := by simp [laguerreBlockCoeff_def, Nat.not_le_of_gt hk]

private lemma laguerreBlockCoeff_cast_rat {m k : ℕ} (hk : k ≤ m) :
    (laguerreBlockCoeff m k : ℚ) = (m.factorial : ℚ) ^ 2 * (2 : ℚ) ^ (m - k) /
      ((k.factorial : ℚ) ^ 2 * ((m - k).factorial : ℚ)) := by
  rw [laguerreBlockCoeff_of_le hk]
  have hch :
      (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  push_cast; rw [← hch]; field_simp

/-- Three-term step recurrence satisfied by `laguerreBlockCoeff (m + 1) k`. -/
theorem laguerreBlockCoeff_succ (m k : ℕ) :
    laguerreBlockCoeff (m + 1) k =
      (if k = 0 then 0 else laguerreBlockCoeff m (k - 1)) +
        (4 * k + 2) * laguerreBlockCoeff m k +
        4 * (k + 1) ^ 2 * laguerreBlockCoeff m (k + 1) := by
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · rcases eq_or_ne k (m + 1) with rfl | hne
    · simp [Nat.lt_succ_self m, show m < m + 2 by omega]
    · simp [show m + 1 < k by omega, show m < k - 1 by omega, hlt, show m < k + 1 by omega]
  · cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hc1 : (m + 1).succ.choose (m + 1) = m + 2 := Nat.choose_succ_self_right (m + 1)
      have hc2 : m.succ.choose m = m + 1 := Nat.choose_succ_self_right m
      rw [laguerreBlockCoeff_of_le (Nat.le_succ (m + 1)),
        laguerreBlockCoeff_of_le (Nat.le_refl (m + 1)),
        laguerreBlockCoeff_eq_zero_of_lt (Nat.lt_succ_self (m + 1)),
        laguerreBlockCoeff_of_le (Nat.le_succ m), hc1, hc2,
        show (m + 1).succ - (m + 1) = 1 by omega, show m.succ - m = 1 by omega,
        show m + 1 - (m + 1) = 0 by omega]
      simp; ring
  · apply Nat.cast_injective (R := ℚ)
    push_cast
    have hprev : (if k = 0 then (0 : ℚ) else (laguerreBlockCoeff m (k - 1) : ℚ)) =
        (k : ℚ) ^ 2 * ((m.factorial : ℚ) ^ 2 * (2 : ℚ) ^ (m + 1 - k) /
          ((k.factorial : ℚ) ^ 2 * ((m + 1 - k).factorial : ℚ))) := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [laguerreBlockCoeff_cast_rat (by omega), Nat.factorial_succ j,
          show m - j = m + 1 - (j + 1) by omega]
        push_cast
        have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hmkf : ((m + 1 - (j + 1)).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
    rw [hprev, laguerreBlockCoeff_cast_rat (by omega), laguerreBlockCoeff_cast_rat (by omega),
      laguerreBlockCoeff_cast_rat (by omega)]
    have hpow1 : (2 : ℚ) ^ (m + 1 - k) = 2 * (2 : ℚ) ^ (m - k) := by
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
    have hpow2 : (2 : ℚ) ^ (m - k) = 2 * (2 : ℚ) ^ (m - (k + 1)) := by
      rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ']
    have hfac1 : ((m + 1 - k).factorial : ℚ) = ((m : ℚ) + 1 - k) * ((m - k).factorial : ℚ) := by
      rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub (Nat.le_of_lt hgt)]; ring
    have hfac2 : ((m - k).factorial : ℚ) = ((m : ℚ) - k) * ((m - (k + 1)).factorial : ℚ) := by
      rw [show m - k = (m - (k + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : k + 1 ≤ m), Nat.cast_add,
        Nat.cast_one]
      ring
    have hm0_ne : (m : ℚ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hgt.ne')
    have hm1_ne : (m : ℚ) + 1 - k ≠ 0 := by
      have : (k : ℚ) < m := by exact_mod_cast hgt
      linarith
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkf1 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have hm1f : ((m - (k + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - (k + 1)))
    have hm0f : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hmk1f : ((m + 1 - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - k))
    rw [Nat.factorial_succ m, Nat.factorial_succ k]
    push_cast
    rw [hpow1, hpow2, hfac1, hfac2]
    field_simp; ring

/-- Polynomial generating the `m`-th Laguerre block coefficients:
`laguerreBlockPoly m = ∑_{k=0}^m laguerreBlockCoeff m k * X^k ∈ ℚ[X]`. -/
noncomputable def laguerreBlockPoly (m : ℕ) : Polynomial ℚ :=
  ∑ l ∈ Finset.range (m + 1), Polynomial.C (laguerreBlockCoeff m l : ℚ) * Polynomial.X ^ l

/-- Definitional unfolding of `laguerreBlockPoly`. -/
theorem laguerreBlockPoly_def (m : ℕ) :
    laguerreBlockPoly m =
      ∑ l ∈ Finset.range (m + 1), Polynomial.C (laguerreBlockCoeff m l : ℚ) * Polynomial.X ^ l :=
  rfl

/-- The `l`-th coefficient of `laguerreBlockPoly m` is `(laguerreBlockCoeff m l : ℚ)`. -/
@[simp, grind =] theorem coeff_laguerreBlockPoly (m l : ℕ) :
    (laguerreBlockPoly m).coeff l = (laguerreBlockCoeff m l : ℚ) := by
  rw [laguerreBlockPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hlm : l ≤ m
  · simp [hlm]
  · simp [laguerreBlockCoeff_eq_zero_of_lt (Nat.lt_of_not_ge hlm), hlm]

/-- Laguerre polynomial equivalence: `laguerreBlockPoly m = m! * 2^m * L_m(-X / 2)` in `ℚ[X]`. -/
theorem laguerreBlockPoly_eq_laguerre_comp (m : ℕ) :
    laguerreBlockPoly m =
      Polynomial.C ((m.factorial : ℚ) * 2 ^ m) *
        (Polynomial.laguerre m).comp (-Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
  rw [laguerreBlockPoly_def, Polynomial.laguerre_def]
  have hcomp :
      (∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : ℚ) ^ k * (m.choose k : ℚ) / (k.factorial : ℚ)) *
            Polynomial.X ^ k).comp
        (-Polynomial.C (1 / 2 : ℚ) * Polynomial.X) =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℚ) ^ k * (m.choose k : ℚ) / (k.factorial : ℚ) *
          (-1 / 2 : ℚ) ^ k) * Polynomial.X ^ k := by
    change (Polynomial.compRingHom (-Polynomial.C (1 / 2 : ℚ) * Polynomial.X)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, Polynomial.coe_compRingHom_apply, Polynomial.C_comp,
      Polynomial.X_comp]
    rw [show -Polynomial.C (1 / 2 : ℚ) * Polynomial.X =
      Polynomial.C (-1 / 2 : ℚ) * Polynomial.X by rw [← map_neg]; norm_num,
      mul_pow, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul]
  rw [hcomp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [laguerreBlockCoeff_of_le hkm]
  have hch :
      (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hpow2 : (2 : ℚ) ^ m = (2 : ℚ) ^ (m - k) * (2 : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hneg : (-1 / 2 : ℚ) ^ k = (-1 : ℚ) ^ k / (2 : ℚ) ^ k := by
    rw [neg_div, neg_pow, one_div, inv_pow, div_eq_mul_inv]
  have hsign : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  push_cast; rw [hneg, hpow2, ← hch]; field_simp; rw [hsign]; ring

/-- Binomial convolution of `laguerreBlockCoeff m k`:
`sympSumCoeff n k = ∑_{m=0}^n n.choose m * laguerreBlockCoeff m k`. -/
def sympSumCoeff (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), n.choose m * laguerreBlockCoeff m k

/-- Definitional unfolding of `sympSumCoeff`. -/
theorem sympSumCoeff_def (n k : ℕ) :
    sympSumCoeff n k = ∑ m ∈ Finset.range (n + 1), n.choose m * laguerreBlockCoeff m k := rfl

/-- Step recurrence for `sympSumCoeff (n + 1) k` matching `recSCount_succ_eq`. -/
theorem sympSumCoeff_succ (n k : ℕ) :
    sympSumCoeff (n + 1) k =
      (if k = 0 then 0 else sympSumCoeff n (k - 1)) +
        (4 * k + 3) * sympSumCoeff n k + 4 * (k + 1) ^ 2 * sympSumCoeff n (k + 1) := by
  rw [sympSumCoeff_def, Finset.sum_range_succ']
  simp_rw [Nat.choose_succ_succ, add_mul]
  rw [Finset.sum_add_distrib]
  have htail :
      (∑ m ∈ Finset.range (n + 1), n.choose (m + 1) * laguerreBlockCoeff (m + 1) k) +
          (n + 1).choose 0 * laguerreBlockCoeff 0 k =
        sympSumCoeff n k := by
    rw [show (n + 1).choose 0 = n.choose 0 by simp,
      ← Finset.sum_range_succ' (fun m ↦ n.choose m * laguerreBlockCoeff m k) (n + 1),
      Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp [sympSumCoeff_def]
  have hhead :
      ∑ m ∈ Finset.range (n + 1), n.choose m * laguerreBlockCoeff (m + 1) k =
        (if k = 0 then 0 else sympSumCoeff n (k - 1)) +
          (4 * k + 2) * sympSumCoeff n k + 4 * (k + 1) ^ 2 * sympSumCoeff n (k + 1) := by
    simp_rw [laguerreBlockCoeff_succ, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 :
        (∑ m ∈ Finset.range (n + 1),
            n.choose m * if k = 0 then 0 else laguerreBlockCoeff m (k - 1)) =
          if k = 0 then 0 else sympSumCoeff n (k - 1) := by
      split_ifs with hk <;> simp [sympSumCoeff_def]
    have h2 :
        (∑ m ∈ Finset.range (n + 1), n.choose m * ((4 * k + 2) * laguerreBlockCoeff m k)) =
          (4 * k + 2) * sympSumCoeff n k := by
      rw [sympSumCoeff_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have h3 :
        (∑ m ∈ Finset.range (n + 1),
            n.choose m * (4 * (k + 1) ^ 2 * laguerreBlockCoeff m (k + 1))) =
          4 * (k + 1) ^ 2 * sympSumCoeff n (k + 1) := by
      rw [sympSumCoeff_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h1, h2, h3]
  rw [add_assoc, htail, hhead]; ring

/-- Equality `recSCount n k = sympSumCoeff n k` for all `n, k : ℕ`. -/
theorem recSCount_eq_sympSumCoeff (n k : ℕ) : recSCount n k = sympSumCoeff n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [sympSumCoeff_def]
  | succ n ih =>
    rw [recSCount_succ_eq, sympSumCoeff_succ, ih k, ih (k + 1)]
    cases k <;> simp [ih]

/-- Closed-form double sum over `ℚ` for `recSTotal n`. -/
theorem recSTotal_closed_formula_rat (n : ℕ) :
    (recSTotal n : ℚ) =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose k : ℚ) * (k.choose l : ℚ) *
          ((2 : ℚ) ^ k * (k.factorial : ℚ) / ((2 : ℚ) ^ l * (l.factorial : ℚ))) := by
  rw [recSTotal_eq_sum_recSCount]
  simp_rw [recSCount_eq_sympSumCoeff, sympSumCoeff_def, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hsum :
      ∑ l ∈ Finset.range (n + 1), (laguerreBlockCoeff m l : ℚ) =
        ∑ l ∈ Finset.range (m + 1), (laguerreBlockCoeff m l : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun l _ hl ↦ ?_
    rw [Finset.mem_range] at hl
    simp [laguerreBlockCoeff_eq_zero_of_lt (by omega : m < l)]
  rw [hsum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [laguerreBlockCoeff_of_le hlm]
  have hch :
      (m.choose l : ℚ) * (l.factorial : ℚ) * ((m - l).factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlm
  have hpow : (2 : ℚ) ^ m = (2 : ℚ) ^ (m - l) * (2 : ℚ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hlm]
  have hlf : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have h2l : (2 : ℚ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  push_cast; rw [hpow, ← hch]; field_simp

/-- Closed-form double sum over `ℚ` for `recBTotal n`. -/
theorem recBTotal_closed_formula_rat (n : ℕ) :
    (recBTotal n : ℚ) =
      1 + ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose k : ℚ) * (k.choose l : ℚ) *
          ((2 : ℚ) ^ k * (k.factorial : ℚ) / ((2 : ℚ) ^ l * (l.factorial : ℚ))) := by
  rw [recBTotal_def, Nat.cast_add, Nat.cast_one, recSTotal_closed_formula_rat]

/-- Closed-form double sum over `ℝ` for `recBTotal n`. -/
theorem recBTotal_closed_formula_real (n : ℕ) :
    (recBTotal n : ℝ) =
      1 + ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
        (n.choose k : ℝ) * (k.choose l : ℝ) *
          ((2 : ℝ) ^ k * (k.factorial : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ))) := by
  have hq := congrArg (algebraMap ℚ ℝ) (recBTotal_closed_formula_rat n)
  simpa only [map_add, map_one, map_sum, map_mul, map_div₀, map_pow, map_natCast, map_ofNat,
    RingHom.map_rat_algebraMap] using hq

/-- Laguerre polynomial representation over `ℚ` for `recSTotal n`. -/
theorem recSTotal_eq_laguerre_rat (n : ℕ) :
    (recSTotal n : ℚ) =
      (n.factorial : ℚ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℚ) ^ k / ((n - k).factorial : ℚ) * (Polynomial.laguerre k).eval (-1 / 2 : ℚ) := by
  rw [recSTotal_eq_sum_recSCount]
  simp_rw [recSCount_eq_sympSumCoeff, sympSumCoeff_def, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.mul_sum]
  have hpoly :
      ∑ x ∈ Finset.range (n + 1), (laguerreBlockCoeff k x : ℚ) = (laguerreBlockPoly k).eval 1 := by
    rw [laguerreBlockPoly_def, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkn 1)) fun l _ hl ↦ ?_
    rw [Finset.mem_range] at hl
    simp [laguerreBlockCoeff_eq_zero_of_lt (by omega : k < l)]
  rw [hpoly, laguerreBlockPoly_eq_laguerre_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_X, mul_one]
  have hch :
      (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnkf : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← hch]; field_simp

/-- Laguerre polynomial representation over `ℚ` for `recBTotal n`. -/
theorem recBTotal_eq_laguerre_rat (n : ℕ) :
    (recBTotal n : ℚ) =
      1 + (n.factorial : ℚ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℚ) ^ k / ((n - k).factorial : ℚ) * (Polynomial.laguerre k).eval (-1 / 2 : ℚ) := by
  rw [recBTotal_def, Nat.cast_add, Nat.cast_one, recSTotal_eq_laguerre_rat]

/-- Laguerre polynomial representation over `ℝ` for `recBTotal n` via `Polynomial.aeval`. -/
theorem recBTotal_eq_laguerre_real (n : ℕ) :
    (recBTotal n : ℝ) =
      1 + (n.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          (2 : ℝ) ^ k / ((n - k).factorial : ℝ) *
            Polynomial.aeval (-1 / 2 : ℝ) (Polynomial.laguerre k) := by
  have hq := congrArg (algebraMap ℚ ℝ) (recBTotal_eq_laguerre_rat n)
  have haeval : ∀ k : ℕ, Polynomial.aeval (-1 / 2 : ℝ) (Polynomial.laguerre k) =
      algebraMap ℚ ℝ ((Polynomial.laguerre k).eval (-1 / 2 : ℚ)) := fun k ↦ by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Algebra.smul_def]
  simpa only [map_add, map_one, map_mul, map_sum, map_div₀, map_pow, map_natCast, map_ofNat,
    haeval] using hq

end Papers.arxiv_2610_05396
