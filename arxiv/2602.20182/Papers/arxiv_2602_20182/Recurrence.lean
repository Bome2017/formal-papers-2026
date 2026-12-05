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

public import Papers.arxiv_2602_20182.RecursiveStructure
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Set.Card

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Counting Function, 2-Adic Valuation, and Parity Recurrences

This module formalizes the P-position counting function, 2-adic valuation, and Lemma 4.1 in
Section 4 (*Enumeration of P-Positions*) of Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida,
*"Recursive Patterns in the Chocolate Game"* (`arXiv:2602.20182`), together with the counting
consequence of the binary block decomposition from Section 3.4, proved in Lean under standard Lean
axioms.

## Mathematical Overview

1. **Counting Function `pCount` and 2-Adic Valuation `twoVal`**:
   - `pCount m = (pPositions m m).ncard` counts the number of P-positions `g(m) = # P_{m,m}` in
     the `m × m` square chocolate game `C_{m,m}`.
   - `twoVal x = x.factorization 2` (equal to `padicValNat 2 x`, `twoVal_eq_padicValNat`) gives
     the 2-adic valuation `u(x)` of `x` (the largest `k` such that `2 ^ k ∣ x` for `x > 0`).

2. **Parity Recurrence (Lemma 4.1) and Binary Decomposition Count**:
   - Even boards satisfy `pCount (2 * m) = 4 * pCount m` via the fourfold block constancy of
     `squareValue` under doubling, yielding `pCount (2 ^ k) = 4 ^ k`.
   - Odd boards `(2 * m + 1) × (2 * m + 1)` decompose by coordinate parity into odd-odd and
     even-even P-position blocks (while mixed-parity blocks have nonzero cell values), giving
     `pCount (2 * m + 1) = pCount m + pCount (m + 1)`.
   - By disjointness of the five blocks in `pPositions_decomposition`, `m = 2 ^ p + s` (`s < 2 ^ p`)
     satisfies `pCount (2 ^ p + s) = 4 * pCount s + pCount (2 ^ p - s)`.

## Main declarations

- `Papers.arxiv_2602_20182.pCount`, `Papers.arxiv_2602_20182.pCount_def`,
  `Papers.arxiv_2602_20182.pCount_zero`, `Papers.arxiv_2602_20182.pCount_one`,
  `Papers.arxiv_2602_20182.pCount_eq_card_filter`, `Papers.arxiv_2602_20182.pCount_pos`
- `Papers.arxiv_2602_20182.twoVal`, `Papers.arxiv_2602_20182.twoVal_def`,
  `Papers.arxiv_2602_20182.twoVal_eq_padicValNat`,
  `Papers.arxiv_2602_20182.pow_twoVal_dvd`,
  `Papers.arxiv_2602_20182.not_pow_succ_twoVal_dvd`,
  `Papers.arxiv_2602_20182.twoVal_eq_iff`,
  `Papers.arxiv_2602_20182.twoVal_two_mul`,
  `Papers.arxiv_2602_20182.twoVal_two_mul_add_one`,
  `Papers.arxiv_2602_20182.twoVal_two_pow_mul`
- `Papers.arxiv_2602_20182.cellValue_two_mul_add_one_odd_odd`,
  `Papers.arxiv_2602_20182.cellValue_two_mul_add_one_even_even`,
  `Papers.arxiv_2602_20182.cellValue_two_mul_add_one_odd_even_ne_zero`,
  `Papers.arxiv_2602_20182.cellValue_two_mul_add_one_even_odd_ne_zero`
- `Papers.arxiv_2602_20182.pCount_two_mul`,
  `Papers.arxiv_2602_20182.pCount_two_mul_add_one`,
  `Papers.arxiv_2602_20182.pCount_two_mul_all`,
  `Papers.arxiv_2602_20182.pCount_two_mul_add_one_all`,
  `Papers.arxiv_2602_20182.pCount_pow_two`,
  `Papers.arxiv_2602_20182.pCount_two_pow_mul`,
  `Papers.arxiv_2602_20182.pCount_two_pow_add`

## Source correspondence

- `main.tex` (Section 4, lines 361–427; Section 3.4, lines 287–360):
  - Counting function `g(m)` and 2-adic valuation `u(x)` (lines 364–370): `pCount`, `twoVal`,
    `twoVal_eq_padicValNat`, `pow_twoVal_dvd`, `not_pow_succ_twoVal_dvd`, `twoVal_eq_iff`,
    `twoVal_two_mul`, `twoVal_two_mul_add_one`.
  - Lemma 4.1 (`\label{lem:recurrence}`, lines 372–427): `pCount_two_mul`,
    `pCount_two_mul_add_one`, `pCount_two_mul_all`, `pCount_two_mul_add_one_all`,
    `pCount_pow_two`.
  - Binary block count from Theorem 3.4: `pCount_two_pow_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

open Function Set

/-! ### Private Bitwise Helpers -/

section Helpers

private lemma testBit_two_mul_add (b : Bool) (a k : ℕ) :
    (2 * a + b.toNat).testBit k = match k with
      | 0 => b
      | k + 1 => a.testBit k := by
  cases k with
  | zero => cases b <;> simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_succ]
    cases b
    · simp
    · simp [show (2 * a + 1) / 2 = a by omega]

private lemma two_mul_xor_two_mul (a b : ℕ) :
    (2 * a) ^^^ (2 * b) = 2 * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := testBit_two_mul_add false a k
  have h2 := testBit_two_mul_add false b k
  have h3 := testBit_two_mul_add false (a ^^^ b) k
  simp only [Bool.toNat_false, add_zero] at h1 h2 h3
  rw [Nat.testBit_xor, h1, h2, h3]
  cases k <;> simp

private lemma two_mul_add_one_xor_two_mul_add_one (a b : ℕ) :
    (2 * a + 1) ^^^ (2 * b + 1) = 2 * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := testBit_two_mul_add true a k
  have h2 := testBit_two_mul_add true b k
  have h3 := testBit_two_mul_add false (a ^^^ b) k
  simp only [Bool.toNat_true, Bool.toNat_false, add_zero] at h1 h2 h3
  rw [Nat.testBit_xor, h1, h2, h3]
  cases k <;> simp

private lemma two_mul_xor_two_mul_add_one (a b : ℕ) :
    (2 * a) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := testBit_two_mul_add false a k
  have h2 := testBit_two_mul_add true b k
  have h3 := testBit_two_mul_add true (a ^^^ b) k
  simp only [Bool.toNat_true, Bool.toNat_false, add_zero] at h1 h2 h3
  rw [Nat.testBit_xor, h1, h2, h3]
  cases k <;> simp

private lemma two_mul_add_one_xor_two_mul (a b : ℕ) :
    (2 * a + 1) ^^^ (2 * b) = 2 * (a ^^^ b) + 1 := by
  rw [Nat.xor_comm, two_mul_xor_two_mul_add_one, Nat.xor_comm]

private lemma xor_mod_two (a b : ℕ) : (a ^^^ b) % 2 = (a + b) % 2 := by
  rcases Nat.even_or_odd a with ⟨a', rfl⟩ | ⟨a', rfl⟩ <;>
    rcases Nat.even_or_odd b with ⟨b', rfl⟩ | ⟨b', rfl⟩
  · rw [show a' + a' = 2 * a' by ring, show b' + b' = 2 * b' by ring, two_mul_xor_two_mul]
    omega
  · rw [show a' + a' = 2 * a' by ring, two_mul_xor_two_mul_add_one]
    omega
  · rw [show b' + b' = 2 * b' by ring, two_mul_add_one_xor_two_mul]
    omega
  · rw [two_mul_add_one_xor_two_mul_add_one]
    omega

private lemma xor4_ne_zero_of_sum_odd {a b c d : ℕ} (h : (a + b + c + d) % 2 = 1) :
    a ^^^ b ^^^ c ^^^ d ≠ 0 := by
  intro h0
  have hmod : (a ^^^ b ^^^ c ^^^ d) % 2 = (a + b + c + d) % 2 := by
    rw [xor_mod_two, Nat.add_mod (a ^^^ b ^^^ c) d 2, xor_mod_two,
      Nat.add_mod (a ^^^ b) c 2, xor_mod_two]
    omega
  omega

end Helpers

/-! ### 1. Counting Function `pCount` and 2-Adic Valuation `twoVal` -/

section CountingAndValuation

/-- The number `g(m) = # P_{m,m}` of P-positions in the `m × m` square chocolate game. -/
noncomputable def pCount (m : ℕ) : ℕ :=
  (pPositions m m).ncard

/-- Definitional unfolding of `pCount`. -/
lemma pCount_def (m : ℕ) : pCount m = (pPositions m m).ncard := rfl

/-- Finite filter cardinality formula for `pCount m`: `pCount m` equals the number of grid cells
`(i, j) ∈ {1, ..., m} × {1, ..., m}` with `cellValue m m i j = 0`. -/
theorem pCount_eq_card_filter (m : ℕ) :
    pCount m =
      ((Finset.Icc 1 (m : ℤ) ×ˢ Finset.Icc 1 (m : ℤ)).filter
        fun p ↦ cellValue m m p.1 p.2 = 0).card := by
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc 1 (m : ℤ) ×ˢ Finset.Icc 1 (m : ℤ)).filter fun p ↦ cellValue m m p.1 p.2 = 0
  have hset : pPositions m m = (S : Set (ℤ × ℤ)) := by
    ext ⟨i, j⟩
    simp only [S, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · intro hp
      have hb := pPositions_subset_board m m hp
      have hcell := (mem_pPositions_iff hb).mp hp
      rw [mem_board_iff] at hb
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hcell⟩
    · rintro ⟨⟨⟨hi1, him⟩, ⟨hj1, hjm⟩⟩, hcell⟩
      have hb : (i, j) ∈ board m m := mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩
      exact (mem_pPositions_iff hb).mpr hcell
  rw [pCount_def, hset, Set.ncard_coe_finset]

/-- The `0 × 0` board has `0` P-positions. -/
@[simp, grind =]
theorem pCount_zero : pCount 0 = 0 := by
  rw [pCount_eq_card_filter]
  decide

/-- The `1 × 1` board has `1` P-position. -/
@[simp, grind =]
theorem pCount_one : pCount 1 = 1 := by
  rw [pCount_eq_card_filter]
  decide

/-- Every positive-size square board `C_{m,m}` (`0 < m`) has at least one P-position. -/
theorem pCount_pos {m : ℕ} (hm : 0 < m) : 0 < pCount m := by
  rw [pCount_def, Set.ncard_pos (pPositions_finite m m)]
  exact ⟨(1, 1), mem_pPositions_diag le_rfl (by exact_mod_cast hm)⟩

/-- The 2-adic valuation `u(x)` of a natural number `x`, defined as the exponent of `2` in the
prime factorization of `x`. -/
def twoVal (x : ℕ) : ℕ :=
  x.factorization 2

/-- Definitional unfolding of `twoVal`. -/
lemma twoVal_def (x : ℕ) : twoVal x = x.factorization 2 := rfl

/-- Compatibility between `twoVal` and Mathlib's canonical `padicValNat 2`. -/
theorem twoVal_eq_padicValNat (x : ℕ) : twoVal x = padicValNat 2 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [twoVal_def, padicValNat, Nat.maxPowDvdDiv]
  · refine le_antisymm ?_ ?_
    · rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) hx, twoVal_def]
      exact Nat.ordProj_dvd x 2
    · rw [twoVal_def, ← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx,
        Nat.pow_dvd_iff_le_multiplicity (by decide) hx, ← Nat.padicValNat_def]

/-- `2 ^ twoVal x` divides `x` for every natural number `x`. -/
theorem pow_twoVal_dvd (x : ℕ) : 2 ^ twoVal x ∣ x := by
  rw [twoVal_def]
  exact Nat.ordProj_dvd x 2

/-- For every positive integer `x`, `2 ^ (twoVal x + 1)` does not divide `x`. -/
theorem not_pow_succ_twoVal_dvd {x : ℕ} (hx : 0 < x) : ¬ 2 ^ (twoVal x + 1) ∣ x := by
  rw [twoVal_def, Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx.ne']
  omega

/-- Maximality characterization of `twoVal x` for positive integers `x`: `twoVal x = k` if and
only if `2 ^ k ∣ x` and `¬ 2 ^ (k + 1) ∣ x`. -/
theorem twoVal_eq_iff {x k : ℕ} (hx : 0 < x) :
    twoVal x = k ↔ 2 ^ k ∣ x ∧ ¬ 2 ^ (k + 1) ∣ x := by
  rw [twoVal_def, Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx.ne',
    Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx.ne']
  omega

/-- The 2-adic valuation of `0` is `0` by convention. -/
@[simp, grind =]
theorem twoVal_zero : twoVal 0 = 0 := by
  simp [twoVal_def]

/-- The 2-adic valuation of `1` is `0`. -/
@[simp, grind =]
theorem twoVal_one : twoVal 1 = 0 := by
  simp [twoVal_def]

/-- Doubling a positive integer increments its 2-adic valuation by `1`. -/
theorem twoVal_two_mul {x : ℕ} (hx : 0 < x) : twoVal (2 * x) = twoVal x + 1 := by
  rw [twoVal_eq_iff (by omega)]
  refine ⟨?_, ?_⟩
  · rw [pow_succ']
    exact mul_dvd_mul_left 2 (pow_twoVal_dvd x)
  · rw [pow_succ']
    intro hdvd
    exact not_pow_succ_twoVal_dvd hx ((mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hdvd)

/-- Every odd positive integer `2 * x + 1` has 2-adic valuation `0`. -/
@[simp, grind =]
theorem twoVal_two_mul_add_one (x : ℕ) : twoVal (2 * x + 1) = 0 := by
  rw [twoVal_eq_iff (by omega)]
  exact ⟨one_dvd _, by omega⟩

/-- Multiplicativity of `twoVal` on powers of `2`: for `0 < q`,
`twoVal (2 ^ r * q) = r + twoVal q`. -/
theorem twoVal_two_pow_mul (r : ℕ) {q : ℕ} (hq : 0 < q) :
    twoVal (2 ^ r * q) = r + twoVal q := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, twoVal_two_mul (by positivity), ih]
    omega

end CountingAndValuation

/-! ### 2. Parity Recurrence for `pCount` -/

section ParityRecurrence

/-- Odd-odd parity block of `cellValue` on `(2 * m + 1) × (2 * m + 1)`:
`cellValue (2 * m + 1) (2 * m + 1) (2 * i - 1) (2 * j - 1) = 2 * cellValue (m + 1) (m + 1) i j`.
-/
theorem cellValue_two_mul_add_one_odd_odd {m : ℕ} {i j : ℤ} (hi1 : 1 ≤ i) (him : i ≤ m + 1)
    (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    cellValue (2 * m + 1) (2 * m + 1) (2 * i - 1) (2 * j - 1) =
      2 * cellValue (m + 1) (m + 1) i j := by
  set a := (i - 1).toNat
  set b := (j - 1).toNat
  set c := (((m + 1 : ℕ) : ℤ) - i).toNat
  set d := (((m + 1 : ℕ) : ℤ) - j).toNat
  have ha : (2 * i - 1 - 1).toNat = 2 * a := by omega
  have hb : (2 * j - 1 - 1).toNat = 2 * b := by omega
  have hc : (((2 * m + 1 : ℕ) : ℤ) - (2 * i - 1)).toNat = 2 * c := by omega
  have hd : (((2 * m + 1 : ℕ) : ℤ) - (2 * j - 1)).toNat = 2 * d := by omega
  simp only [cellValue_def, ha, hb, hc, hd]
  rw [two_mul_xor_two_mul, two_mul_xor_two_mul, two_mul_xor_two_mul]

/-- Even-even parity block of `cellValue` on `(2 * m + 1) × (2 * m + 1)`:
`cellValue (2 * m + 1) (2 * m + 1) (2 * i) (2 * j) = 2 * cellValue m m i j`. -/
theorem cellValue_two_mul_add_one_even_even {m : ℕ} {i j : ℤ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    cellValue (2 * m + 1) (2 * m + 1) (2 * i) (2 * j) = 2 * cellValue m m i j := by
  set a := (i - 1).toNat
  set b := (j - 1).toNat
  set c := ((m : ℤ) - i).toNat
  set d := ((m : ℤ) - j).toNat
  have ha : (2 * i - 1).toNat = 2 * a + 1 := by omega
  have hb : (2 * j - 1).toNat = 2 * b + 1 := by omega
  have hc : (((2 * m + 1 : ℕ) : ℤ) - 2 * i).toNat = 2 * c + 1 := by omega
  have hd : (((2 * m + 1 : ℕ) : ℤ) - 2 * j).toNat = 2 * d + 1 := by omega
  simp only [cellValue_def, ha, hb, hc, hd]
  rw [two_mul_add_one_xor_two_mul_add_one, two_mul_xor_two_mul_add_one,
    two_mul_add_one_xor_two_mul_add_one]

/-- Odd-even parity block of `cellValue` on `(2 * m + 1) × (2 * m + 1)`:
`cellValue (2 * m + 1) (2 * m + 1) (2 * i - 1) (2 * j) ≠ 0` for `1 ≤ i ≤ m + 1` and `1 ≤ j ≤ m`.
-/
theorem cellValue_two_mul_add_one_odd_even_ne_zero {m : ℕ} {i j : ℤ}
    (hi1 : 1 ≤ i) (him : i ≤ m + 1) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    cellValue (2 * m + 1) (2 * m + 1) (2 * i - 1) (2 * j) ≠ 0 := by
  have hsum_eq : (i - 1).toNat + (j - 1).toNat + (((m + 1 : ℕ) : ℤ) - i).toNat +
      ((m : ℤ) - j).toNat = 2 * m - 1 := by omega
  set a := (i - 1).toNat
  set b := (j - 1).toNat
  set c := (((m + 1 : ℕ) : ℤ) - i).toNat
  set d := ((m : ℤ) - j).toNat
  have ha : (2 * i - 1 - 1).toNat = 2 * a := by omega
  have hb : (2 * j - 1).toNat = 2 * b + 1 := by omega
  have hc : (((2 * m + 1 : ℕ) : ℤ) - (2 * i - 1)).toNat = 2 * c := by omega
  have hd : (((2 * m + 1 : ℕ) : ℤ) - 2 * j).toNat = 2 * d + 1 := by omega
  have hsum : (a + b + c + d) % 2 = 1 := by
    rw [hsum_eq]
    omega
  rw [cellValue_def, ha, hb, hc, hd, two_mul_xor_two_mul_add_one, two_mul_add_one_xor_two_mul,
    two_mul_add_one_xor_two_mul_add_one]
  exact mul_ne_zero (by decide) (xor4_ne_zero_of_sum_odd hsum)

/-- Even-odd parity block of `cellValue` on `(2 * m + 1) × (2 * m + 1)`:
`cellValue (2 * m + 1) (2 * m + 1) (2 * i) (2 * j - 1) ≠ 0` for `1 ≤ i ≤ m` and `1 ≤ j ≤ m + 1`.
-/
theorem cellValue_two_mul_add_one_even_odd_ne_zero {m : ℕ} {i j : ℤ}
    (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    cellValue (2 * m + 1) (2 * m + 1) (2 * i) (2 * j - 1) ≠ 0 := by
  rw [cellValue_symm_swap]
  exact cellValue_two_mul_add_one_odd_even_ne_zero hj1 hjm hi1 him

/-- **Parity Recurrence (Even Case).** For any positive integer `m`,
`pCount (2 * m) = 4 * pCount m`. -/
theorem pCount_two_mul {m : ℕ} (hm : 0 < m) : pCount (2 * m) = 4 * pCount m := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
  let f₀₀ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1 - 1, 2 * p.2 - 1)
  let f₀₁ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1 - 1, 2 * p.2)
  let f₁₀ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1, 2 * p.2 - 1)
  let f₁₁ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1, 2 * p.2)
  have hf₀₀ : Injective f₀₀ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    dsimp only [f₀₀] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hf₀₁ : Injective f₀₁ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    dsimp only [f₀₁] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hf₁₀ : Injective f₁₀ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    dsimp only [f₁₀] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hf₁₁ : Injective f₁₁ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    dsimp only [f₁₁] at h1 h2
    exact Prod.ext (by omega) (by omega)
  let S := pPositions (k + 1) (k + 1)
  have hfin : S.Finite := pPositions_finite (k + 1) (k + 1)
  have hpart : pPositions (2 * (k + 1)) (2 * (k + 1)) =
      (f₀₀ '' S) ∪ (f₀₁ '' S) ∪ (f₁₀ '' S) ∪ (f₁₁ '' S) := by
    ext ⟨I, J⟩
    simp only [Set.mem_union, Set.mem_image, Prod.exists, S, f₀₀, f₀₁, f₁₀, f₁₁]
    constructor
    · intro hIJ
      have hB := mem_board_iff.mp (pPositions_subset_board (2 * (k + 1)) (2 * (k + 1)) hIJ)
      have hsq := (mem_pPositions_sq_iff_squareValue_eq_zero hB).mp hIJ
      dsimp only at hB
      rcases Int.even_or_odd I with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases Int.even_or_odd J with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hi1 : 1 ≤ i := by omega
        have him : i ≤ k + 1 := by omega
        have hj1 : 1 ≤ j := by omega
        have hjm : j ≤ k + 1 := by omega
        have hd := (squareValue_doubling hi1 him hj1 hjm).1
        rw [show i + i = 2 * i by omega, show j + j = 2 * j by omega] at hsq
        have hij : (i, j) ∈ pPositions (k + 1) (k + 1) :=
          (mem_pPositions_sq_iff_squareValue_eq_zero
            (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr (hd.symm.trans hsq)
        exact .inr ⟨i, j, hij, Prod.ext (by omega) (by omega)⟩
      · have hi1 : 1 ≤ i := by omega
        have him : i ≤ k + 1 := by omega
        have hj1 : 1 ≤ j + 1 := by omega
        have hjm : j + 1 ≤ k + 1 := by omega
        have hd := (squareValue_doubling hi1 him hj1 hjm).2.2.1
        rw [show i + i = 2 * i by omega, show 2 * j + 1 = 2 * (j + 1) - 1 by omega] at hsq
        have hij : (i, j + 1) ∈ pPositions (k + 1) (k + 1) :=
          (mem_pPositions_sq_iff_squareValue_eq_zero
            (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr (hd.symm.trans hsq)
        exact .inl (.inr ⟨i, j + 1, hij, Prod.ext (by omega) (by omega)⟩)
      · have hi1 : 1 ≤ i + 1 := by omega
        have him : i + 1 ≤ k + 1 := by omega
        have hj1 : 1 ≤ j := by omega
        have hjm : j ≤ k + 1 := by omega
        have hd := (squareValue_doubling hi1 him hj1 hjm).2.1
        rw [show 2 * i + 1 = 2 * (i + 1) - 1 by omega, show j + j = 2 * j by omega] at hsq
        have hij : (i + 1, j) ∈ pPositions (k + 1) (k + 1) :=
          (mem_pPositions_sq_iff_squareValue_eq_zero
            (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr (hd.symm.trans hsq)
        exact .inl (.inl (.inr ⟨i + 1, j, hij, Prod.ext (by omega) (by omega)⟩))
      · have hi1 : 1 ≤ i + 1 := by omega
        have him : i + 1 ≤ k + 1 := by omega
        have hj1 : 1 ≤ j + 1 := by omega
        have hjm : j + 1 ≤ k + 1 := by omega
        have hd := (squareValue_doubling hi1 him hj1 hjm).2.2.2
        rw [show 2 * i + 1 = 2 * (i + 1) - 1 by omega,
          show 2 * j + 1 = 2 * (j + 1) - 1 by omega] at hsq
        have hij : (i + 1, j + 1) ∈ pPositions (k + 1) (k + 1) :=
          (mem_pPositions_sq_iff_squareValue_eq_zero
            (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr (hd.symm.trans hsq)
        exact .inl (.inl (.inl ⟨i + 1, j + 1, hij, Prod.ext (by omega) (by omega)⟩))
    · rintro (((⟨i, j, hij, h⟩ | ⟨i, j, hij, h⟩) | ⟨i, j, hij, h⟩) | ⟨i, j, hij, h⟩)
      · have hB := mem_board_iff.mp (pPositions_subset_board (k + 1) (k + 1) hij)
        have hsq := (mem_pPositions_sq_iff_squareValue_eq_zero hB).mp hij
        have hd := (squareValue_doubling hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).2.2.2
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact (mem_pPositions_sq_iff_squareValue_eq_zero
          (mem_board_iff.mpr (by dsimp only; omega))).mpr (hd.trans hsq)
      · have hB := mem_board_iff.mp (pPositions_subset_board (k + 1) (k + 1) hij)
        have hsq := (mem_pPositions_sq_iff_squareValue_eq_zero hB).mp hij
        have hd := (squareValue_doubling hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).2.1
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact (mem_pPositions_sq_iff_squareValue_eq_zero
          (mem_board_iff.mpr (by dsimp only; omega))).mpr (hd.trans hsq)
      · have hB := mem_board_iff.mp (pPositions_subset_board (k + 1) (k + 1) hij)
        have hsq := (mem_pPositions_sq_iff_squareValue_eq_zero hB).mp hij
        have hd := (squareValue_doubling hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).2.2.1
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact (mem_pPositions_sq_iff_squareValue_eq_zero
          (mem_board_iff.mpr (by dsimp only; omega))).mpr (hd.trans hsq)
      · have hB := mem_board_iff.mp (pPositions_subset_board (k + 1) (k + 1) hij)
        have hsq := (mem_pPositions_sq_iff_squareValue_eq_zero hB).mp hij
        have hd := (squareValue_doubling hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).1
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact (mem_pPositions_sq_iff_squareValue_eq_zero
          (mem_board_iff.mpr (by dsimp only; omega))).mpr (hd.trans hsq)
  have hd01 : Disjoint (f₀₀ '' S) (f₀₁ '' S) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by
      have hy := congr_arg Prod.snd (h1.trans h2.symm)
      dsimp only [f₀₀, f₀₁] at hy
      omega
  have hd01_10 : Disjoint ((f₀₀ '' S) ∪ (f₀₁ '' S)) (f₁₀ '' S) :=
    Set.disjoint_left.mpr fun _ h1 ⟨_, _, h2⟩ ↦ by
      rcases h1 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩
      · have hx := congr_arg Prod.fst (h1.trans h2.symm)
        dsimp only [f₀₀, f₁₀] at hx
        omega
      · have hx := congr_arg Prod.fst (h1.trans h2.symm)
        dsimp only [f₀₁, f₁₀] at hx
        omega
  have hd012_11 : Disjoint ((f₀₀ '' S) ∪ (f₀₁ '' S) ∪ (f₁₀ '' S)) (f₁₁ '' S) :=
    Set.disjoint_left.mpr fun _ h1 ⟨_, _, h2⟩ ↦ by
      rcases h1 with (⟨_, _, h1⟩ | ⟨_, _, h1⟩) | ⟨_, _, h1⟩
      · have hx := congr_arg Prod.fst (h1.trans h2.symm)
        dsimp only [f₀₀, f₁₁] at hx
        omega
      · have hx := congr_arg Prod.fst (h1.trans h2.symm)
        dsimp only [f₀₁, f₁₁] at hx
        omega
      · have hy := congr_arg Prod.snd (h1.trans h2.symm)
        dsimp only [f₁₀, f₁₁] at hy
        omega
  rw [pCount_def, pCount_def, hpart,
    Set.ncard_union_eq hd012_11 (((hfin.image f₀₀).union (hfin.image f₀₁)).union (hfin.image f₁₀))
      (hfin.image f₁₁),
    Set.ncard_union_eq hd01_10 ((hfin.image f₀₀).union (hfin.image f₀₁)) (hfin.image f₁₀),
    Set.ncard_union_eq hd01 (hfin.image f₀₀) (hfin.image f₀₁),
    Set.ncard_image_of_injective S hf₀₀, Set.ncard_image_of_injective S hf₀₁,
    Set.ncard_image_of_injective S hf₁₀, Set.ncard_image_of_injective S hf₁₁]
  ring

/-- **Parity Recurrence (Odd Case).** For any positive integer `m`,
`pCount (2 * m + 1) = pCount m + pCount (m + 1)`. -/
theorem pCount_two_mul_add_one {m : ℕ} (hm : 0 < m) :
    pCount (2 * m + 1) = pCount m + pCount (m + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
  let ψ₁ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1 - 1, 2 * p.2 - 1)
  let ψ₂ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (2 * p.1, 2 * p.2)
  have hψ₁ : Injective ψ₁ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    dsimp only [ψ₁] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hψ₂ : Injective ψ₂ := fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    dsimp only [ψ₂] at h1 h2
    exact Prod.ext (by omega) (by omega)
  let S₁ := pPositions (k + 1 + 1) (k + 1 + 1)
  let S₂ := pPositions (k + 1) (k + 1)
  have hpart : pPositions (2 * (k + 1) + 1) (2 * (k + 1) + 1) = (ψ₁ '' S₁) ∪ (ψ₂ '' S₂) := by
    ext ⟨I, J⟩
    simp only [Set.mem_union, Set.mem_image, Prod.exists, S₁, S₂, ψ₁, ψ₂]
    constructor
    · intro hIJ
      have hB := mem_board_iff.mp
        (pPositions_subset_board (2 * (k + 1) + 1) (2 * (k + 1) + 1) hIJ)
      have hcell := (mem_pPositions_iff hB).mp hIJ
      dsimp only at hB
      rcases Int.even_or_odd I with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases Int.even_or_odd J with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hi1 : 1 ≤ i := by omega
        have him : i ≤ k + 1 := by omega
        have hj1 : 1 ≤ j := by omega
        have hjm : j ≤ k + 1 := by omega
        rw [show i + i = 2 * i by omega, show j + j = 2 * j by omega,
          cellValue_two_mul_add_one_even_even hi1 him hj1 hjm] at hcell
        have hcell' : cellValue (k + 1) (k + 1) i j = 0 :=
          (Nat.mul_eq_zero.mp hcell).resolve_left (by decide)
        have hij : (i, j) ∈ pPositions (k + 1) (k + 1) :=
          (mem_pPositions_iff (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr hcell'
        exact .inr ⟨i, j, hij, Prod.ext (by omega) (by omega)⟩
      · have hi1 : 1 ≤ i := by omega
        have him : i ≤ k + 1 := by omega
        have hj1 : 1 ≤ j + 1 := by omega
        have hjm : j + 1 ≤ k + 1 + 1 := by omega
        rw [show i + i = 2 * i by omega, show 2 * j + 1 = 2 * (j + 1) - 1 by omega] at hcell
        exact absurd hcell (cellValue_two_mul_add_one_even_odd_ne_zero hi1 him hj1 hjm)
      · have hi1 : 1 ≤ i + 1 := by omega
        have him : i + 1 ≤ k + 1 + 1 := by omega
        have hj1 : 1 ≤ j := by omega
        have hjm : j ≤ k + 1 := by omega
        rw [show 2 * i + 1 = 2 * (i + 1) - 1 by omega, show j + j = 2 * j by omega] at hcell
        exact absurd hcell (cellValue_two_mul_add_one_odd_even_ne_zero hi1 him hj1 hjm)
      · have hi1 : 1 ≤ i + 1 := by omega
        have him : i + 1 ≤ k + 1 + 1 := by omega
        have hj1 : 1 ≤ j + 1 := by omega
        have hjm : j + 1 ≤ k + 1 + 1 := by omega
        rw [show 2 * i + 1 = 2 * (i + 1) - 1 by omega,
          show 2 * j + 1 = 2 * (j + 1) - 1 by omega,
          cellValue_two_mul_add_one_odd_odd hi1 him hj1 hjm] at hcell
        have hcell' : cellValue (k + 1 + 1) (k + 1 + 1) (i + 1) (j + 1) = 0 :=
          (Nat.mul_eq_zero.mp hcell).resolve_left (by decide)
        have hij : (i + 1, j + 1) ∈ pPositions (k + 1 + 1) (k + 1 + 1) :=
          (mem_pPositions_iff (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr hcell'
        exact .inl ⟨i + 1, j + 1, hij, Prod.ext (by omega) (by omega)⟩
    · rintro (⟨i, j, hij, h⟩ | ⟨i, j, hij, h⟩)
      · have hB := mem_board_iff.mp (pPositions_subset_board (k + 1 + 1) (k + 1 + 1) hij)
        have hcell := (mem_pPositions_iff hB).mp hij
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        have hB' : (2 * i - 1, 2 * j - 1) ∈ board (2 * (k + 1) + 1) (2 * (k + 1) + 1) := by
          rw [mem_board_iff]
          omega
        refine (mem_pPositions_iff hB').mpr ?_
        rw [cellValue_two_mul_add_one_odd_odd hB.1 hB.2.1 hB.2.2.1 hB.2.2.2, hcell]
      · have hB := mem_board_iff.mp (pPositions_subset_board (k + 1) (k + 1) hij)
        have hcell := (mem_pPositions_iff hB).mp hij
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        have hB' : (2 * i, 2 * j) ∈ board (2 * (k + 1) + 1) (2 * (k + 1) + 1) := by
          rw [mem_board_iff]
          omega
        refine (mem_pPositions_iff hB').mpr ?_
        rw [cellValue_two_mul_add_one_even_even hB.1 hB.2.1 hB.2.2.1 hB.2.2.2, hcell]
  have hdisj : Disjoint (ψ₁ '' S₁) (ψ₂ '' S₂) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by
      have hx := congr_arg Prod.fst (h1.trans h2.symm)
      dsimp only [ψ₁, ψ₂] at hx
      omega
  rw [pCount_def, pCount_def, pCount_def, hpart,
    Set.ncard_union_eq hdisj ((pPositions_finite (k + 1 + 1) (k + 1 + 1)).image ψ₁)
      ((pPositions_finite (k + 1) (k + 1)).image ψ₂),
    Set.ncard_image_of_injective S₁ hψ₁, Set.ncard_image_of_injective S₂ hψ₂, add_comm]

/-- Unconditional even-board recurrence: `pCount (2 * m) = 4 * pCount m` for all `m : ℕ`. -/
theorem pCount_two_mul_all (m : ℕ) : pCount (2 * m) = 4 * pCount m := by
  rcases m with _ | k
  · simp
  · exact pCount_two_mul (Nat.succ_pos k)

/-- Unconditional odd-board recurrence: `pCount (2 * m + 1) = pCount m + pCount (m + 1)` for all
`m : ℕ`. -/
theorem pCount_two_mul_add_one_all (m : ℕ) :
    pCount (2 * m + 1) = pCount m + pCount (m + 1) := by
  rcases m with _ | k
  · simp
  · exact pCount_two_mul_add_one (Nat.succ_pos k)

/-- Exact count of P-positions on `2 ^ k × 2 ^ k` boards: `pCount (2 ^ k) = 4 ^ k`. -/
theorem pCount_pow_two (k : ℕ) : pCount (2 ^ k) = 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pCount_two_mul_all, ih, pow_succ']

/-- Scaling `pCount` by powers of `2`: `pCount (2 ^ r * m) = 4 ^ r * pCount m`. -/
theorem pCount_two_pow_mul (r m : ℕ) : pCount (2 ^ r * m) = 4 ^ r * pCount m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, pCount_two_mul_all, ih]
    ring

/-- Counting formula from the binary block decomposition: for `s < 2 ^ p`,
`pCount (2 ^ p + s) = 4 * pCount s + pCount (2 ^ p - s)`. -/
theorem pCount_two_pow_add {p s : ℕ} (hs : s < 2 ^ p) :
    pCount (2 ^ p + s) = 4 * pCount s + pCount (2 ^ p - s) := by
  set t := 2 ^ p - s
  let A₀ := pPositions s s
  let A₁ := (((0 : ℤ), (2 ^ p : ℤ)) +ᵥ ·) '' pPositions s s
  let A₂ := (((2 ^ p : ℤ), (0 : ℤ)) +ᵥ ·) '' pPositions s s
  let A₃ := (((2 ^ p : ℤ), (2 ^ p : ℤ)) +ᵥ ·) '' pPositions s s
  let A₄ := (((s : ℤ), (s : ℤ)) +ᵥ ·) '' pPositions t t
  have hs_fin : (pPositions s s).Finite := pPositions_finite s s
  have ht_fin : (pPositions t t).Finite := pPositions_finite t t
  have h1_fin : A₁.Finite := hs_fin.image _
  have h2_fin : A₂.Finite := hs_fin.image _
  have h3_fin : A₃.Finite := hs_fin.image _
  have h4_fin : A₄.Finite := ht_fin.image _
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hv_fst : ∀ u v i j : ℤ, ((u, v) +ᵥ (i, j)).1 = u + i := fun _ _ _ _ ↦ rfl
  have hv_snd : ∀ u v i j : ℤ, ((u, v) +ᵥ (i, j)).2 = v + j := fun _ _ _ _ ↦ rfl
  have h0_sub : ∀ q ∈ A₀, 1 ≤ q.1 ∧ q.1 ≤ s ∧ 1 ≤ q.2 ∧ q.2 ≤ s :=
    fun q hq ↦ mem_board_iff.mp (pPositions_subset_board s s hq)
  have h1_sub : ∀ q ∈ A₁, 1 ≤ q.1 ∧ q.1 ≤ s ∧ (2 ^ p : ℤ) + 1 ≤ q.2 := by
    rintro _ ⟨⟨i, j⟩, hq, rfl⟩
    have hb := mem_board_iff.mp (pPositions_subset_board s s hq)
    rw [hv_fst, hv_snd]
    dsimp only at hb ⊢
    omega
  have h2_sub : ∀ q ∈ A₂, (2 ^ p : ℤ) + 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.2 ≤ s := by
    rintro _ ⟨⟨i, j⟩, hq, rfl⟩
    have hb := mem_board_iff.mp (pPositions_subset_board s s hq)
    rw [hv_fst, hv_snd]
    dsimp only at hb ⊢
    omega
  have h3_sub : ∀ q ∈ A₃, (2 ^ p : ℤ) + 1 ≤ q.1 ∧ (2 ^ p : ℤ) + 1 ≤ q.2 := by
    rintro _ ⟨⟨i, j⟩, hq, rfl⟩
    have hb := mem_board_iff.mp (pPositions_subset_board s s hq)
    rw [hv_fst, hv_snd]
    dsimp only at hb ⊢
    omega
  have h4_sub : ∀ q ∈ A₄, (s : ℤ) + 1 ≤ q.1 ∧ q.1 ≤ (2 ^ p : ℤ) ∧
      (s : ℤ) + 1 ≤ q.2 ∧ q.2 ≤ (2 ^ p : ℤ) := by
    rintro _ ⟨⟨i, j⟩, hq, rfl⟩
    have hb := mem_board_iff.mp (pPositions_subset_board t t hq)
    have htZ : (t : ℤ) = (2 : ℤ) ^ p - s := by rw [Int.ofNat_sub hs.le, hpZ]
    rw [hv_fst, hv_snd]
    dsimp only at hb ⊢
    omega
  have hd01 : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun q hq0 hq1 ↦ by
    have a := h0_sub q hq0
    have b := h1_sub q hq1
    omega
  have hd01_2 : Disjoint (A₀ ∪ A₁) A₂ := Set.disjoint_left.mpr fun q hq01 hq2 ↦ by
    have c := h2_sub q hq2
    rcases hq01 with hq0 | hq1
    · have a := h0_sub q hq0; omega
    · have b := h1_sub q hq1; omega
  have hd012_3 : Disjoint (A₀ ∪ A₁ ∪ A₂) A₃ := Set.disjoint_left.mpr fun q hq012 hq3 ↦ by
    have d := h3_sub q hq3
    rcases hq012 with (hq0 | hq1) | hq2
    · have a := h0_sub q hq0; omega
    · have b := h1_sub q hq1; omega
    · have c := h2_sub q hq2; omega
  have hd0123_4 : Disjoint (A₀ ∪ A₁ ∪ A₂ ∪ A₃) A₄ := Set.disjoint_left.mpr fun q hq hq4 ↦ by
    have e := h4_sub q hq4
    rcases hq with ((hq0 | hq1) | hq2) | hq3
    · have a := h0_sub q hq0; omega
    · have b := h1_sub q hq1; omega
    · have c := h2_sub q hq2; omega
    · have d := h3_sub q hq3; omega
  have hpart := pPositions_decomposition (m := 2 ^ p + s) (p := p) (s := s) (t := t) rfl hs rfl
  rw [pCount_def, pCount_def, pCount_def, hpart,
    Set.ncard_union_eq hd0123_4 (((hs_fin.union h1_fin).union h2_fin).union h3_fin) h4_fin,
    Set.ncard_union_eq hd012_3 ((hs_fin.union h1_fin).union h2_fin) h3_fin,
    Set.ncard_union_eq hd01_2 (hs_fin.union h1_fin) h2_fin,
    Set.ncard_union_eq hd01 hs_fin h1_fin]
  have hinj : ∀ u v : ℤ, Injective (fun q : ℤ × ℤ ↦ ((u, v) +ᵥ q)) := by
    intro u v ⟨a, b⟩ ⟨c, d⟩ h
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    rw [hv_fst, hv_fst] at h1
    rw [hv_snd, hv_snd] at h2
    exact Prod.ext (by omega) (by omega)
  have hc1 : A₁.ncard = (pPositions s s).ncard :=
    Set.ncard_image_of_injective _ (hinj 0 (2 ^ p : ℤ))
  have hc2 : A₂.ncard = (pPositions s s).ncard :=
    Set.ncard_image_of_injective _ (hinj (2 ^ p : ℤ) 0)
  have hc3 : A₃.ncard = (pPositions s s).ncard :=
    Set.ncard_image_of_injective _ (hinj (2 ^ p : ℤ) (2 ^ p : ℤ))
  have hc4 : A₄.ncard = (pPositions t t).ncard :=
    Set.ncard_image_of_injective _ (hinj (s : ℤ) (s : ℤ))
  rw [hc1, hc2, hc3, hc4]
  ring

end ParityRecurrence

end Papers.arxiv_2602_20182
