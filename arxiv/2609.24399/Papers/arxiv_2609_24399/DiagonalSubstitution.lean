module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mella, "Completing the Existence
   Problem for Integer Relative Heffter Arrays $\mathrm{H}_k(n;k)$", arXiv:2609.24399,
   https://arxiv.org/abs/2609.24399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24399.DiagonalMagnitudes

/-!
# Exact Row and Column Sums of the Substituted Array B

Signed row and column sum formulas for `heffterSubstB` (`B`) in both residue classes `n % 8 = 0`
and `n % 8 = 4`, establishing exact compensation values along `posRowOrder`
(`P`) and `negRowOrder` (`N`).

## Main declarations

- `Papers.arxiv_2609_24399.rowSum_heffterSubstB_posRowOrder`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_negRowOrder`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_negRowOrder_eq_neg`,
  `Papers.arxiv_2609_24399.colSum_heffterSubstB_negRowOrder_eq_neg`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_of_ge`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_of_ge`,
  `Papers.arxiv_2609_24399.colSum_heffterSubstB_pos_of_ge`,
  `Papers.arxiv_2609_24399.colSum_heffterSubstB_neg_of_ge`.
- `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod8_even`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod8_even`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod8_odd`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod8_odd`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod8`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod8`,
  `Papers.arxiv_2609_24399.colSum_heffterSubstB_pos_mod8`,
  `Papers.arxiv_2609_24399.colSum_heffterSubstB_neg_mod8`.
- `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod4_zero`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod4_zero`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod4_one`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod4_one`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod4_lt_two`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod4_lt_two`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod4_two`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod4_two`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod4_odd`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod4_odd`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod4_even`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod4_even`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_pos_mod4`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_neg_mod4`,
  `Papers.arxiv_2609_24399.colSum_heffterSubstB_pos_mod4`,
  `Papers.arxiv_2609_24399.colSum_heffterSubstB_neg_mod4`.

## Source correspondence

- `main.tex`, Section 2 (, lines 295–310):
  complete row and column sum formulas for `Papers.arxiv_2609_24399.heffterSubstB` when
  `n % 8 = 0` and when `n % 8 = 4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24399

open HeffterArray
open scoped Finset

/-! ### Exact signed row and column sum formulas for `heffterSubstB` -/

section RowColSums

/-- Row sum of `heffterSubstB n hn h4` at `posRowOrder n hn i` expressed via the main-diagonal
magnitude shift under `diagPerm n`. -/
theorem rowSum_heffterSubstB_posRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) =
      (posDiagAbs n hn (diagPerm n i) : ℤ) - (posDiagAbs n hn i : ℤ) + 4 * (n : ℤ) + 2 := by
  rw [rowSum_heffterSubstB_eq_diag_diff n hn h4 (posRowOrder n hn i), heffterSubstB_posRowOrder,
    heffter3Mod0_posRowOrder_eq hn h4 i, Option.getD_some, Option.getD_some]
  omega

/-- Row sum of `heffterSubstB n hn h4` at `negRowOrder n hn h4 i` expressed via the main-diagonal
magnitude shift under `diagPerm n`. -/
theorem rowSum_heffterSubstB_negRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) =
      -((negDiagAbs n hn h4 (diagPerm n i) : ℤ) - (negDiagAbs n hn h4 i : ℤ) +
        4 * (n : ℤ) + 2) := by
  rw [rowSum_heffterSubstB_eq_diag_diff n hn h4 (negRowOrder n hn h4 i), heffterSubstB_negRowOrder,
    heffter3Mod0_negRowOrder_eq hn h4 i, Option.getD_some, Option.getD_some]
  omega

/-- On the fixed upper half `n / 4 ≤ i.1`, `heffterSubstB n hn h4` has row sum `4 * n + 2` at
`posRowOrder n hn i`. -/
theorem rowSum_heffterSubstB_pos_of_ge {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : n / 4 ≤ i.1) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 2 := by
  rw [rowSum_heffterSubstB_posRowOrder n hn h4 i, diagPerm_fixed_ge hi, sub_self, zero_add]

/-- On the fixed upper half `n / 4 ≤ i.1`, `heffterSubstB n hn h4` has row sum `-(4 * n + 2)` at
`negRowOrder n hn h4 i`. -/
theorem rowSum_heffterSubstB_neg_of_ge {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : n / 4 ≤ i.1) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 2) := by
  rw [rowSum_heffterSubstB_negRowOrder n hn h4 i, diagPerm_fixed_ge hi, sub_self, zero_add]

/-- On the fixed upper half `n / 4 ≤ i.1`, `heffterSubstB n hn h4` has column sum `4 * n + 2` at
`posRowOrder n hn i`. -/
theorem colSum_heffterSubstB_pos_of_ge {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : n / 4 ≤ i.1) :
    colSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 2 := by
  rw [← rowSum_eq_colSum_heffterSubstB n hn h4, rowSum_heffterSubstB_pos_of_ge hn h4 hi]

/-- On the fixed upper half `n / 4 ≤ i.1`, `heffterSubstB n hn h4` has column sum `-(4 * n + 2)` at
`negRowOrder n hn h4 i`. -/
theorem colSum_heffterSubstB_neg_of_ge {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : n / 4 ≤ i.1) :
    colSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 2) := by
  rw [← rowSum_eq_colSum_heffterSubstB n hn h4, rowSum_heffterSubstB_neg_of_ge hn h4 hi]

private lemma diagPerm_val_lt_of_lt {n : ℕ} (h4 : 4 ∣ n) (hn8 : 8 ≤ n) {i : Fin (n / 2)}
    (hi : i.1 < n / 4) : (diagPerm n i).1 + 2 < n / 2 := by
  rcases (show n % 8 = 0 ∨ n % 8 = 4 by omega) with h8 | h8
  · rcases Nat.mod_two_eq_zero_or_one i.1 with hev | hodd
    · let r := i.1 / 2
      have hlt1 : 2 * r < n / 2 := by omega
      have hi_eq : i = ⟨2 * r, hlt1⟩ := Fin.ext (by dsimp only; omega)
      have hperm := (congrArg (diagPerm n) hi_eq).trans (diagPerm_mod8_even h8 (by omega) hlt1)
      rw [hperm]; dsimp only; omega
    · let r := i.1 / 2
      have hlt1 : 2 * r + 1 < n / 2 := by omega
      have hi_eq : i = ⟨2 * r + 1, hlt1⟩ := Fin.ext (by dsimp only; omega)
      have hperm := (congrArg (diagPerm n) hi_eq).trans (diagPerm_mod8_odd h8 (by omega) hlt1)
      rw [hperm]; dsimp only; omega
  · have hn12 : 12 ≤ n := by omega
    by_cases h0 : i.1 = 0
    · have hb : 0 < n / 2 := by omega
      have hperm := (congrArg (diagPerm n) (Fin.ext h0)).trans (diagPerm_mod4_zero h8 hn12 hb)
      rw [hperm]; dsimp only; omega
    · by_cases h1 : i.1 = 1
      · have hb : 1 < n / 2 := by omega
        have hperm := (congrArg (diagPerm n) (Fin.ext h1)).trans (diagPerm_mod4_one h8 hn12 hb)
        rw [hperm]; dsimp only; omega
      · by_cases h2 : i.1 = 2
        · have hb : 2 < n / 2 := by omega
          have hperm := (congrArg (diagPerm n) (Fin.ext h2)).trans (diagPerm_mod4_two h8 hn12 hb)
          rw [hperm]; dsimp only; omega
        · rcases Nat.mod_two_eq_zero_or_one i.1 with hev | hodd
          · let r := i.1 / 2 - 1
            have hb : 2 * r + 2 < n / 2 := by omega
            have hi_eq : i = ⟨2 * r + 2, hb⟩ := Fin.ext (by dsimp only; omega)
            have hperm := (congrArg (diagPerm n) hi_eq).trans
              (diagPerm_mod4_pair_second h8 (by omega) (by omega) hb)
            rw [hperm]; dsimp only; omega
          · let r := i.1 / 2
            have hb : 2 * r + 1 < n / 2 := by omega
            have hi_eq : i = ⟨2 * r + 1, hb⟩ := Fin.ext (by dsimp only; omega)
            have hperm := (congrArg (diagPerm n) hi_eq).trans
              (diagPerm_mod4_pair_first h8 (by omega) (by omega) hb)
            rw [hperm]; dsimp only; omega

/-- Uniform sign anti-symmetry between `negRowOrder` and `posRowOrder` row sums of
`heffterSubstB n hn h4` for all `8 ≤ n` with `4 ∣ n`. -/
theorem rowSum_heffterSubstB_negRowOrder_eq_neg {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n)
    (hn8 : 8 ≤ n) (i : Fin (n / 2)) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) =
      -rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) := by
  by_cases hlt : i.1 < n / 4
  · have hi2 : i.1 + 2 < n / 2 := by omega
    have hj2 : (diagPerm n i).1 + 2 < n / 2 := diagPerm_val_lt_of_lt h4 hn8 hlt
    rw [rowSum_heffterSubstB_negRowOrder n hn h4 i, rowSum_heffterSubstB_posRowOrder n hn h4 i,
      negDiagAbs_eq_of_lt hn h4 hi2, negDiagAbs_eq_of_lt hn h4 hj2,
      posDiagAbs_eq_of_lt hn h4 hi2, posDiagAbs_eq_of_lt hn h4 hj2]
    omega
  · have hge : n / 4 ≤ i.1 := by omega
    rw [rowSum_heffterSubstB_neg_of_ge hn h4 hge, rowSum_heffterSubstB_pos_of_ge hn h4 hge]

/-- Uniform sign anti-symmetry between `negRowOrder` and `posRowOrder` column sums of
`heffterSubstB n hn h4` for all `8 ≤ n` with `4 ∣ n`. -/
theorem colSum_heffterSubstB_negRowOrder_eq_neg {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n)
    (hn8 : 8 ≤ n) (i : Fin (n / 2)) :
    colSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) =
      -colSum (heffterSubstB n hn h4) (posRowOrder n hn i) := by
  rw [← rowSum_eq_colSum_heffterSubstB n hn h4, ← rowSum_eq_colSum_heffterSubstB n hn h4,
    rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 hn8 i]

/-! #### Residue class `n % 8 = 0` -/

/-- When `n % 8 = 0`, `i.1 < n / 4`, and `i.1 % 2 = 0` (odd `1`-based index), the row sum of
`heffterSubstB n hn h4` at `posRowOrder n hn i` is `4 * n + 3`. -/
theorem rowSum_heffterSubstB_pos_mod8_even {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 0)
    {i : Fin (n / 2)} (hi : i.1 < n / 4) (hev : i.1 % 2 = 0) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 3 := by
  let r := i.1 / 2
  have hb : 2 * r < n / 2 := by omega
  have hperm := (congrArg (diagPerm n) (Fin.ext (by omega : i.1 = 2 * r))).trans
    (diagPerm_mod8_even h8 (by omega) hb)
  rw [rowSum_heffterSubstB_posRowOrder n hn h4 i, hperm,
    posDiagAbs_eq_of_lt hn h4 (by dsimp only; omega), posDiagAbs_eq_of_lt hn h4 (by omega)]
  dsimp only; omega

/-- When `n % 8 = 0`, `i.1 < n / 4`, and `i.1 % 2 = 0` (odd `1`-based index), the row sum of
`heffterSubstB n hn h4` at `negRowOrder n hn h4 i` is `-(4 * n + 3)`. -/
theorem rowSum_heffterSubstB_neg_mod8_even {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 0)
    {i : Fin (n / 2)} (hi : i.1 < n / 4) (hev : i.1 % 2 = 0) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 3) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod8_even hn h4 h8 hi hev]

/-- When `n % 8 = 0`, `i.1 < n / 4`, and `i.1 % 2 = 1` (even `1`-based index), the row sum of
`heffterSubstB n hn h4` at `posRowOrder n hn i` is `4 * n + 1`. -/
theorem rowSum_heffterSubstB_pos_mod8_odd {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 0)
    {i : Fin (n / 2)} (hi : i.1 < n / 4) (hodd : i.1 % 2 = 1) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 1 := by
  let r := i.1 / 2
  have hb : 2 * r + 1 < n / 2 := by omega
  have hperm := (congrArg (diagPerm n) (Fin.ext (by omega : i.1 = 2 * r + 1))).trans
    (diagPerm_mod8_odd h8 (by omega) hb)
  rw [rowSum_heffterSubstB_posRowOrder n hn h4 i, hperm,
    posDiagAbs_eq_of_lt hn h4 (by dsimp only; omega), posDiagAbs_eq_of_lt hn h4 (by omega)]
  dsimp only; omega

/-- When `n % 8 = 0`, `i.1 < n / 4`, and `i.1 % 2 = 1` (even `1`-based index), the row sum of
`heffterSubstB n hn h4` at `negRowOrder n hn h4 i` is `-(4 * n + 1)`. -/
theorem rowSum_heffterSubstB_neg_mod8_odd {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 0)
    {i : Fin (n / 2)} (hi : i.1 < n / 4) (hodd : i.1 % 2 = 1) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 1) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod8_odd hn h4 h8 hi hodd]

/-- Complete piecewise row-sum formula for `heffterSubstB n hn h4` along `posRowOrder n hn` when
`n % 8 = 0`. -/
theorem rowSum_heffterSubstB_pos_mod8 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 0)
    (i : Fin (n / 2)) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) =
      if i.1 < n / 4 then if i.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
      else 4 * (n : ℤ) + 2 := by
  by_cases hlt : i.1 < n / 4
  · rcases Nat.mod_two_eq_zero_or_one i.1 with hev | hodd
    · simp [hlt, hev, rowSum_heffterSubstB_pos_mod8_even hn h4 h8 hlt hev]
    · simp [hlt, hodd, rowSum_heffterSubstB_pos_mod8_odd hn h4 h8 hlt hodd]
  · have hge : n / 4 ≤ i.1 := by omega
    simp [hlt, rowSum_heffterSubstB_pos_of_ge hn h4 hge]

/-- Complete piecewise row-sum formula for `heffterSubstB n hn h4` along `negRowOrder n hn h4` when
`n % 8 = 0`. -/
theorem rowSum_heffterSubstB_neg_mod8 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 0)
    (i : Fin (n / 2)) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) =
      -(if i.1 < n / 4 then if i.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
        else 4 * (n : ℤ) + 2) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod8 hn h4 h8 i]

/-- Complete piecewise column-sum formula for `heffterSubstB n hn h4` along `posRowOrder n hn` when
`n % 8 = 0`. -/
theorem colSum_heffterSubstB_pos_mod8 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 0)
    (i : Fin (n / 2)) :
    colSum (heffterSubstB n hn h4) (posRowOrder n hn i) =
      if i.1 < n / 4 then if i.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
      else 4 * (n : ℤ) + 2 := by
  rw [← rowSum_eq_colSum_heffterSubstB n hn h4, rowSum_heffterSubstB_pos_mod8 hn h4 h8 i]

/-- Complete piecewise column-sum formula for `heffterSubstB n hn h4` along `negRowOrder n hn h4`
when `n % 8 = 0`. -/
theorem colSum_heffterSubstB_neg_mod8 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 0)
    (i : Fin (n / 2)) :
    colSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) =
      -(if i.1 < n / 4 then if i.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
        else 4 * (n : ℤ) + 2) := by
  rw [← rowSum_eq_colSum_heffterSubstB n hn h4, rowSum_heffterSubstB_neg_mod8 hn h4 h8 i]

/-! #### Residue class `n % 8 = 4` -/

/-- When `n % 8 = 4`, `12 ≤ n`, and `i.1 = 0`, the row sum of `heffterSubstB n hn h4` at
`posRowOrder n hn i` is `4 * n + 3`. -/
theorem rowSum_heffterSubstB_pos_mod4_zero {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) {i : Fin (n / 2)} (hi : i.1 = 0) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 3 := by
  have hb : 0 < n / 2 := by omega
  have hperm := (congrArg (diagPerm n) (Fin.ext hi)).trans (diagPerm_mod4_zero h8 hn12 hb)
  rw [rowSum_heffterSubstB_posRowOrder n hn h4 i, hperm,
    posDiagAbs_eq_of_lt hn h4 (by dsimp only; omega), posDiagAbs_eq_of_lt hn h4 (by omega)]
  dsimp only; omega

/-- When `n % 8 = 4`, `12 ≤ n`, and `i.1 = 0`, the row sum of `heffterSubstB n hn h4` at
`negRowOrder n hn h4 i` is `-(4 * n + 3)`. -/
theorem rowSum_heffterSubstB_neg_mod4_zero {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) {i : Fin (n / 2)} (hi : i.1 = 0) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 3) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod4_zero hn h4 h8 hn12 hi]

/-- When `n % 8 = 4`, `12 ≤ n`, and `i.1 = 1`, the row sum of `heffterSubstB n hn h4` at
`posRowOrder n hn i` is `4 * n + 3`. -/
theorem rowSum_heffterSubstB_pos_mod4_one {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) {i : Fin (n / 2)} (hi : i.1 = 1) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 3 := by
  have hb : 1 < n / 2 := by omega
  have hperm := (congrArg (diagPerm n) (Fin.ext hi)).trans (diagPerm_mod4_one h8 hn12 hb)
  rw [rowSum_heffterSubstB_posRowOrder n hn h4 i, hperm,
    posDiagAbs_eq_of_lt hn h4 (by dsimp only; omega), posDiagAbs_eq_of_lt hn h4 (by omega)]
  dsimp only; omega

/-- When `n % 8 = 4`, `12 ≤ n`, and `i.1 = 1`, the row sum of `heffterSubstB n hn h4` at
`negRowOrder n hn h4 i` is `-(4 * n + 3)`. -/
theorem rowSum_heffterSubstB_neg_mod4_one {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) {i : Fin (n / 2)} (hi : i.1 = 1) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 3) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod4_one hn h4 h8 hn12 hi]

/-- When `n % 8 = 4`, `12 ≤ n`, and `i.1 < 2` (`i.1 = 0` or `i.1 = 1`), the row sum of
`heffterSubstB n hn h4` at `posRowOrder n hn i` is `4 * n + 3`. -/
theorem rowSum_heffterSubstB_pos_mod4_lt_two {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) {i : Fin (n / 2)} (hi : i.1 < 2) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 3 := by
  rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h0 | h1
  · exact rowSum_heffterSubstB_pos_mod4_zero hn h4 h8 hn12 h0
  · exact rowSum_heffterSubstB_pos_mod4_one hn h4 h8 hn12 h1

/-- When `n % 8 = 4`, `12 ≤ n`, and `i.1 < 2` (`i.1 = 0` or `i.1 = 1`), the row sum of
`heffterSubstB n hn h4` at `negRowOrder n hn h4 i` is `-(4 * n + 3)`. -/
theorem rowSum_heffterSubstB_neg_mod4_lt_two {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) {i : Fin (n / 2)} (hi : i.1 < 2) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 3) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod4_lt_two hn h4 h8 hn12 hi]

/-- When `n % 8 = 4` and `i.1 = 2`, the row sum of `heffterSubstB n hn h4` at
`posRowOrder n hn i` is `4 * n`. -/
theorem rowSum_heffterSubstB_pos_mod4_two {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    {i : Fin (n / 2)} (hi : i.1 = 2) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) := by
  have hb : 2 < n / 2 := by omega
  have hperm := (congrArg (diagPerm n) (Fin.ext hi)).trans (diagPerm_mod4_two h8 (by omega) hb)
  rw [rowSum_heffterSubstB_posRowOrder n hn h4 i, hperm,
    posDiagAbs_eq_of_lt hn h4 (by dsimp only; omega), posDiagAbs_eq_of_lt hn h4 (by omega)]
  dsimp only; omega

/-- When `n % 8 = 4` and `i.1 = 2`, the row sum of `heffterSubstB n hn h4` at
`negRowOrder n hn h4 i` is `-(4 * n)`. -/
theorem rowSum_heffterSubstB_neg_mod4_two {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    {i : Fin (n / 2)} (hi : i.1 = 2) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ)) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod4_two hn h4 h8 hi]

/-- When `n % 8 = 4`, `3 ≤ i.1 < n / 4`, and `i.1 % 2 = 1` (even `1`-based index), the row sum of
`heffterSubstB n hn h4` at `posRowOrder n hn i` is `4 * n + 3`. -/
theorem rowSum_heffterSubstB_pos_mod4_odd {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    {i : Fin (n / 2)} (hlo : 3 ≤ i.1) (hhi : i.1 < n / 4) (hodd : i.1 % 2 = 1) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 3 := by
  let r := i.1 / 2
  have hb : 2 * r + 1 < n / 2 := by omega
  have hperm := (congrArg (diagPerm n) (Fin.ext (by omega : i.1 = 2 * r + 1))).trans
    (diagPerm_mod4_pair_first h8 (by omega) (by omega) hb)
  rw [rowSum_heffterSubstB_posRowOrder n hn h4 i, hperm,
    posDiagAbs_eq_of_lt hn h4 (by dsimp only; omega), posDiagAbs_eq_of_lt hn h4 (by omega)]
  dsimp only; omega

/-- When `n % 8 = 4`, `3 ≤ i.1 < n / 4`, and `i.1 % 2 = 1` (even `1`-based index), the row sum of
`heffterSubstB n hn h4` at `negRowOrder n hn h4 i` is `-(4 * n + 3)`. -/
theorem rowSum_heffterSubstB_neg_mod4_odd {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    {i : Fin (n / 2)} (hlo : 3 ≤ i.1) (hhi : i.1 < n / 4) (hodd : i.1 % 2 = 1) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 3) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod4_odd hn h4 h8 hlo hhi hodd]

/-- When `n % 8 = 4`, `3 ≤ i.1 < n / 4`, and `i.1 % 2 = 0` (odd `1`-based index), the row sum of
`heffterSubstB n hn h4` at `posRowOrder n hn i` is `4 * n + 1`. -/
theorem rowSum_heffterSubstB_pos_mod4_even {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    {i : Fin (n / 2)} (hlo : 3 ≤ i.1) (hhi : i.1 < n / 4) (hev : i.1 % 2 = 0) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) = 4 * (n : ℤ) + 1 := by
  let r := i.1 / 2 - 1
  have hb : 2 * r + 2 < n / 2 := by omega
  have hperm := (congrArg (diagPerm n) (Fin.ext (by omega : i.1 = 2 * r + 2))).trans
    (diagPerm_mod4_pair_second h8 (by omega) (by omega) hb)
  rw [rowSum_heffterSubstB_posRowOrder n hn h4 i, hperm,
    posDiagAbs_eq_of_lt hn h4 (by dsimp only; omega), posDiagAbs_eq_of_lt hn h4 (by omega)]
  dsimp only; omega

/-- When `n % 8 = 4`, `3 ≤ i.1 < n / 4`, and `i.1 % 2 = 0` (odd `1`-based index), the row sum of
`heffterSubstB n hn h4` at `negRowOrder n hn h4 i` is `-(4 * n + 1)`. -/
theorem rowSum_heffterSubstB_neg_mod4_even {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    {i : Fin (n / 2)} (hlo : 3 ≤ i.1) (hhi : i.1 < n / 4) (hev : i.1 % 2 = 0) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) = -(4 * (n : ℤ) + 1) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod4_even hn h4 h8 hlo hhi hev]

/-- Complete piecewise row-sum formula for `heffterSubstB n hn h4` along `posRowOrder n hn` when
`n % 8 = 4` and `12 ≤ n`. -/
theorem rowSum_heffterSubstB_pos_mod4 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) (i : Fin (n / 2)) :
    rowSum (heffterSubstB n hn h4) (posRowOrder n hn i) =
      if i.1 = 2 then 4 * (n : ℤ)
      else if i.1 < 2 then 4 * (n : ℤ) + 3
      else if i.1 < n / 4 then if i.1 % 2 = 1 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
      else 4 * (n : ℤ) + 2 := by
  by_cases h2 : i.1 = 2
  · simp [h2, rowSum_heffterSubstB_pos_mod4_two hn h4 h8 h2]
  · by_cases hlt2 : i.1 < 2
    · simp [h2, hlt2, rowSum_heffterSubstB_pos_mod4_lt_two hn h4 h8 hn12 hlt2]
    · by_cases hlt : i.1 < n / 4
      · have hlo : 3 ≤ i.1 := by omega
        rcases Nat.mod_two_eq_zero_or_one i.1 with hev | hodd
        · simp [h2, hlt2, hlt, hev, rowSum_heffterSubstB_pos_mod4_even hn h4 h8 hlo hlt hev]
        · simp [h2, hlt2, hlt, hodd, rowSum_heffterSubstB_pos_mod4_odd hn h4 h8 hlo hlt hodd]
      · have hge : n / 4 ≤ i.1 := by omega
        simp [h2, hlt2, hlt, rowSum_heffterSubstB_pos_of_ge hn h4 hge]

/-- Complete piecewise row-sum formula for `heffterSubstB n hn h4` along `negRowOrder n hn h4` when
`n % 8 = 4` and `12 ≤ n`. -/
theorem rowSum_heffterSubstB_neg_mod4 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) (i : Fin (n / 2)) :
    rowSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) =
      -(if i.1 = 2 then 4 * (n : ℤ)
        else if i.1 < 2 then 4 * (n : ℤ) + 3
        else if i.1 < n / 4 then if i.1 % 2 = 1 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
        else 4 * (n : ℤ) + 2) := by
  rw [rowSum_heffterSubstB_negRowOrder_eq_neg hn h4 (by omega) i,
    rowSum_heffterSubstB_pos_mod4 hn h4 h8 hn12 i]

/-- Complete piecewise column-sum formula for `heffterSubstB n hn h4` along `posRowOrder n hn` when
`n % 8 = 4` and `12 ≤ n`. -/
theorem colSum_heffterSubstB_pos_mod4 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) (i : Fin (n / 2)) :
    colSum (heffterSubstB n hn h4) (posRowOrder n hn i) =
      if i.1 = 2 then 4 * (n : ℤ)
      else if i.1 < 2 then 4 * (n : ℤ) + 3
      else if i.1 < n / 4 then if i.1 % 2 = 1 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
      else 4 * (n : ℤ) + 2 := by
  rw [← rowSum_eq_colSum_heffterSubstB n hn h4, rowSum_heffterSubstB_pos_mod4 hn h4 h8 hn12 i]

/-- Complete piecewise column-sum formula for `heffterSubstB n hn h4` along `negRowOrder n hn h4`
when `n % 8 = 4` and `12 ≤ n`. -/
theorem colSum_heffterSubstB_neg_mod4 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (h8 : n % 8 = 4)
    (hn12 : 12 ≤ n) (i : Fin (n / 2)) :
    colSum (heffterSubstB n hn h4) (negRowOrder n hn h4 i) =
      -(if i.1 = 2 then 4 * (n : ℤ)
        else if i.1 < 2 then 4 * (n : ℤ) + 3
        else if i.1 < n / 4 then if i.1 % 2 = 1 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
        else 4 * (n : ℤ) + 2) := by
  rw [← rowSum_eq_colSum_heffterSubstB n hn h4, rowSum_heffterSubstB_neg_mod4 hn h4 h8 hn12 i]

end RowColSums

end Papers.arxiv_2609_24399
