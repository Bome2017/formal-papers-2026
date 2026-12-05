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

public import PaperLib.Combinatorics.HeffterArray.ThreeDiagonal
public import Papers.arxiv_2609_24399.RowOrderings
public import Papers.arxiv_2609_24399.AuxiliaryBlocks

/-!
# Main-Diagonal Magnitudes and Substituted Array B

Main-diagonal magnitude sequences `posDiagAbs` (`E`) and `negDiagAbs` (`F`) of `heffter3Mod0 n`
(`A`), together with the main-diagonal substituted array `heffterSubstB` (`B`) when `4 ∣ n`:
- Exact signed recovery `heffter3Mod0_posRowOrder_eq`, `heffter3Mod0_negRowOrder_eq` and piecewise
  closed-form evaluations (`_eq_of_lt`, `_penult`, `_last`).
- Definition of `heffterSubstB`, replacing positive main-diagonal entries with
  `e_{π(i)} + 4n + 2` and negative main-diagonal entries with `-(f_{π(i)} + 4n + 2)` along
  `diagPerm n` (`π`), leaving all off-diagonal entries of `heffter3Mod0 n` intact.
- Three-diagonal support `heffterSubstB_mem_diags`, row/column counts `3`, nonvanishing filled
  entries `heffterSubstB_ne_zero`, equality of row and column sums `rowSum_eq_colSum_heffterSubstB`,
  and exact support `([n + 1, 3n + 1] \ {2n + 1}) ∪ [4n + 3, 5n + 2]`.

## Main declarations

- `Papers.arxiv_2609_24399.posDiagAbs`, `Papers.arxiv_2609_24399.negDiagAbs`,
  `Papers.arxiv_2609_24399.heffter3Mod0_posRowOrder_eq`,
  `Papers.arxiv_2609_24399.heffter3Mod0_negRowOrder_eq`,
  `Papers.arxiv_2609_24399.posDiagAbs_eq_of_lt`,
  `Papers.arxiv_2609_24399.posDiagAbs_penult`,
  `Papers.arxiv_2609_24399.posDiagAbs_last`,
  `Papers.arxiv_2609_24399.negDiagAbs_eq_of_lt`,
  `Papers.arxiv_2609_24399.negDiagAbs_penult`,
  `Papers.arxiv_2609_24399.negDiagAbs_last`.
- `Papers.arxiv_2609_24399.heffterSubstB`,
  `Papers.arxiv_2609_24399.heffterSubstB_off_diag`,
  `Papers.arxiv_2609_24399.heffterSubstB_posRowOrder`,
  `Papers.arxiv_2609_24399.heffterSubstB_negRowOrder`,
  `Papers.arxiv_2609_24399.heffterSubstB_mem_diags`,
  `Papers.arxiv_2609_24399.rowCount_heffterSubstB`,
  `Papers.arxiv_2609_24399.colCount_heffterSubstB`,
  `Papers.arxiv_2609_24399.heffterSubstB_ne_zero`,
  `Papers.arxiv_2609_24399.rowSum_heffterSubstB_eq_diag_diff`,
  `Papers.arxiv_2609_24399.rowSum_eq_colSum_heffterSubstB`,
  `Papers.arxiv_2609_24399.supportFinset_heffterSubstB_diag`,
  `Papers.arxiv_2609_24399.supportFinset_heffterSubstB_outer`,
  `Papers.arxiv_2609_24399.supportFinset_heffterSubstB`.

## Source correspondence

- `main.tex`, Section 2 (lines 265–296, 369, 418):
  - Lines 265–272: `Papers.arxiv_2609_24399.posDiagAbs`,
    `Papers.arxiv_2609_24399.negDiagAbs`,
    `Papers.arxiv_2609_24399.heffter3Mod0_posRowOrder_eq`,
    `Papers.arxiv_2609_24399.heffter3Mod0_negRowOrder_eq`, and closed-form evaluations.
  -  (lines 288–296, 369, 418): `Papers.arxiv_2609_24399.heffterSubstB`,
    `Papers.arxiv_2609_24399.heffterSubstB_off_diag`,
    `Papers.arxiv_2609_24399.heffterSubstB_posRowOrder`,
    `Papers.arxiv_2609_24399.heffterSubstB_negRowOrder`,
    `Papers.arxiv_2609_24399.heffterSubstB_mem_diags`,
    `Papers.arxiv_2609_24399.rowCount_heffterSubstB`,
    `Papers.arxiv_2609_24399.colCount_heffterSubstB`,
    `Papers.arxiv_2609_24399.heffterSubstB_ne_zero`,
    `Papers.arxiv_2609_24399.rowSum_eq_colSum_heffterSubstB`,
    `Papers.arxiv_2609_24399.supportFinset_heffterSubstB`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24399

open HeffterArray
open scoped Finset

/-! ### Diagonal magnitude sequences `posDiagAbs` (`E`) and `negDiagAbs` (`F`) -/

section DiagMagnitudes

/-- Sequence `E` of absolute values of the positive main-diagonal entries of `heffter3Mod0 n`
indexed along `posRowOrder n hn`. -/
def posDiagAbs (n : ℕ) (hn : 4 ≤ n) (i : Fin (n / 2)) : ℕ :=
  ((heffter3Mod0 n (posRowOrder n hn i) (posRowOrder n hn i)).getD 0).natAbs

lemma posDiagAbs_def (n : ℕ) (hn : 4 ≤ n) (i : Fin (n / 2)) :
    posDiagAbs n hn i =
      ((heffter3Mod0 n (posRowOrder n hn i) (posRowOrder n hn i)).getD 0).natAbs := rfl

/-- Sequence `F` of absolute values of the negative main-diagonal entries of `heffter3Mod0 n`
indexed along `negRowOrder n hn h4`. -/
def negDiagAbs (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) : ℕ :=
  ((heffter3Mod0 n (negRowOrder n hn h4 i) (negRowOrder n hn h4 i)).getD 0).natAbs

lemma negDiagAbs_def (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    negDiagAbs n hn h4 i =
      ((heffter3Mod0 n (negRowOrder n hn h4 i) (negRowOrder n hn h4 i)).getD 0).natAbs := rfl

private lemma heffter3Mod0_pos_of_lt {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 < n / 2) :
    heffter3Mod0 n (posRowOrder n hn i) (posRowOrder n hn i) = some ((i.1 + 1 : ℕ) : ℤ) := by
  have hm4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  rw [heffter3Mod0_diag_apply, val_posRowOrder]
  simp only [show i.1 + 1 ≠ 0 by omega, show i.1 + 1 ≤ 2 * (n / 4) - 2 by omega, ↓reduceIte,
    Nat.cast_add, Nat.cast_one]

private lemma heffter3Mod0_pos_penult {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 = n / 2) :
    heffter3Mod0 n (posRowOrder n hn i) (posRowOrder n hn i) = some (n : ℤ) := by
  have hm4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  rw [heffter3Mod0_diag_apply, val_posRowOrder]
  simp only [show i.1 + 1 = 2 * (n / 4) - 1 by omega, show 2 * (n / 4) - 1 ≠ 0 by omega,
    show ¬ 2 * (n / 4) - 1 ≤ 2 * (n / 4) - 2 by omega, ↓reduceIte, Option.some.injEq]
  omega

private lemma heffter3Mod0_pos_last {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 1 = n / 2) :
    heffter3Mod0 n (posRowOrder n hn i) (posRowOrder n hn i) = some ((n / 2 + 1 : ℕ) : ℤ) := by
  have hm4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  rw [heffter3Mod0_diag_apply, val_posRowOrder]
  simp only [show i.1 + 1 = 2 * (n / 4) by omega, show 2 * (n / 4) ≠ 0 by omega,
    show ¬ 2 * (n / 4) ≤ 2 * (n / 4) - 2 by omega, show 2 * (n / 4) ≠ 2 * (n / 4) - 1 by omega,
    ↓reduceIte, Option.some.injEq]
  omega

/-- Closed-form evaluation `posDiagAbs n hn i = i.1 + 1` for `i.1 + 2 < n / 2` when `4 ∣ n`. -/
theorem posDiagAbs_eq_of_lt {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 < n / 2) : posDiagAbs n hn i = i.1 + 1 := by
  rw [posDiagAbs_def, heffter3Mod0_pos_of_lt hn h4 hi, Option.getD_some, Int.natAbs_natCast]

/-- Closed-form evaluation `posDiagAbs n hn i = n` at the penultimate index `i.1 + 2 = n / 2` when
`4 ∣ n`. -/
theorem posDiagAbs_penult {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 = n / 2) : posDiagAbs n hn i = n := by
  rw [posDiagAbs_def, heffter3Mod0_pos_penult hn h4 hi, Option.getD_some, Int.natAbs_natCast]

/-- Closed-form evaluation `posDiagAbs n hn i = n / 2 + 1` at the last index `i.1 + 1 = n / 2` when
`4 ∣ n`. -/
theorem posDiagAbs_last {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 1 = n / 2) : posDiagAbs n hn i = n / 2 + 1 := by
  rw [posDiagAbs_def, heffter3Mod0_pos_last hn h4 hi, Option.getD_some, Int.natAbs_natCast]

/-- Every main-diagonal entry of `heffter3Mod0 n` along `posRowOrder n hn` is positive and equals
`some (posDiagAbs n hn i : ℤ)` when `4 ≤ n` and `4 ∣ n`. -/
theorem heffter3Mod0_posRowOrder_eq {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    heffter3Mod0 n (posRowOrder n hn i) (posRowOrder n hn i) =
      some (posDiagAbs n hn i : ℤ) := by
  by_cases hlt : i.1 + 2 < n / 2
  · rw [heffter3Mod0_pos_of_lt hn h4 hlt, posDiagAbs_eq_of_lt hn h4 hlt]
  · by_cases heq : i.1 + 2 = n / 2
    · rw [heffter3Mod0_pos_penult hn h4 heq, posDiagAbs_penult hn h4 heq]
    · have hlast : i.1 + 1 = n / 2 := by omega
      rw [heffter3Mod0_pos_last hn h4 hlast, posDiagAbs_last hn h4 hlast]

private lemma heffter3Mod0_neg_of_lt {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 < n / 2) :
    heffter3Mod0 n (negRowOrder n hn h4 i) (negRowOrder n hn h4 i) =
      some (-((n / 2 + 2 + i.1 : ℕ) : ℤ)) := by
  have hm4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  rw [heffter3Mod0_diag_apply, val_negRowOrder_of_lt hn h4 hi]
  simp only [show n / 2 + 2 + i.1 ≠ 0 by omega,
    show ¬ n / 2 + 2 + i.1 ≤ 2 * (n / 4) - 2 by omega,
    show n / 2 + 2 + i.1 ≠ 2 * (n / 4) - 1 by omega,
    show n / 2 + 2 + i.1 ≠ 2 * (n / 4) by omega,
    show n / 2 + 2 + i.1 ≠ 2 * (n / 4) + 1 by omega, ↓reduceIte]

private lemma heffter3Mod0_neg_penult {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 = n / 2) :
    heffter3Mod0 n (negRowOrder n hn h4 i) (negRowOrder n hn h4 i) =
      some (-((n / 2 - 1 : ℕ) : ℤ)) := by
  have hm4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  rw [heffter3Mod0_diag_apply, val_negRowOrder_of_eq hn h4 hi]
  simp only [↓reduceIte, Option.some.injEq]
  omega

private lemma heffter3Mod0_neg_last {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 1 = n / 2) :
    heffter3Mod0 n (negRowOrder n hn h4 i) (negRowOrder n hn h4 i) =
      some (-((n / 2 : ℕ) : ℤ)) := by
  have hm4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  rw [heffter3Mod0_diag_apply, val_negRowOrder_of_last hn h4 hi]
  simp only [show n / 2 + 1 = 2 * (n / 4) + 1 by omega, show 2 * (n / 4) + 1 ≠ 0 by omega,
    show ¬ 2 * (n / 4) + 1 ≤ 2 * (n / 4) - 2 by omega,
    show 2 * (n / 4) + 1 ≠ 2 * (n / 4) - 1 by omega,
    show 2 * (n / 4) + 1 ≠ 2 * (n / 4) by omega, ↓reduceIte, Option.some.injEq]
  omega

/-- Closed-form evaluation `negDiagAbs n hn h4 i = n / 2 + 2 + i.1` for `i.1 + 2 < n / 2`. -/
theorem negDiagAbs_eq_of_lt {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 < n / 2) : negDiagAbs n hn h4 i = n / 2 + 2 + i.1 := by
  rw [negDiagAbs_def, heffter3Mod0_neg_of_lt hn h4 hi, Option.getD_some, Int.natAbs_neg,
    Int.natAbs_natCast]

/-- Closed-form evaluation `negDiagAbs n hn h4 i = n / 2 - 1` at the penultimate index
`i.1 + 2 = n / 2`. -/
theorem negDiagAbs_penult {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 2 = n / 2) : negDiagAbs n hn h4 i = n / 2 - 1 := by
  rw [negDiagAbs_def, heffter3Mod0_neg_penult hn h4 hi, Option.getD_some, Int.natAbs_neg,
    Int.natAbs_natCast]

/-- Closed-form evaluation `negDiagAbs n hn h4 i = n / 2` at the last index `i.1 + 1 = n / 2`. -/
theorem negDiagAbs_last {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {i : Fin (n / 2)}
    (hi : i.1 + 1 = n / 2) : negDiagAbs n hn h4 i = n / 2 := by
  rw [negDiagAbs_def, heffter3Mod0_neg_last hn h4 hi, Option.getD_some, Int.natAbs_neg,
    Int.natAbs_natCast]

/-- Every main-diagonal entry of `heffter3Mod0 n` along `negRowOrder n hn h4` is negative and equals
`some (-(negDiagAbs n hn h4 i : ℤ))`. -/
theorem heffter3Mod0_negRowOrder_eq {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    heffter3Mod0 n (negRowOrder n hn h4 i) (negRowOrder n hn h4 i) =
      some (-(negDiagAbs n hn h4 i : ℤ)) := by
  by_cases hlt : i.1 + 2 < n / 2
  · rw [heffter3Mod0_neg_of_lt hn h4 hlt, negDiagAbs_eq_of_lt hn h4 hlt]
  · by_cases heq : i.1 + 2 = n / 2
    · rw [heffter3Mod0_neg_penult hn h4 heq, negDiagAbs_penult hn h4 heq]
    · have hlast : i.1 + 1 = n / 2 := by omega
      rw [heffter3Mod0_neg_last hn h4 hlast, negDiagAbs_last hn h4 hlast]

end DiagMagnitudes

/-! ### Main-diagonal substituted array `heffterSubstB` (`B`) -/

section SubstArray

/-- Partial `n × n` integer array `B` obtained from `heffter3Mod0 n` by replacing each positive
main-diagonal entry at `posRowOrder n hn i` with `posDiagAbs n hn (diagPerm n i) + 4 * n + 2` and
each negative main-diagonal entry at `negRowOrder n hn h4 i` with
`-(negDiagAbs n hn h4 (diagPerm n i) + 4 * n + 2)`, leaving all off-diagonal cells unchanged. -/
def heffterSubstB (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) : Fin n → Fin n → Option ℤ :=
  fun r c ↦
    if r = c then
      match (posNegRowEquiv n hn h4).symm r with
      | Sum.inl i => some ((posDiagAbs n hn (diagPerm n i) : ℤ) + 4 * (n : ℤ) + 2)
      | Sum.inr i => some (-((negDiagAbs n hn h4 (diagPerm n i) : ℤ) + 4 * (n : ℤ) + 2))
    else
      heffter3Mod0 n r c

lemma heffterSubstB_def (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    heffterSubstB n hn h4 = fun r c ↦
      if r = c then
        match (posNegRowEquiv n hn h4).symm r with
        | Sum.inl i => some ((posDiagAbs n hn (diagPerm n i) : ℤ) + 4 * (n : ℤ) + 2)
        | Sum.inr i => some (-((negDiagAbs n hn h4 (diagPerm n i) : ℤ) + 4 * (n : ℤ) + 2))
      else
        heffter3Mod0 n r c := rfl

/-- Off the main diagonal (`r ≠ c`), `heffterSubstB n hn h4` coincides with `heffter3Mod0 n`. -/
@[simp] theorem heffterSubstB_off_diag {n : ℕ} {hn : 4 ≤ n} {h4 : 4 ∣ n} {r c : Fin n}
    (hne : r ≠ c) :
    heffterSubstB n hn h4 r c = heffter3Mod0 n r c := by
  simp [heffterSubstB, hne]

@[simp] theorem heffterSubstB_posRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    heffterSubstB n hn h4 (posRowOrder n hn i) (posRowOrder n hn i) =
      some ((posDiagAbs n hn (diagPerm n i) : ℤ) + 4 * (n : ℤ) + 2) := by
  simp [heffterSubstB]

@[simp] theorem heffterSubstB_negRowOrder (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (i : Fin (n / 2)) :
    heffterSubstB n hn h4 (negRowOrder n hn h4 i) (negRowOrder n hn h4 i) =
      some (-((negDiagAbs n hn h4 (diagPerm n i) : ℤ) + 4 * (n : ℤ) + 2)) := by
  simp [heffterSubstB]

private lemma isSome_heffterSubstB_eq (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (r c : Fin n) :
    (heffterSubstB n hn h4 r c).isSome = (heffter3Mod0 n r c).isSome := by
  by_cases hrc : r = c
  · rcases hrc with rfl
    simp only [heffterSubstB, ↓reduceIte, heffter3Mod0_diag_apply, Option.isSome_some]
    cases (posNegRowEquiv n hn h4).symm r <;> rfl
  · rw [heffterSubstB_off_diag hrc]

/-- Every filled cell of `heffterSubstB n hn h4` lies on one of the three diagonals `0`, `1`, or
`-1` in `Fin n`. -/
theorem heffterSubstB_mem_diags {n : ℕ} [NeZero n] {hn : 4 ≤ n} {h4 : 4 ∣ n} {r c : Fin n}
    (hc : (heffterSubstB n hn h4 r c).isSome) :
    c - r ∈ ({0, 1, -1} : Finset (Fin n)) := by
  rw [isSome_heffterSubstB_eq] at hc
  exact heffter3Mod0_mem_diags hc

@[simp] theorem rowCount_heffterSubstB (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (r : Fin n) :
    rowCount (heffterSubstB n hn h4) r = 3 := by
  have hcnt := (isIntRelativeHeffterArrayInt_heffter3Mod0 h4 hn).2.2.1 r
  rw [rowCount_def] at hcnt ⊢
  simpa only [isSome_heffterSubstB_eq] using hcnt

@[simp] theorem colCount_heffterSubstB (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (c : Fin n) :
    colCount (heffterSubstB n hn h4) c = 3 := by
  have hcnt := (isIntRelativeHeffterArrayInt_heffter3Mod0 h4 hn).2.2.2.1 c
  rw [colCount_def] at hcnt ⊢
  simpa only [isSome_heffterSubstB_eq] using hcnt

/-- Every filled entry of `heffterSubstB n hn h4` is nonzero. -/
theorem heffterSubstB_ne_zero {n : ℕ} {hn : 4 ≤ n} {h4 : 4 ∣ n} {r c : Fin n} {z : ℤ}
    (hz : heffterSubstB n hn h4 r c = some z) : z ≠ 0 := by
  by_cases hrc : r = c
  · rcases hrc with rfl
    simp only [heffterSubstB, ↓reduceIte] at hz
    cases hs : (posNegRowEquiv n hn h4).symm r with
    | inl i => rw [hs, Option.some.injEq] at hz; omega
    | inr i => rw [hs, Option.some.injEq] at hz; omega
  · rw [heffterSubstB_off_diag hrc] at hz
    exact (isIntRelativeHeffterArrayInt_heffter3Mod0 h4 hn).2.2.2.2.1 r c z hz

/-- Expresses the `r`-th row sum of `heffterSubstB n hn h4` as the diagonal change from
`heffter3Mod0 n`. -/
lemma rowSum_heffterSubstB_eq_diag_diff (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (r : Fin n) :
    rowSum (heffterSubstB n hn h4) r =
      (heffterSubstB n hn h4 r r).getD 0 - (heffter3Mod0 n r r).getD 0 := by
  have hzero := (isIntRelativeHeffterArrayInt_heffter3Mod0 h4 hn).2.2.2.2.2.2.1 r
  rw [rowSum_def] at hzero ⊢
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hzero ⊢
  have hoff : ∑ c ∈ Finset.univ.erase r, (heffterSubstB n hn h4 r c).getD 0 =
      ∑ c ∈ Finset.univ.erase r, (heffter3Mod0 n r c).getD 0 :=
    Finset.sum_congr rfl fun c hc ↦ by
      rw [heffterSubstB_off_diag (Finset.ne_of_mem_erase hc).symm]
  rw [hoff]; omega

private lemma colSum_heffterSubstB_eq_diag_diff (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (r : Fin n) :
    colSum (heffterSubstB n hn h4) r =
      (heffterSubstB n hn h4 r r).getD 0 - (heffter3Mod0 n r r).getD 0 := by
  have hzero := (isIntRelativeHeffterArrayInt_heffter3Mod0 h4 hn).2.2.2.2.2.2.2 r
  rw [colSum_def] at hzero ⊢
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hzero ⊢
  have hoff : ∑ i ∈ Finset.univ.erase r, (heffterSubstB n hn h4 i r).getD 0 =
      ∑ i ∈ Finset.univ.erase r, (heffter3Mod0 n i r).getD 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [heffterSubstB_off_diag (Finset.ne_of_mem_erase hi)]
  rw [hoff]; omega

/-- Since `heffterSubstB n hn h4` modifies only main-diagonal cells of `heffter3Mod0 n` (whose row
and column sums vanish), its `r`-th row sum equals its `r`-th column sum for every `r : Fin n`. -/
theorem rowSum_eq_colSum_heffterSubstB (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (r : Fin n) :
    rowSum (heffterSubstB n hn h4) r = colSum (heffterSubstB n hn h4) r := by
  rw [rowSum_heffterSubstB_eq_diag_diff n hn h4 r, colSum_heffterSubstB_eq_diag_diff n hn h4 r]

private lemma mem_diag_support_heffter3Mod0_iff {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) {m : ℕ} :
    m ∈ supportFinset (fun r c ↦ if c = r then heffter3Mod0 n r c else none) ↔
      (∃ j : Fin (n / 2), posDiagAbs n hn j = m) ∨
        (∃ j : Fin (n / 2), negDiagAbs n hn h4 j = m) := by
  rw [mem_supportFinset]
  constructor
  · rintro ⟨r, c, z, hz, rfl⟩
    by_cases hcr : c = r
    · rw [hcr] at hz
      simp only [↓reduceIte] at hz
      obtain ⟨s, hs⟩ := (posNegRowEquiv n hn h4).surjective r
      rcases s with j | j
      · rw [← hs, posNegRowEquiv_inl] at hz
        exact Or.inl ⟨j, by rw [posDiagAbs_def, hz, Option.getD_some]⟩
      · rw [← hs, posNegRowEquiv_inr] at hz
        exact Or.inr ⟨j, by rw [negDiagAbs_def, hz, Option.getD_some]⟩
    · simp [hcr] at hz
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨posRowOrder n hn j, posRowOrder n hn j, (posDiagAbs n hn j : ℤ),
        by simp only [↓reduceIte, heffter3Mod0_posRowOrder_eq hn h4 j], Int.natAbs_natCast _⟩
    · exact ⟨negRowOrder n hn h4 j, negRowOrder n hn h4 j, -(negDiagAbs n hn h4 j : ℤ),
        by simp only [↓reduceIte, heffter3Mod0_negRowOrder_eq hn h4 j], by simp⟩

/-- The main diagonal of `heffterSubstB n hn h4` has support `[4 * n + 3, 5 * n + 2]`. -/
theorem supportFinset_heffterSubstB_diag (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    supportFinset (fun r c ↦ if c = r then heffterSubstB n hn h4 r c else none) =
      Finset.Icc (4 * n + 3) (5 * n + 2) := by
  have hdiagA := supportFinset_heffter3Mod0_diag h4 hn
  ext k
  rw [mem_supportFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨r, c, z, hz, rfl⟩
    by_cases hcr : c = r
    · rw [hcr] at hz
      simp only [↓reduceIte] at hz
      obtain ⟨s, hs⟩ := (posNegRowEquiv n hn h4).surjective r
      rcases s with i | i
      · rw [← hs, posNegRowEquiv_inl, heffterSubstB_posRowOrder, Option.some.injEq] at hz
        have hmem : posDiagAbs n hn (diagPerm n i) ∈ Finset.Icc 1 n := by
          rw [← hdiagA, mem_diag_support_heffter3Mod0_iff hn h4]
          exact Or.inl ⟨diagPerm n i, rfl⟩
        rw [Finset.mem_Icc] at hmem
        subst hz; omega
      · rw [← hs, posNegRowEquiv_inr, heffterSubstB_negRowOrder, Option.some.injEq] at hz
        have hmem : negDiagAbs n hn h4 (diagPerm n i) ∈ Finset.Icc 1 n := by
          rw [← hdiagA, mem_diag_support_heffter3Mod0_iff hn h4]
          exact Or.inr ⟨diagPerm n i, rfl⟩
        rw [Finset.mem_Icc] at hmem
        subst hz; omega
    · simp [hcr] at hz
  · rintro ⟨hk1, hk2⟩
    have hm : k - (4 * n + 2) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← hdiagA, mem_diag_support_heffter3Mod0_iff hn h4] at hm
    rcases hm with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨posRowOrder n hn ((diagPerm n).symm j), posRowOrder n hn ((diagPerm n).symm j),
        (posDiagAbs n hn j : ℤ) + 4 * (n : ℤ) + 2, by simp, by omega⟩
    · exact ⟨negRowOrder n hn h4 ((diagPerm n).symm j), negRowOrder n hn h4 ((diagPerm n).symm j),
        -((negDiagAbs n hn h4 j : ℤ) + 4 * (n : ℤ) + 2), by simp, by omega⟩

/-- The off-diagonal part of `heffterSubstB n hn h4` has support
`[n + 1, 3 * n + 1] \ {2 * n + 1}`. -/
theorem supportFinset_heffterSubstB_outer (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    supportFinset (fun r c ↦ if c ≠ r then heffterSubstB n hn h4 r c else none) =
      (Finset.Icc (n + 1) (3 * n + 1)).erase (2 * n + 1) := by
  have heq : (fun r c ↦ if c ≠ r then heffterSubstB n hn h4 r c else none) =
      (fun r c ↦ if c ≠ r then heffter3Mod0 n r c else none) := by
    ext r c; by_cases hcr : c = r <;> simp [hcr, Ne.symm]
  rw [heq]; exact supportFinset_heffter3Mod0_outer h4 hn

/-- Total support finset of `heffterSubstB n hn h4` equals
`([n + 1, 3 * n + 1] \ {2 * n + 1}) ∪ [4 * n + 3, 5 * n + 2]`. -/
theorem supportFinset_heffterSubstB (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) :
    supportFinset (heffterSubstB n hn h4) =
      (Finset.Icc (n + 1) (3 * n + 1)).erase (2 * n + 1) ∪ Finset.Icc (4 * n + 3) (5 * n + 2) := by
  let O := fun r c : Fin n ↦ if c ≠ r then heffterSubstB n hn h4 r c else none
  let D := fun r c : Fin n ↦ if c = r then heffterSubstB n hn h4 r c else none
  have hdisj : DisjointCells O D := disjointCells_iff.mpr fun r c ↦ by
    by_cases h : c = r <;> [exact Or.inl (by simp [O, h]); exact Or.inr (by simp [D, h])]
  have hov : overlayArray O D = heffterSubstB n hn h4 := by
    ext r c; by_cases h : c = r <;> simp [overlayArray_apply, O, D, h]
  rw [← hov, supportFinset_overlayArray hdisj, supportFinset_heffterSubstB_outer n hn h4,
    supportFinset_heffterSubstB_diag n hn h4]

end SubstArray

end Papers.arxiv_2609_24399
