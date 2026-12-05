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

public import Papers.arxiv_2602_20182.Basic
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic

import Mathlib.Data.Nat.Bitwise

/-!
# Symmetries, Diagonals, and Doubling Self-Similarity in the Chocolate Game

This module formalizes Propositions 3.1–3.2 and Theorem 3.3 in Section 3 (*Recursive Structure of
P-Positions*) of Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the
Chocolate Game"* (`arXiv:2602.20182`), proved in Lean under standard Lean axioms.

## Mathematical Overview

1. **Symmetries (`cellValue_symm_*`, `pPositions_symmetry`, `pattern_symmetry`)**:
   The square cell value `cellValue m m i j` is invariant under the reflections
   `(i, j) ↦ (i, m + 1 - j)`, `(i, j) ↦ (m + 1 - i, j)`, and diagonal transposition
   `(i, j) ↦ (j, i)`. Consequently, `pPositions m m` and `pattern m m` inherit horizontal,
   vertical, and diagonal symmetries.

2. **Diagonals (`mem_pPositions_diag`, `mem_pPositions_antiDiag`, `pattern_nonempty`)**:
   Every cell `(k, k)` on the main diagonal and `(k, m + 1 - k)` on the anti-diagonal (`1 ≤ k ≤ m`)
   is a P-position of `C_{m,m}`, so `pattern m m` is nonempty for all `m > 0`.

3. **Doubling Self-Similarity (`squareValue_doubling`, `pattern_two_mul`,
   `pattern_areSimilar_two_mul`)**:
   For `1 ≤ i, j ≤ m`, all four cells in the `2 × 2` block `{2i - 1, 2i} × {2j - 1, 2j}` of
   `C_{2m,2m}` have the same binary indicator `squareValue` as `(i, j)` in `C_{m,m}`. Thus
   `pattern (2 * m) (2 * m) = scaleSet 2 (pattern m m)`, establishing geometric similarity
   `Set.AreSimilar (pattern m m) (pattern (2 * m) (2 * m))`.

## Main declarations

- `Papers.arxiv_2602_20182.cellValue_symm_snd`,
  `Papers.arxiv_2602_20182.cellValue_symm_fst`,
  `Papers.arxiv_2602_20182.cellValue_symm_swap`
- `Papers.arxiv_2602_20182.mem_pPositions_symm_snd`,
  `Papers.arxiv_2602_20182.mem_pPositions_symm_fst`,
  `Papers.arxiv_2602_20182.mem_pPositions_symm_swap`,
  `Papers.arxiv_2602_20182.pPositions_symmetry`,
  `Papers.arxiv_2602_20182.pPositions_symmetry_iff`,
  `Papers.arxiv_2602_20182.mem_pattern_symm_fst`,
  `Papers.arxiv_2602_20182.mem_pattern_symm_snd`,
  `Papers.arxiv_2602_20182.mem_pattern_symm_swap`,
  `Papers.arxiv_2602_20182.pattern_symmetry`
- `Papers.arxiv_2602_20182.mem_pPositions_diag`,
  `Papers.arxiv_2602_20182.mem_pPositions_antiDiag`,
  `Papers.arxiv_2602_20182.pattern_nonempty`
- `Papers.arxiv_2602_20182.cellValue_doubling`,
  `Papers.arxiv_2602_20182.squareValue_doubling`,
  `Papers.arxiv_2602_20182.pattern_two_mul`,
  `Papers.arxiv_2602_20182.pattern_areSimilar_two_mul`

## Source correspondence

- `main.tex` (Section 3, lines 197–285):
  - Proposition 3.1: `cellValue_symm_snd`, `cellValue_symm_fst`,
    `cellValue_symm_swap`, `mem_pPositions_symm_snd`, `mem_pPositions_symm_fst`,
    `mem_pPositions_symm_swap`, `pPositions_symmetry`, `pPositions_symmetry_iff`,
    `mem_pattern_symm_fst`, `mem_pattern_symm_snd`, `mem_pattern_symm_swap`,
    `pattern_symmetry`.
  - Proposition 3.2: `mem_pPositions_diag`, `mem_pPositions_antiDiag`,
    `pattern_nonempty`.
  - Theorem 3.3: `cellValue_doubling`, `squareValue_doubling`,
    `pattern_two_mul`, `pattern_areSimilar_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

open Function Set

/-! ### Private Euclidean and Bitwise Helpers -/

section Helpers

private lemma vec2_eq_iff (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
  · simpa using congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma two_smul_vec2 (a b : ℝ) :
    (2 : ℝ) • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[2 * a, 2 * b] := by
  ext k
  fin_cases k <;> simp [PiLp.smul_apply, smul_eq_mul]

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

end Helpers

/-! ### 1. Symmetries of Cell Values, P-Positions, and Patterns -/

section Symmetry

/-- Reflection symmetry of `cellValue m m` in the second coordinate:
`cellValue m m i (m + 1 - j) = cellValue m m i j`. -/
theorem cellValue_symm_snd (m : ℕ) (i j : ℤ) :
    cellValue m m i ((m : ℤ) + 1 - j) = cellValue m m i j := by
  rw [cellValue_def, cellValue_def]
  have h1 : ((m : ℤ) + 1 - j - 1).toNat = ((m : ℤ) - j).toNat := by congr 1; omega
  have h2 : ((m : ℤ) - ((m : ℤ) + 1 - j)).toNat = (j - 1).toNat := by congr 1; omega
  rw [h1, h2]
  ac_rfl

/-- Reflection symmetry of `cellValue m m` in the first coordinate:
`cellValue m m (m + 1 - i) j = cellValue m m i j`. -/
theorem cellValue_symm_fst (m : ℕ) (i j : ℤ) :
    cellValue m m ((m : ℤ) + 1 - i) j = cellValue m m i j := by
  rw [cellValue_def, cellValue_def]
  have h1 : ((m : ℤ) + 1 - i - 1).toNat = ((m : ℤ) - i).toNat := by congr 1; omega
  have h2 : ((m : ℤ) - ((m : ℤ) + 1 - i)).toNat = (i - 1).toNat := by congr 1; omega
  rw [h1, h2]
  ac_rfl

/-- Diagonal transposition symmetry of `cellValue m m`:
`cellValue m m j i = cellValue m m i j`. -/
theorem cellValue_symm_swap (m : ℕ) (i j : ℤ) :
    cellValue m m j i = cellValue m m i j := by
  rw [cellValue_def, cellValue_def]
  ac_rfl

/-- Reflection symmetry of `pPositions m m` in the second coordinate: for `(i, j) ∈ board m m`,
`(i, m - j + 1) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m`. -/
theorem mem_pPositions_symm_snd {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m) :
    (i, (m : ℤ) - j + 1) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m := by
  rw [mem_board_iff] at hij
  have hij' : (i, (m : ℤ) - j + 1) ∈ board m m := by
    rw [mem_board_iff]
    omega
  rw [mem_pPositions_iff hij', mem_pPositions_iff (mem_board_iff.mpr hij)]
  have heq : (m : ℤ) - j + 1 = (m : ℤ) + 1 - j := by omega
  rw [heq, cellValue_symm_snd]

/-- Reflection symmetry of `pPositions m m` in the first coordinate: for `(i, j) ∈ board m m`,
`(m - i + 1, j) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m`. -/
theorem mem_pPositions_symm_fst {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m) :
    ((m : ℤ) - i + 1, j) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m := by
  rw [mem_board_iff] at hij
  have hij' : ((m : ℤ) - i + 1, j) ∈ board m m := by
    rw [mem_board_iff]
    omega
  rw [mem_pPositions_iff hij', mem_pPositions_iff (mem_board_iff.mpr hij)]
  have heq : (m : ℤ) - i + 1 = (m : ℤ) + 1 - i := by omega
  rw [heq, cellValue_symm_fst]

/-- Diagonal transposition symmetry of `pPositions m m`: for `(i, j) ∈ board m m`,
`(j, i) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m`. -/
theorem mem_pPositions_symm_swap {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m) :
    (j, i) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m := by
  rw [mem_board_iff] at hij
  have hij' : (j, i) ∈ board m m := by
    rw [mem_board_iff]
    omega
  rw [mem_pPositions_iff hij', mem_pPositions_iff (mem_board_iff.mpr hij), cellValue_symm_swap]

/-- Combined equivalence form of the four-fold symmetry of `pPositions m m`: for
`(i, j) ∈ board m m`, membership in `pPositions m m` is equivalent across `(i, j)`,
`(i, m - j + 1)`, `(m - i + 1, j)`, and `(j, i)`. -/
theorem pPositions_symmetry_iff {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m) :
    ((i, j) ∈ pPositions m m ↔ (i, (m : ℤ) - j + 1) ∈ pPositions m m) ∧
    ((i, j) ∈ pPositions m m ↔ ((m : ℤ) - i + 1, j) ∈ pPositions m m) ∧
    ((i, j) ∈ pPositions m m ↔ (j, i) ∈ pPositions m m) :=
  ⟨(mem_pPositions_symm_snd hij).symm, (mem_pPositions_symm_fst hij).symm,
    (mem_pPositions_symm_swap hij).symm⟩

/-- For `(i, j) ∈ board m m`, the four cells `(i, j)`, `(i, m - j + 1)`, `(m - i + 1, j)`, and
`(j, i)` are either all in `pPositions m m` or all not in `pPositions m m`. -/
theorem pPositions_symmetry {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m) :
    ((i, j) ∈ pPositions m m ∧ (i, (m : ℤ) - j + 1) ∈ pPositions m m ∧
      ((m : ℤ) - i + 1, j) ∈ pPositions m m ∧ (j, i) ∈ pPositions m m) ∨
    ((i, j) ∉ pPositions m m ∧ (i, (m : ℤ) - j + 1) ∉ pPositions m m ∧
      ((m : ℤ) - i + 1, j) ∉ pPositions m m ∧ (j, i) ∉ pPositions m m) := by
  obtain ⟨h1, h2, h3⟩ := pPositions_symmetry_iff hij
  by_cases h : (i, j) ∈ pPositions m m
  · exact .inl ⟨h, h1.mp h, h2.mp h, h3.mp h⟩
  · exact .inr ⟨h, fun h' ↦ h (h1.mpr h'), fun h' ↦ h (h2.mpr h'), fun h' ↦ h (h3.mpr h')⟩

private lemma mem_pattern_symm_fst_imp {m : ℕ} {x y : ℝ}
    (h : !₂[x, y] ∈ pattern m m) :
    !₂[(m : ℝ) - x, y] ∈ pattern m m := by
  rcases mem_pattern_iff.mp h with ⟨i, j, hij, u, v, hu0, hu1, hv0, hv1, hvec⟩
  rw [vec2_eq_iff] at hvec
  rcases hvec with ⟨rfl, rfl⟩
  have hij' : ((m : ℤ) - i + 1, j) ∈ pPositions m m :=
    (mem_pPositions_symm_fst (pPositions_subset_board m m hij)).mpr hij
  refine mem_pattern_iff.mpr ⟨(m : ℤ) - i + 1, j, hij', 1 - u, v,
    by linarith, by linarith, hv0, hv1, ?_⟩
  rw [vec2_eq_iff]
  push_cast
  constructor <;> ring

private lemma mem_pattern_symm_snd_imp {m : ℕ} {x y : ℝ}
    (h : !₂[x, y] ∈ pattern m m) :
    !₂[x, (m : ℝ) - y] ∈ pattern m m := by
  rcases mem_pattern_iff.mp h with ⟨i, j, hij, u, v, hu0, hu1, hv0, hv1, hvec⟩
  rw [vec2_eq_iff] at hvec
  rcases hvec with ⟨rfl, rfl⟩
  have hij' : (i, (m : ℤ) - j + 1) ∈ pPositions m m :=
    (mem_pPositions_symm_snd (pPositions_subset_board m m hij)).mpr hij
  refine mem_pattern_iff.mpr ⟨i, (m : ℤ) - j + 1, hij', u, 1 - v,
    hu0, hu1, by linarith, by linarith, ?_⟩
  rw [vec2_eq_iff]
  push_cast
  constructor <;> ring

private lemma mem_pattern_symm_swap_imp {m : ℕ} {x y : ℝ}
    (h : !₂[x, y] ∈ pattern m m) :
    !₂[y, x] ∈ pattern m m := by
  rcases mem_pattern_iff.mp h with ⟨i, j, hij, u, v, hu0, hu1, hv0, hv1, hvec⟩
  rw [vec2_eq_iff] at hvec
  rcases hvec with ⟨rfl, rfl⟩
  have hij' : (j, i) ∈ pPositions m m :=
    (mem_pPositions_symm_swap (pPositions_subset_board m m hij)).mpr hij
  exact mem_pattern_iff.mpr ⟨j, i, hij', v, u, hv0, hv1, hu0, hu1, rfl⟩

/-- Geometric horizontal reflection symmetry of `pattern m m`:
`!₂[x, y] ∈ pattern m m ↔ !₂[(m : ℝ) - x, y] ∈ pattern m m`. -/
theorem mem_pattern_symm_fst (m : ℕ) (x y : ℝ) :
    !₂[x, y] ∈ pattern m m ↔ !₂[(m : ℝ) - x, y] ∈ pattern m m :=
  ⟨mem_pattern_symm_fst_imp, fun h ↦ by simpa [sub_sub_cancel] using mem_pattern_symm_fst_imp h⟩

/-- Geometric vertical reflection symmetry of `pattern m m`:
`!₂[x, y] ∈ pattern m m ↔ !₂[x, (m : ℝ) - y] ∈ pattern m m`. -/
theorem mem_pattern_symm_snd (m : ℕ) (x y : ℝ) :
    !₂[x, y] ∈ pattern m m ↔ !₂[x, (m : ℝ) - y] ∈ pattern m m :=
  ⟨mem_pattern_symm_snd_imp, fun h ↦ by simpa [sub_sub_cancel] using mem_pattern_symm_snd_imp h⟩

/-- Geometric diagonal reflection symmetry of `pattern m m`:
`!₂[x, y] ∈ pattern m m ↔ !₂[y, x] ∈ pattern m m`. -/
theorem mem_pattern_symm_swap (m : ℕ) (x y : ℝ) :
    !₂[x, y] ∈ pattern m m ↔ !₂[y, x] ∈ pattern m m :=
  ⟨mem_pattern_symm_swap_imp, mem_pattern_symm_swap_imp⟩

/-- Geometric horizontal, vertical, and diagonal reflection symmetries of `pattern m m` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem pattern_symmetry (m : ℕ) (x y : ℝ) :
    (!₂[x, y] ∈ pattern m m ↔ !₂[(m : ℝ) - x, y] ∈ pattern m m) ∧
    (!₂[x, y] ∈ pattern m m ↔ !₂[x, (m : ℝ) - y] ∈ pattern m m) ∧
    (!₂[x, y] ∈ pattern m m ↔ !₂[y, x] ∈ pattern m m) :=
  ⟨mem_pattern_symm_fst m x y, mem_pattern_symm_snd m x y, mem_pattern_symm_swap m x y⟩

end Symmetry

/-! ### 2. Diagonal P-Positions and Nonemptiness -/

section Diagonal

/-- Every cell `(k, k)` on the main diagonal (`1 ≤ k ≤ m`) is a P-position of `C_{m,m}`. -/
theorem mem_pPositions_diag {m : ℕ} {k : ℤ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (k, k) ∈ pPositions m m := by
  have hk : (k, k) ∈ board m m := mem_board_iff.mpr ⟨hk1, hkm, hk1, hkm⟩
  rw [nimCriterion hk, Nat.xor_self, Nat.zero_xor, Nat.xor_self]

/-- Every cell `(k, m + 1 - k)` on the anti-diagonal (`1 ≤ k ≤ m`) is a P-position of
`C_{m,m}`. -/
theorem mem_pPositions_antiDiag {m : ℕ} {k : ℤ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (k, (m : ℤ) + 1 - k) ∈ pPositions m m := by
  have hk : (k, k) ∈ board m m := mem_board_iff.mpr ⟨hk1, hkm, hk1, hkm⟩
  have heq : (m : ℤ) + 1 - k = (m : ℤ) - k + 1 := by omega
  rw [heq, mem_pPositions_symm_snd hk]
  exact mem_pPositions_diag hk1 hkm

/-- For every positive integer `m`, the geometric pattern `pattern m m` is nonempty. -/
theorem pattern_nonempty {m : ℕ} (hm : 0 < m) : (pattern m m).Nonempty := by
  have h1m : (1 : ℤ) ≤ m := by exact_mod_cast hm
  refine ⟨!₂[(1 : ℝ), (1 : ℝ)], mem_pattern_iff.mpr
    ⟨1, 1, mem_pPositions_diag le_rfl h1m, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, ?_⟩⟩
  rw [vec2_eq_iff]
  norm_num

end Diagonal

/-! ### 3. Doubling Self-Similarity -/

section Doubling

/-- Cell-value doubling identity: for `1 ≤ i ≤ m` and `1 ≤ j ≤ m`, all four cells in the `2 × 2`
block `{2i - 1, 2i} × {2j - 1, 2j}` of `C_{2m,2m}` have cell value `2 * cellValue m m i j`. -/
theorem cellValue_doubling {m : ℕ} {i j : ℤ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    cellValue (2 * m) (2 * m) (2 * i) (2 * j) = 2 * cellValue m m i j ∧
    cellValue (2 * m) (2 * m) (2 * i - 1) (2 * j) = 2 * cellValue m m i j ∧
    cellValue (2 * m) (2 * m) (2 * i) (2 * j - 1) = 2 * cellValue m m i j ∧
    cellValue (2 * m) (2 * m) (2 * i - 1) (2 * j - 1) = 2 * cellValue m m i j := by
  set a := (i - 1).toNat
  set b := (j - 1).toNat
  set c := ((m : ℤ) - i).toNat
  set d := ((m : ℤ) - j).toNat
  have ha1 : (2 * i - 1).toNat = 2 * a + 1 := by omega
  have ha0 : (2 * i - 1 - 1).toNat = 2 * a := by omega
  have hb1 : (2 * j - 1).toNat = 2 * b + 1 := by omega
  have hb0 : (2 * j - 1 - 1).toNat = 2 * b := by omega
  have hc0 : (((2 * m : ℕ) : ℤ) - 2 * i).toNat = 2 * c := by omega
  have hc1 : (((2 * m : ℕ) : ℤ) - (2 * i - 1)).toNat = 2 * c + 1 := by omega
  have hd0 : (((2 * m : ℕ) : ℤ) - 2 * j).toNat = 2 * d := by omega
  have hd1 : (((2 * m : ℕ) : ℤ) - (2 * j - 1)).toNat = 2 * d + 1 := by omega
  simp only [cellValue_def, ha1, ha0, hb1, hb0, hc0, hc1, hd0, hd1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [two_mul_add_one_xor_two_mul_add_one, two_mul_xor_two_mul, two_mul_xor_two_mul]
  · rw [two_mul_xor_two_mul_add_one, two_mul_add_one_xor_two_mul_add_one, two_mul_xor_two_mul]
  · rw [two_mul_add_one_xor_two_mul, two_mul_add_one_xor_two_mul,
      two_mul_add_one_xor_two_mul_add_one]
  · rw [two_mul_xor_two_mul, two_mul_xor_two_mul_add_one, two_mul_add_one_xor_two_mul_add_one]

/-- Block constancy of `squareValue` under doubling: for `1 ≤ i ≤ m` and `1 ≤ j ≤ m`, all four
cells `(2i, 2j)`, `(2i - 1, 2j)`, `(2i, 2j - 1)`, and `(2i - 1, 2j - 1)` in `C_{2m,2m}` have the
same `squareValue` as `(i, j)` in `C_{m,m}`. -/
theorem squareValue_doubling {m : ℕ} {i j : ℤ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    squareValue (2 * m) (2 * i) (2 * j) = squareValue m i j ∧
    squareValue (2 * m) (2 * i - 1) (2 * j) = squareValue m i j ∧
    squareValue (2 * m) (2 * i) (2 * j - 1) = squareValue m i j ∧
    squareValue (2 * m) (2 * i - 1) (2 * j - 1) = squareValue m i j := by
  obtain ⟨h11, h01, h10, h00⟩ := cellValue_doubling hi1 him hj1 hjm
  simp only [squareValue_def, h11, h01, h10, h00, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    and_self]

/-- Doubling self-similarity of the geometric pattern: for every natural number `m`,
`pattern (2 * m) (2 * m) = scaleSet 2 (pattern m m)`. -/
theorem pattern_two_mul (m : ℕ) :
    pattern (2 * m) (2 * m) = scaleSet 2 (pattern m m) := by
  ext q
  rw [mem_scaleSet_iff]
  constructor
  · rintro hq
    rcases mem_pattern_iff.mp hq with ⟨I, J, hIJ, X, Y, hX0, hX1, hY0, hY1, rfl⟩
    have hB := mem_board_iff.mp (pPositions_subset_board (2 * m) (2 * m) hIJ)
    have hsq := (mem_pPositions_sq_iff_squareValue_eq_zero hB).mp hIJ
    dsimp only at hB
    have hI2 : I ≤ 2 * (m : ℤ) := by exact_mod_cast hB.2.1
    have hJ2 : J ≤ 2 * (m : ℤ) := by exact_mod_cast hB.2.2.2
    rcases Int.even_or_odd I with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases Int.even_or_odd J with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hi1 : 1 ≤ i := by omega
      have him : i ≤ m := by omega
      have hj1 : 1 ≤ j := by omega
      have hjm : j ≤ m := by omega
      have hdoub := (squareValue_doubling hi1 him hj1 hjm).1
      rw [show i + i = 2 * i by omega, show j + j = 2 * j by omega] at hsq ⊢
      have hij : (i, j) ∈ pPositions m m :=
        (mem_pPositions_sq_iff_squareValue_eq_zero
          (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr (hdoub.symm.trans hsq)
      refine ⟨!₂[(i : ℝ) - X / 2, (j : ℝ) - Y / 2],
        mem_pattern_iff.mpr ⟨i, j, hij, X / 2, Y / 2,
          by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
      rw [two_smul_vec2, vec2_eq_iff]
      push_cast
      constructor <;> ring
    · have hi1 : 1 ≤ i := by omega
      have him : i ≤ m := by omega
      have hj1 : 1 ≤ j + 1 := by omega
      have hjm : j + 1 ≤ m := by omega
      have hdoub := (squareValue_doubling hi1 him hj1 hjm).2.2.1
      rw [show i + i = 2 * i by omega, show 2 * j + 1 = 2 * (j + 1) - 1 by omega] at hsq ⊢
      have hij : (i, j + 1) ∈ pPositions m m :=
        (mem_pPositions_sq_iff_squareValue_eq_zero
          (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr (hdoub.symm.trans hsq)
      refine ⟨!₂[(i : ℝ) - X / 2, ((j + 1 : ℤ) : ℝ) - (Y + 1) / 2],
        mem_pattern_iff.mpr ⟨i, j + 1, hij, X / 2, (Y + 1) / 2,
          by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
      rw [two_smul_vec2, vec2_eq_iff]
      push_cast
      constructor <;> ring
    · have hi1 : 1 ≤ i + 1 := by omega
      have him : i + 1 ≤ m := by omega
      have hj1 : 1 ≤ j := by omega
      have hjm : j ≤ m := by omega
      have hdoub := (squareValue_doubling hi1 him hj1 hjm).2.1
      rw [show 2 * i + 1 = 2 * (i + 1) - 1 by omega, show j + j = 2 * j by omega] at hsq ⊢
      have hij : (i + 1, j) ∈ pPositions m m :=
        (mem_pPositions_sq_iff_squareValue_eq_zero
          (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr (hdoub.symm.trans hsq)
      refine ⟨!₂[((i + 1 : ℤ) : ℝ) - (X + 1) / 2, (j : ℝ) - Y / 2],
        mem_pattern_iff.mpr ⟨i + 1, j, hij, (X + 1) / 2, Y / 2,
          by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
      rw [two_smul_vec2, vec2_eq_iff]
      push_cast
      constructor <;> ring
    · have hi1 : 1 ≤ i + 1 := by omega
      have him : i + 1 ≤ m := by omega
      have hj1 : 1 ≤ j + 1 := by omega
      have hjm : j + 1 ≤ m := by omega
      have hdoub := (squareValue_doubling hi1 him hj1 hjm).2.2.2
      rw [show 2 * i + 1 = 2 * (i + 1) - 1 by omega,
        show 2 * j + 1 = 2 * (j + 1) - 1 by omega] at hsq ⊢
      have hij : (i + 1, j + 1) ∈ pPositions m m :=
        (mem_pPositions_sq_iff_squareValue_eq_zero
          (mem_board_iff.mpr ⟨hi1, him, hj1, hjm⟩)).mpr (hdoub.symm.trans hsq)
      refine ⟨!₂[((i + 1 : ℤ) : ℝ) - (X + 1) / 2, ((j + 1 : ℤ) : ℝ) - (Y + 1) / 2],
        mem_pattern_iff.mpr ⟨i + 1, j + 1, hij, (X + 1) / 2, (Y + 1) / 2,
          by linarith, by linarith, by linarith, by linarith, rfl⟩, ?_⟩
      rw [two_smul_vec2, vec2_eq_iff]
      push_cast
      constructor <;> ring
  · rintro ⟨p, hp, rfl⟩
    rcases mem_pattern_iff.mp hp with ⟨i, j, hij, x, y, hx0, hx1, hy0, hy1, rfl⟩
    have hB := mem_board_iff.mp (pPositions_subset_board m m hij)
    have hsq := (mem_pPositions_sq_iff_squareValue_eq_zero hB).mp hij
    dsimp only at hB
    have hdoub := squareValue_doubling hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
    rw [two_smul_vec2]
    rcases le_total (2 * x) 1 with hx_le | hx_ge <;>
      rcases le_total (2 * y) 1 with hy_le | hy_ge
    · have hB' : (2 * i, 2 * j) ∈ board (2 * m) (2 * m) := by
        rw [mem_board_iff]; omega
      have hij' : (2 * i, 2 * j) ∈ pPositions (2 * m) (2 * m) :=
        (mem_pPositions_sq_iff_squareValue_eq_zero hB').mpr (hdoub.1.trans hsq)
      refine mem_pattern_iff.mpr ⟨2 * i, 2 * j, hij', 2 * x, 2 * y,
        by linarith, hx_le, by linarith, hy_le, ?_⟩
      rw [vec2_eq_iff]
      push_cast
      constructor <;> ring
    · have hB' : (2 * i, 2 * j - 1) ∈ board (2 * m) (2 * m) := by
        rw [mem_board_iff]; omega
      have hij' : (2 * i, 2 * j - 1) ∈ pPositions (2 * m) (2 * m) :=
        (mem_pPositions_sq_iff_squareValue_eq_zero hB').mpr (hdoub.2.2.1.trans hsq)
      refine mem_pattern_iff.mpr ⟨2 * i, 2 * j - 1, hij', 2 * x, 2 * y - 1,
        by linarith, hx_le, by linarith, by linarith, ?_⟩
      rw [vec2_eq_iff]
      push_cast
      constructor <;> ring
    · have hB' : (2 * i - 1, 2 * j) ∈ board (2 * m) (2 * m) := by
        rw [mem_board_iff]; omega
      have hij' : (2 * i - 1, 2 * j) ∈ pPositions (2 * m) (2 * m) :=
        (mem_pPositions_sq_iff_squareValue_eq_zero hB').mpr (hdoub.2.1.trans hsq)
      refine mem_pattern_iff.mpr ⟨2 * i - 1, 2 * j, hij', 2 * x - 1, 2 * y,
        by linarith, by linarith, by linarith, hy_le, ?_⟩
      rw [vec2_eq_iff]
      push_cast
      constructor <;> ring
    · have hB' : (2 * i - 1, 2 * j - 1) ∈ board (2 * m) (2 * m) := by
        rw [mem_board_iff]; omega
      have hij' : (2 * i - 1, 2 * j - 1) ∈ pPositions (2 * m) (2 * m) :=
        (mem_pPositions_sq_iff_squareValue_eq_zero hB').mpr (hdoub.2.2.2.trans hsq)
      refine mem_pattern_iff.mpr ⟨2 * i - 1, 2 * j - 1, hij', 2 * x - 1, 2 * y - 1,
        by linarith, by linarith, by linarith, by linarith, ?_⟩
      rw [vec2_eq_iff]
      push_cast
      constructor <;> ring

/-- For every natural number `m`, `pattern m m` and `pattern (2 * m) (2 * m)` are geometrically
similar figures in `EuclideanSpace ℝ (Fin 2)`. -/
theorem pattern_areSimilar_two_mul (m : ℕ) :
    Set.AreSimilar (pattern m m) (pattern (2 * m) (2 * m)) := by
  rw [pattern_two_mul m, scaleSet_def]
  exact Set.AreSimilar.of_smul (pattern m m) (by norm_num)

end Doubling

end Papers.arxiv_2602_20182
