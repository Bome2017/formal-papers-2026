module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Karthik, Peter J. Cameron, Krishnan
   Paramasivam, "On modular balanced partition designs", arXiv:2607.18087,
   https://arxiv.org/abs/2607.18087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18087.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Subgroup Magic Rectangles of Order Divisible by 4

This module formalizes the three-step construction of `n × n` subgroup magic rectangles over
`ZMod (n * n)` whenever `4 ∣ n` and `0 < n`, together with the `8 × 8` worked illustration over
`ZMod 64`, following Section 4 (Theorem 4.3 and Example 4.4) of S. Karthik, P. J. Cameron, and
K. Paramasivam, *On modular balanced partition designs* (`arXiv:2607.18087`).

## Main declarations

- `Papers.arxiv_2607_18087.karthikStep1Nat`, `Papers.arxiv_2607_18087.karthikStep1Grid`:
  Step 1 boustrophedon (serpentine column) array `𝕄` over `ZMod (n * n)`.
- `Papers.arxiv_2607_18087.karthikSwap2`, `Papers.arxiv_2607_18087.karthikStep2Grid`:
  Step 2 row-subgroup involution and intermediate array `𝕄'`.
- `Papers.arxiv_2607_18087.karthikSwap3`, `Papers.arxiv_2607_18087.karthikFourGrid`:
  Step 3 column-subgroup involution and final `n × n` subgroup magic rectangle `𝕄''`.
- `Papers.arxiv_2607_18087.bijective_karthikFourGrid`,
  `Papers.arxiv_2607_18087.sum_row_karthikFourGrid`,
  `Papers.arxiv_2607_18087.sum_col_karthikFourGrid`,
  `Papers.arxiv_2607_18087.isSubgroupMagicRectangle_karthikFourGrid`:
  bijectivity, exact row and column sum formulas, and the `IsSubgroupMagicRectangle` theorem for
  all `4 ∣ n` with `0 < n`.
- `Papers.arxiv_2607_18087.example44Step1`, `Papers.arxiv_2607_18087.example44Step2`,
  `Papers.arxiv_2607_18087.example44Step3`, `Papers.arxiv_2607_18087.example44_isSMR`:
  the explicit `8 × 8` arrays over `ZMod 64` from Example 4.4 and their verification.

## Source correspondence

- `main.tex` (`arXiv:2607.18087`), Section 4:
  - Theorem 4.3 (`\label{thmkar}`, lines 606–825): `karthikStep1Grid`, `karthikStep2Grid`,
    `karthikFourGrid`, `isSubgroupMagicRectangle_karthikFourGrid`.
  - Example 4.4 (`\label{ex}`, lines 826–986): `example44Step1`, `example44Step2`,
    `example44Step3`, `example44Step1_eq`, `example44Step2_eq`, `example44Step3_eq`,
    `example44_isSMR`.

## Formalization Notes

None in the theorem statement or constructed arrays; in the proof of Theorem 4.3 (`main.tex`
lines 629–631, 733–746, 780–794), the piecewise index ranges and outer column-quarter expansions
transpose two `+n` / `+2n` parity constants. In Example 4.4 (`main.tex` lines 880–883, 938),
prose prints Step 2 swaps `(1,1) ↔ (3,1)`, `(2,2) ↔ (4,8)`, `(5,1) ↔ (7,7)`, `(6,2) ↔ (8,8)` and
Step 3 swap `(3,1) ↔ (3,7)`, whereas the displayed `8 × 8` matrices (`main.tex` lines 895–908,
951–976) execute Step 2 `(1,1) ↔ (4,8)`, `(2,2) ↔ (3,7)`, `(5,1) ↔ (8,8)`, `(6,2) ↔ (7,7)` and
Step 3 `(3,3) ↔ (3,7)`, matching `karthikFourGrid 8`.
-/

public section

namespace Papers.arxiv_2607_18087

open Finset

/-! ### Step 1: Boustrophedon (Serpentine Column) Array `𝕄` -/

/-- Natural-number offset in `[0, n^2)` for the Step 1 serpentine column array: column `j` runs
downward from `n * j` to `n * j + (n - 1)` when `j` is even, and upward when `j` is odd. -/
def karthikStep1Nat (n : ℕ) (i j : Fin n) : ℕ :=
  if j.1 % 2 = 0 then n * j.1 + i.1 else n * j.1 + (n - 1 - i.1)

/-- Definitional unfolding of `karthikStep1Nat`. -/
lemma karthikStep1Nat_def (n : ℕ) (i j : Fin n) :
    karthikStep1Nat n i j =
      if j.1 % 2 = 0 then n * j.1 + i.1 else n * j.1 + (n - 1 - i.1) := by rfl

/-- Step 1 array `𝕄 = (ζ_{i,j})` over `ZMod (n * n)` from Theorem 4.3 (`main.tex` lines
612–616): `((n * j + i + 1) mod n^2)` for even `0`-based column `j` and
`((n * (j + 1) - i) mod n^2)` for odd `0`-based column `j`. -/
def karthikStep1Grid (n : ℕ) (i j : Fin n) : ZMod (n * n) :=
  ((karthikStep1Nat n i j + 1 : ℕ) : ZMod (n * n))

/-- Definitional unfolding of `karthikStep1Grid`. -/
lemma karthikStep1Grid_def (n : ℕ) (i j : Fin n) :
    karthikStep1Grid n i j = ((karthikStep1Nat n i j + 1 : ℕ) : ZMod (n * n)) := by rfl

@[simp]
lemma karthikStep1Grid_of_even_col {n : ℕ} (i j : Fin n) (hj : j.1 % 2 = 0) :
    karthikStep1Grid n i j = ((n * j.1 + i.1 + 1 : ℕ) : ZMod (n * n)) := by
  simp [karthikStep1Grid_def, karthikStep1Nat_def, hj]

@[simp]
lemma karthikStep1Grid_of_odd_col {n : ℕ} (i j : Fin n) (hj : j.1 % 2 ≠ 0) :
    karthikStep1Grid n i j = ((n * (j.1 + 1) - i.1 : ℕ) : ZMod (n * n)) := by
  have hnat : karthikStep1Nat n i j + 1 = n * (j.1 + 1) - i.1 := by
    simp only [karthikStep1Nat_def, hj, ↓reduceIte]
    have hi : i.1 < n := i.isLt
    have hmul : n * (j.1 + 1) = n * j.1 + n := Nat.mul_succ n j.1
    omega
  simp [karthikStep1Grid_def, hnat]

private lemma karthikStep1Nat_lt {n : ℕ} (i j : Fin n) : karthikStep1Nat n i j < n * n := by
  have hi : i.1 < n := i.isLt
  have hj : j.1 < n := j.isLt
  have hmul : n * j.1 + n ≤ n * n := by
    calc n * j.1 + n = n * (j.1 + 1) := (Nat.mul_succ n j.1).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hj
  simp only [karthikStep1Nat_def]
  split_ifs <;> omega

private lemma karthikStep1Nat_div_eq {n : ℕ} (i j : Fin n) : karthikStep1Nat n i j / n = j.1 := by
  have hn : 0 < n := i.pos
  have hi : i.1 < n := i.isLt
  simp only [karthikStep1Nat_def]
  split_ifs
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero]
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega : n - 1 - i.1 < n), add_zero]

private lemma karthikStep1Nat_injective (n : ℕ) :
    Function.Injective (Function.uncurry (karthikStep1Nat n)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  change karthikStep1Nat n i₁ j₁ = karthikStep1Nat n i₂ j₂ at h
  have hj_val : j₁.1 = j₂.1 := by
    rw [← karthikStep1Nat_div_eq i₁ j₁, ← karthikStep1Nat_div_eq i₂ j₂, h]
  have hj : j₁ = j₂ := Fin.ext hj_val
  subst hj
  have hi₁ : i₁.1 < n := i₁.isLt
  have hi₂ : i₂.1 < n := i₂.isLt
  simp only [karthikStep1Nat_def] at h
  have hi : i₁ = i₂ := by
    split_ifs at h <;> (ext; omega)
  exact Prod.ext hi rfl

/-- Step 1 array `karthikStep1Grid n` is a bijection `Fin n × Fin n → ZMod (n * n)` for all
`0 < n`. -/
theorem bijective_karthikStep1Grid {n : ℕ} (hn : 0 < n) :
    Function.Bijective (Function.uncurry (karthikStep1Grid n)) := by
  have : NeZero (n * n) := ⟨(Nat.mul_pos hn hn).ne'⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    change ((karthikStep1Nat n i₁ j₁ + 1 : ℕ) : ZMod (n * n)) =
      ((karthikStep1Nat n i₂ j₂ + 1 : ℕ) : ZMod (n * n)) at h
    push_cast at h
    have hcast : ((karthikStep1Nat n i₁ j₁ : ℕ) : ZMod (n * n)) =
        ((karthikStep1Nat n i₂ j₂ : ℕ) : ZMod (n * n)) := add_right_cancel h
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (karthikStep1Nat_lt i₁ j₁),
      ZMod.val_natCast_of_lt (karthikStep1Nat_lt i₂ j₂)] at hval
    exact karthikStep1Nat_injective n hval
  · rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]

/-! ### Steps 2 & 3: Row-Subgroup and Column-Subgroup Coordinate Involutions -/

/-- Step 2 coordinate involution on `Fin n × Fin n` (`main.tex` line 625): for `j < n / 4`, swaps
`(j, j) ↔ (n / 2 - 1 - j, n - 1 - j)` and `(n / 2 + j, j) ↔ (n - 1 - j, n - 1 - j)`. -/
def karthikSwap2 (n : ℕ) (p : Fin n × Fin n) : Fin n × Fin n :=
  have hp2 : p.2.1 < n := p.2.isLt
  if p.1.1 = p.2.1 ∧ p.2.1 < n / 4 then
    (⟨n / 2 - 1 - p.2.1, by omega⟩, ⟨n - 1 - p.2.1, by omega⟩)
  else if p.1.1 + n / 2 = p.2.1 ∧ n - n / 4 ≤ p.2.1 then
    (⟨n - 1 - p.2.1, by omega⟩, ⟨n - 1 - p.2.1, by omega⟩)
  else if p.1.1 = n / 2 + p.2.1 ∧ p.2.1 < n / 4 then
    (⟨n - 1 - p.2.1, by omega⟩, ⟨n - 1 - p.2.1, by omega⟩)
  else if h4 : p.1.1 = p.2.1 ∧ n - n / 4 ≤ p.2.1 then
    (⟨n + n / 2 - 1 - p.2.1, by omega⟩, ⟨n - 1 - p.2.1, by omega⟩)
  else p

/-- Step 2 intermediate array `𝕄'` over `ZMod (n * n)`. -/
def karthikStep2Grid (n : ℕ) (i j : Fin n) : ZMod (n * n) :=
  karthikStep1Grid n (karthikSwap2 n (i, j)).1 (karthikSwap2 n (i, j)).2

/-- Definitional unfolding of `karthikStep2Grid`. -/
lemma karthikStep2Grid_def (n : ℕ) (i j : Fin n) :
    karthikStep2Grid n i j =
      karthikStep1Grid n (karthikSwap2 n (i, j)).1 (karthikSwap2 n (i, j)).2 := by rfl

/-- Step 3 coordinate involution on `Fin n × Fin n` (`main.tex` line 731): for `i < n / 2`, swaps
`(i, i) ↔ (i, i + n / 2)`. -/
def karthikSwap3 (n : ℕ) (p : Fin n × Fin n) : Fin n × Fin n :=
  have hp1 : p.1.1 < n := p.1.isLt
  if h1 : p.1.1 < n / 2 ∧ p.2.1 = p.1.1 then
    (p.1, ⟨p.1.1 + n / 2, by omega⟩)
  else if p.1.1 < n / 2 ∧ p.2.1 = p.1.1 + n / 2 then
    (p.1, ⟨p.1.1, by omega⟩)
  else p

/-- Final Step 3 `n × n` subgroup magic rectangle `𝕄''` over `ZMod (n * n)`. -/
def karthikFourGrid (n : ℕ) (i j : Fin n) : ZMod (n * n) :=
  karthikStep2Grid n (karthikSwap3 n (i, j)).1 (karthikSwap3 n (i, j)).2

/-- Definitional unfolding of `karthikFourGrid`. -/
lemma karthikFourGrid_def (n : ℕ) (i j : Fin n) :
    karthikFourGrid n i j =
      karthikStep2Grid n (karthikSwap3 n (i, j)).1 (karthikSwap3 n (i, j)).2 := by rfl

private lemma karthikSwap2_case1 {q : ℕ} (i j : Fin (4 * q)) (h1 : i.1 = j.1) (h2 : j.1 < q) :
    karthikSwap2 (4 * q) (i, j) = (⟨2 * q - 1 - j.1, by omega⟩, ⟨4 * q - 1 - j.1, by omega⟩) := by
  have hq4 : 4 * q / 4 = q := by omega
  have hq2 : 4 * q / 2 = 2 * q := by omega
  have hc1 : i.1 = j.1 ∧ j.1 < q := ⟨h1, h2⟩
  simp only [karthikSwap2, hq4, hq2]
  split_ifs
  rfl

private lemma karthikSwap2_case2 {q : ℕ} (i j : Fin (4 * q)) (h1 : i.1 + 2 * q = j.1)
    (h2 : 3 * q ≤ j.1) :
    karthikSwap2 (4 * q) (i, j) = (⟨4 * q - 1 - j.1, by omega⟩, ⟨4 * q - 1 - j.1, by omega⟩) := by
  have hj : j.1 < 4 * q := j.isLt
  have hq4 : 4 * q / 4 = q := by omega
  have hq2 : 4 * q / 2 = 2 * q := by omega
  have hn1 : ¬ (i.1 = j.1 ∧ j.1 < q) := by omega
  have hc2 : i.1 + 2 * q = j.1 ∧ 4 * q - q ≤ j.1 := by omega
  simp only [karthikSwap2, hq4, hq2]
  split_ifs
  rfl

private lemma karthikSwap2_case3 {q : ℕ} (i j : Fin (4 * q)) (h1 : i.1 = 2 * q + j.1)
    (h2 : j.1 < q) :
    karthikSwap2 (4 * q) (i, j) = (⟨4 * q - 1 - j.1, by omega⟩, ⟨4 * q - 1 - j.1, by omega⟩) := by
  have hq4 : 4 * q / 4 = q := by omega
  have hq2 : 4 * q / 2 = 2 * q := by omega
  have hn1 : ¬ (i.1 = j.1 ∧ j.1 < q) := by omega
  have hn2 : ¬ (i.1 + 2 * q = j.1 ∧ 4 * q - q ≤ j.1) := by omega
  have hc3 : i.1 = 2 * q + j.1 ∧ j.1 < q := ⟨h1, h2⟩
  simp only [karthikSwap2, hq4, hq2]
  split_ifs
  rfl

private lemma karthikSwap2_case4 {q : ℕ} (i j : Fin (4 * q)) (h1 : i.1 = j.1)
    (h2 : 3 * q ≤ j.1) :
    karthikSwap2 (4 * q) (i, j) = (⟨6 * q - 1 - j.1, by omega⟩, ⟨4 * q - 1 - j.1, by omega⟩) := by
  have hj : j.1 < 4 * q := j.isLt
  have hq4 : 4 * q / 4 = q := by omega
  have hq2 : 4 * q / 2 = 2 * q := by omega
  have hn1 : ¬ (i.1 = j.1 ∧ j.1 < q) := by omega
  have hn2 : ¬ (i.1 + 2 * q = j.1 ∧ 4 * q - q ≤ j.1) := by omega
  have hn3 : ¬ (i.1 = 2 * q + j.1 ∧ j.1 < q) := by omega
  have hc4 : i.1 = j.1 ∧ 4 * q - q ≤ j.1 := by omega
  simp only [karthikSwap2, hq4, hq2]
  split_ifs
  exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

private lemma karthikSwap2_else {q : ℕ} (i j : Fin (4 * q))
    (h1 : ¬ (i.1 = j.1 ∧ j.1 < q)) (h2 : ¬ (i.1 + 2 * q = j.1 ∧ 3 * q ≤ j.1))
    (h3 : ¬ (i.1 = 2 * q + j.1 ∧ j.1 < q)) (h4 : ¬ (i.1 = j.1 ∧ 3 * q ≤ j.1)) :
    karthikSwap2 (4 * q) (i, j) = (i, j) := by
  have hq4 : 4 * q / 4 = q := by omega
  have hq2 : 4 * q / 2 = 2 * q := by omega
  have h2' : ¬ (i.1 + 2 * q = j.1 ∧ 4 * q - q ≤ j.1) := by omega
  have h4' : ¬ (i.1 = j.1 ∧ 4 * q - q ≤ j.1) := by omega
  simp only [karthikSwap2, hq4, hq2]
  split_ifs
  rfl

private lemma karthikSwap2_involutive {n : ℕ} (h4 : 4 ∣ n) :
    Function.Involutive (karthikSwap2 n) := by
  obtain ⟨q, rfl⟩ := h4
  rintro ⟨i, j⟩
  have hj : j.1 < 4 * q := j.isLt
  by_cases c1 : i.1 = j.1 ∧ j.1 < q
  · rw [karthikSwap2_case1 i j c1.1 c1.2,
      karthikSwap2_case2 _ _ (by dsimp; omega) (by dsimp; omega)]
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · by_cases c2 : i.1 + 2 * q = j.1 ∧ 3 * q ≤ j.1
    · rw [karthikSwap2_case2 i j c2.1 c2.2,
        karthikSwap2_case1 _ _ rfl (by dsimp; omega)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · by_cases c3 : i.1 = 2 * q + j.1 ∧ j.1 < q
      · rw [karthikSwap2_case3 i j c3.1 c3.2,
          karthikSwap2_case4 _ _ rfl (by dsimp; omega)]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · by_cases c4 : i.1 = j.1 ∧ 3 * q ≤ j.1
        · rw [karthikSwap2_case4 i j c4.1 c4.2,
            karthikSwap2_case3 _ _ (by dsimp; omega) (by dsimp; omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        · rw [karthikSwap2_else i j c1 c2 c3 c4, karthikSwap2_else i j c1 c2 c3 c4]

private lemma karthikSwap3_case1_half {h : ℕ} (i j : Fin (2 * h)) (h1 : i.1 < h) (h2 : j.1 = i.1) :
    karthikSwap3 (2 * h) (i, j) = (i, ⟨i.1 + h, by omega⟩) := by
  have hh : 2 * h / 2 = h := by omega
  have hc1 : i.1 < h ∧ j.1 = i.1 := ⟨h1, h2⟩
  simp only [karthikSwap3, hh]
  split_ifs
  rfl

private lemma karthikSwap3_case2_half {h : ℕ} (i j : Fin (2 * h)) (h1 : i.1 < h)
    (h2 : j.1 = i.1 + h) :
    karthikSwap3 (2 * h) (i, j) = (i, ⟨i.1, by omega⟩) := by
  have hh : 2 * h / 2 = h := by omega
  have hn1 : ¬ (i.1 < h ∧ j.1 = i.1) := by omega
  have hc2 : i.1 < h ∧ j.1 = i.1 + h := ⟨h1, h2⟩
  simp only [karthikSwap3, hh]
  split_ifs
  rfl

private lemma karthikSwap3_else_half {h : ℕ} (i j : Fin (2 * h))
    (h1 : ¬ (i.1 < h ∧ j.1 = i.1)) (h2 : ¬ (i.1 < h ∧ j.1 = i.1 + h)) :
    karthikSwap3 (2 * h) (i, j) = (i, j) := by
  have hh : 2 * h / 2 = h := by omega
  simp only [karthikSwap3, hh]
  split_ifs
  rfl

private lemma karthikSwap3_case1 {q : ℕ} (i j : Fin (4 * q)) (h1 : i.1 < 2 * q) (h2 : j.1 = i.1) :
    karthikSwap3 (4 * q) (i, j) = (i, ⟨i.1 + 2 * q, by omega⟩) := by
  have hh : 4 * q / 2 = 2 * q := by omega
  have hc1 : i.1 < 2 * q ∧ j.1 = i.1 := ⟨h1, h2⟩
  simp only [karthikSwap3, hh]
  split_ifs
  rfl

private lemma karthikSwap3_case2 {q : ℕ} (i j : Fin (4 * q)) (h1 : i.1 < 2 * q)
    (h2 : j.1 = i.1 + 2 * q) :
    karthikSwap3 (4 * q) (i, j) = (i, ⟨i.1, by omega⟩) := by
  have hh : 4 * q / 2 = 2 * q := by omega
  have hn1 : ¬ (i.1 < 2 * q ∧ j.1 = i.1) := by omega
  have hc2 : i.1 < 2 * q ∧ j.1 = i.1 + 2 * q := ⟨h1, h2⟩
  simp only [karthikSwap3, hh]
  split_ifs
  rfl

private lemma karthikSwap3_else {q : ℕ} (i j : Fin (4 * q))
    (h1 : ¬ (i.1 < 2 * q ∧ j.1 = i.1)) (h2 : ¬ (i.1 < 2 * q ∧ j.1 = i.1 + 2 * q)) :
    karthikSwap3 (4 * q) (i, j) = (i, j) := by
  have hh : 4 * q / 2 = 2 * q := by omega
  simp only [karthikSwap3, hh]
  split_ifs
  rfl

private lemma karthikSwap3_involutive {n : ℕ} (h2 : 2 ∣ n) :
    Function.Involutive (karthikSwap3 n) := by
  obtain ⟨h, rfl⟩ := h2
  rintro ⟨i, j⟩
  by_cases c1 : i.1 < h ∧ j.1 = i.1
  · rw [karthikSwap3_case1_half i j c1.1 c1.2, karthikSwap3_case2_half _ _ c1.1 rfl]
    exact Prod.ext rfl (Fin.ext c1.2.symm)
  · by_cases c2 : i.1 < h ∧ j.1 = i.1 + h
    · rw [karthikSwap3_case2_half i j c2.1 c2.2, karthikSwap3_case1_half _ _ c2.1 rfl]
      exact Prod.ext rfl (Fin.ext c2.2.symm)
    · rw [karthikSwap3_else_half i j c1 c2, karthikSwap3_else_half i j c1 c2]

/-- For `4 ∣ n` and `0 < n`, `karthikFourGrid n` is a bijection `Fin n × Fin n → ZMod (n * n)`. -/
theorem bijective_karthikFourGrid {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) :
    Function.Bijective (Function.uncurry (karthikFourGrid n)) := by
  have heq : Function.uncurry (karthikFourGrid n) =
      Function.uncurry (karthikStep1Grid n) ∘ karthikSwap2 n ∘ karthikSwap3 n := by
    ext ⟨i, j⟩; rfl
  rw [heq]
  exact (bijective_karthikStep1Grid hn).comp
    ((karthikSwap2_involutive h4).bijective.comp
      (karthikSwap3_involutive (dvd_trans ⟨2, rfl⟩ h4)).bijective)

/-! ### Sum Identities for Steps 1, 2, and 3 -/

private def pairSumEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | Sum.inl k => ⟨2 * k.1, by omega⟩
    | Sum.inr k => ⟨2 * k.1 + 1, by omega⟩
  invFun x :=
    if x.1 % 2 = 0 then Sum.inl ⟨x.1 / 2, by omega⟩ else Sum.inr ⟨x.1 / 2, by omega⟩
  left_inv x := by
    rcases x with k | k
    · simp
    · simp only [Nat.mul_add_mod_self_left, Nat.mod_succ, one_ne_zero, ↓reduceIte, Sum.inr.injEq]
      ext; dsimp; omega
  right_inv x := by
    by_cases hx : x.1 % 2 = 0 <;> simp only [hx, ↓reduceIte] <;> ext <;> dsimp <;> omega

private def mirrorEquiv (q : ℕ) : Fin q ⊕ Fin q ≃ Fin (2 * q) where
  toFun
    | Sum.inl c => ⟨c.1, by omega⟩
    | Sum.inr c => ⟨2 * q - 1 - c.1, by omega⟩
  invFun k :=
    have hk : k.1 < 2 * q := k.isLt
    if hlt : k.1 < q then Sum.inl ⟨k.1, by omega⟩ else Sum.inr ⟨2 * q - 1 - k.1, by omega⟩
  left_inv x := by
    rcases x with c | c
    · simp only [c.isLt, ↓reduceDIte]
    · have hc : c.1 < q := c.isLt
      simp only [show ¬ (2 * q - 1 - c.1 < q) by omega, ↓reduceDIte, Sum.inr.injEq]
      ext; dsimp; omega
  right_inv k := by
    have hk : k.1 < 2 * q := k.isLt
    by_cases hlt : k.1 < q
    · simp only [hlt, ↓reduceDIte]
    · simp only [hlt, ↓reduceDIte]
      ext; dsimp; omega

private lemma sixteen_mul_sq_eq_zero (q : ℕ) :
    (16 : ZMod (4 * q * (4 * q))) * (q : ZMod (4 * q * (4 * q))) *
      (q : ZMod (4 * q * (4 * q))) = 0 := by
  have h : ((4 * q * (4 * q) : ℕ) : ZMod (4 * q * (4 * q))) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

private lemma karthikStep1Grid_even_col {q : ℕ} (r c : Fin (4 * q)) (hc : c.1 % 2 = 0) :
    karthikStep1Grid (4 * q) r c =
      4 * (q : ZMod (4 * q * (4 * q))) * (c.1 : ZMod (4 * q * (4 * q))) +
        (r.1 : ZMod (4 * q * (4 * q))) + 1 := by
  rw [karthikStep1Grid_of_even_col r c hc]
  push_cast
  ring

private lemma karthikStep1Grid_odd_col {q : ℕ} (r c : Fin (4 * q)) (hc : c.1 % 2 ≠ 0) :
    karthikStep1Grid (4 * q) r c =
      4 * (q : ZMod (4 * q * (4 * q))) * ((c.1 : ZMod (4 * q * (4 * q))) + 1) -
        (r.1 : ZMod (4 * q * (4 * q))) := by
  rw [karthikStep1Grid_of_odd_col r c hc]
  have hr : r.1 ≤ 4 * q * (c.1 + 1) := by
    have : r.1 < 4 * q := r.isLt
    have : 4 * q ≤ 4 * q * (c.1 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  rw [Nat.cast_sub hr]
  push_cast
  ring

private lemma cast_sub_one_zmod (q m x : ℕ) (hx : 1 + x ≤ m) :
    ((m - 1 - x : ℕ) : ZMod (4 * q * (4 * q))) =
      (m : ZMod (4 * q * (4 * q))) - 1 - (x : ZMod (4 * q * (4 * q))) := by
  rw [Nat.sub_sub, Nat.cast_sub hx]
  push_cast
  ring

private lemma sum_row_karthikStep1Grid (q : ℕ) (i : Fin (4 * q)) :
    (∑ j : Fin (4 * q), karthikStep1Grid (4 * q) i j) =
      (2 * q : ZMod (4 * q * (4 * q))) := by
  have h4q : 4 * q = 2 * (2 * q) := by omega
  let e1 : Fin (2 * q) ⊕ Fin (2 * q) ≃ Fin (4 * q) :=
    (pairSumEquiv (2 * q)).trans (finCongr h4q.symm)
  rw [← Equiv.sum_comp e1, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hpair : ∀ k : Fin (2 * q),
      karthikStep1Grid (4 * q) i (e1 (Sum.inl k)) +
        karthikStep1Grid (4 * q) i (e1 (Sum.inr k)) =
      4 * (q : ZMod (4 * q * (4 * q))) * (4 * (k.1 : ZMod (4 * q * (4 * q))) + 2) + 1 := by
    intro k
    have hv1 : ((e1 (Sum.inl k)).1 : ℕ) = 2 * k.1 := rfl
    have hv2 : ((e1 (Sum.inr k)).1 : ℕ) = 2 * k.1 + 1 := rfl
    have hev : (e1 (Sum.inl k)).1 % 2 = 0 := by rw [hv1]; omega
    have hod : (e1 (Sum.inr k)).1 % 2 ≠ 0 := by rw [hv2]; omega
    rw [karthikStep1Grid_even_col i _ hev, karthikStep1Grid_odd_col i _ hod, hv1, hv2]
    push_cast
    ring
  simp_rw [hpair]
  rw [← Equiv.sum_comp (mirrorEquiv q), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hmir : ∀ c : Fin q,
      (4 * (q : ZMod (4 * q * (4 * q))) *
          (4 * ((mirrorEquiv q (Sum.inl c)).1 : ZMod (4 * q * (4 * q))) + 2) + 1) +
        (4 * (q : ZMod (4 * q * (4 * q))) *
          (4 * ((mirrorEquiv q (Sum.inr c)).1 : ZMod (4 * q * (4 * q))) + 2) + 1) = 2 := by
    intro c
    have hc1 : ((mirrorEquiv q (Sum.inl c)).1 : ZMod (4 * q * (4 * q))) = (c.1 : ZMod _) := rfl
    have hc2 : ((mirrorEquiv q (Sum.inr c)).1 : ZMod (4 * q * (4 * q))) =
        2 * (q : ZMod _) - 1 - (c.1 : ZMod _) := by
      change ((2 * q - 1 - c.1 : ℕ) : ZMod (4 * q * (4 * q))) = _
      rw [cast_sub_one_zmod q (2 * q) c.1 (by have := c.isLt; omega)]
      push_cast
      ring
    rw [hc1, hc2]
    have h0 := sixteen_mul_sq_eq_zero q
    linear_combination 2 * h0
  simp_rw [hmir, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_col_karthikStep1Grid (q : ℕ) (j : Fin (4 * q)) :
    (∑ i : Fin (4 * q), karthikStep1Grid (4 * q) i j) =
      8 * (q : ZMod (4 * q * (4 * q))) * (q : ZMod (4 * q * (4 * q))) +
        2 * (q : ZMod (4 * q * (4 * q))) := by
  let f : Fin (2 * (2 * q)) → ZMod (4 * q * (4 * q)) := fun i ↦
    4 * (q : ZMod (4 * q * (4 * q))) * (j.1 : ZMod (4 * q * (4 * q))) +
      (i.1 : ZMod (4 * q * (4 * q))) + 1
  have heven_sum : (∑ i : Fin (2 * (2 * q)), f i) =
      8 * (q : ZMod (4 * q * (4 * q))) * (q : ZMod (4 * q * (4 * q))) +
        2 * (q : ZMod (4 * q * (4 * q))) := by
    rw [← Equiv.sum_comp (mirrorEquiv (2 * q)) f, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hmir : ∀ k : Fin (2 * q),
        f (mirrorEquiv (2 * q) (Sum.inl k)) + f (mirrorEquiv (2 * q) (Sum.inr k)) =
          8 * (q : ZMod _) * (j.1 : ZMod _) + 4 * (q : ZMod _) + 1 := by
      intro k
      dsimp only [f]
      have hk1 : ((mirrorEquiv (2 * q) (Sum.inl k)).1 : ZMod (4 * q * (4 * q))) =
          (k.1 : ZMod _) := rfl
      have hk2 : ((mirrorEquiv (2 * q) (Sum.inr k)).1 : ZMod (4 * q * (4 * q))) =
          4 * (q : ZMod _) - 1 - (k.1 : ZMod _) := by
        change ((2 * (2 * q) - 1 - k.1 : ℕ) : ZMod (4 * q * (4 * q))) = _
        rw [cast_sub_one_zmod q (2 * (2 * q)) k.1 (by have := k.isLt; omega)]
        push_cast
        ring
      rw [hk1, hk2]
      ring
    simp_rw [hmir, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h0 := sixteen_mul_sq_eq_zero q
    linear_combination (j.1 : ZMod (4 * q * (4 * q))) * h0
  let e4 : Fin (4 * q) ≃ Fin (2 * (2 * q)) := finCongr (by omega)
  by_cases hj : j.1 % 2 = 0
  · simp_rw [karthikStep1Grid_even_col _ j hj]
    rw [← heven_sum, ← Equiv.sum_comp e4 f]
    rfl
  · simp_rw [karthikStep1Grid_odd_col _ j hj]
    rw [← Equiv.sum_comp Fin.revPerm, ← heven_sum, ← Equiv.sum_comp e4 f]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev, f, e4, finCongr_apply, Fin.val_cast]
    have hrev : 4 * q - (i.1 + 1) = 4 * q - 1 - i.1 := by omega
    rw [hrev, cast_sub_one_zmod q (4 * q) i.1 (by have := i.isLt; omega)]
    push_cast
    ring

private lemma sum_fin_update_one {n : ℕ} {M : Type*} [AddCommGroup M] (f g : Fin n → M)
    (j₀ : Fin n) (hagree : ∀ j : Fin n, j ≠ j₀ → g j = f j) :
    (∑ j : Fin n, g j) = (∑ j : Fin n, f j) - f j₀ + g j₀ := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)]
  have herase : ∑ j ∈ Finset.univ.erase j₀, g j = ∑ j ∈ Finset.univ.erase j₀, f j :=
    Finset.sum_congr rfl fun j hj ↦ hagree j (Finset.mem_erase.mp hj).1
  rw [herase]
  abel

private lemma sum_fin_update_two {n : ℕ} {M : Type*} [AddCommGroup M] (f g : Fin n → M)
    (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂)
    (hagree : ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → g j = f j) :
    (∑ j : Fin n, g j) = (∑ j : Fin n, f j) - f j₁ - f j₂ + g j₁ + g j₂ := by
  have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j₁),
    ← Finset.add_sum_erase (Finset.univ.erase j₁) g hj₂_mem,
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₁),
    ← Finset.add_sum_erase (Finset.univ.erase j₁) f hj₂_mem]
  have herase : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, g j =
      ∑ j ∈ (Finset.univ.erase j₁).erase j₂, f j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_erase.mp hj
    exact hagree j (Finset.mem_erase.mp hj'.2).1 hj'.1
  rw [herase]
  abel

private lemma karthikStep1Grid_diff_even (q : ℕ) (r₁ c₁ r₂ c₂ : Fin (4 * q))
    (hc1 : c₁.1 % 2 = 0) (hc2 : c₂.1 % 2 = 0) :
    karthikStep1Grid (4 * q) r₁ c₁ - karthikStep1Grid (4 * q) r₂ c₂ =
      4 * (q : ZMod (4 * q * (4 * q))) * ((c₁.1 : ZMod _) - (c₂.1 : ZMod _)) +
        ((r₁.1 : ZMod _) - (r₂.1 : ZMod _)) := by
  rw [karthikStep1Grid_even_col r₁ c₁ hc1, karthikStep1Grid_even_col r₂ c₂ hc2]
  ring

private lemma karthikStep1Grid_diff_odd (q : ℕ) (r₁ c₁ r₂ c₂ : Fin (4 * q))
    (hc1 : c₁.1 % 2 ≠ 0) (hc2 : c₂.1 % 2 ≠ 0) :
    karthikStep1Grid (4 * q) r₁ c₁ - karthikStep1Grid (4 * q) r₂ c₂ =
      4 * (q : ZMod (4 * q * (4 * q))) * ((c₁.1 : ZMod _) - (c₂.1 : ZMod _)) +
        ((r₂.1 : ZMod _) - (r₁.1 : ZMod _)) := by
  rw [karthikStep1Grid_odd_col r₁ c₁ hc1, karthikStep1Grid_odd_col r₂ c₂ hc2]
  ring

private lemma karthikStep1Grid_diff_opp (q : ℕ) (r₁ c₁ r₂ c₂ : Fin (4 * q))
    (hc1 : c₁.1 % 2 ≠ 0) (hc2 : c₂.1 % 2 = 0) :
    karthikStep1Grid (4 * q) r₁ c₁ - karthikStep1Grid (4 * q) r₂ c₂ =
      4 * (q : ZMod (4 * q * (4 * q))) * ((c₁.1 : ZMod _) - (c₂.1 : ZMod _) + 1) -
        ((r₁.1 : ZMod _) + (r₂.1 : ZMod _) + 1) := by
  rw [karthikStep1Grid_odd_col r₁ c₁ hc1, karthikStep1Grid_even_col r₂ c₂ hc2]
  ring

private lemma karthikStep1Grid_diff_opp_symm (q : ℕ) (r₁ c₁ r₂ c₂ : Fin (4 * q))
    (hc1 : c₁.1 % 2 ≠ 0) (hc2 : c₂.1 % 2 = 0) :
    karthikStep1Grid (4 * q) r₂ c₂ - karthikStep1Grid (4 * q) r₁ c₁ =
      -(4 * (q : ZMod (4 * q * (4 * q))) * ((c₁.1 : ZMod _) - (c₂.1 : ZMod _) + 1) -
        ((r₁.1 : ZMod _) + (r₂.1 : ZMod _) + 1)) := by
  rw [← neg_sub, karthikStep1Grid_diff_opp q r₁ c₁ r₂ c₂ hc1 hc2]

private lemma karthik_target_eq_even (q x : ℕ) (P : Prop) [Decidable P] (hP : P ↔ x % 2 = 0) :
    (if P then (-2 * (x : ℤ)) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))
      else (-2 * (x : ℤ) - 1) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))) =
      if x % 2 = 0 then -8 * (q : ZMod _) * (x : ZMod _)
      else -8 * (q : ZMod _) * (x : ZMod _) - 4 * (q : ZMod _) := by
  by_cases hx : x % 2 = 0
  · have hp : P := hP.mpr hx
    simp only [hp, hx, ↓reduceIte, zsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · have hp : ¬ P := fun h ↦ hx (hP.mp h)
    simp only [hp, hx, ↓reduceIte, zsmul_eq_mul, Int.cast_neg, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_one, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    ring

private lemma karthik_target_eq_odd (q x : ℕ) (P : Prop) [Decidable P] (hP : P ↔ x % 2 ≠ 0) :
    (if P then (-2 * (x : ℤ)) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))
      else (-2 * (x : ℤ) - 1) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))) =
      if x % 2 = 0 then -8 * (q : ZMod _) * (x : ZMod _) - 4 * (q : ZMod _)
      else -8 * (q : ZMod _) * (x : ZMod _) := by
  by_cases hx : x % 2 = 0
  · have hp : ¬ P := fun h ↦ hP.mp h hx
    simp only [hp, hx, ↓reduceIte, zsmul_eq_mul, Int.cast_neg, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_one, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · have hp : P := hP.mpr hx
    simp only [hp, hx, ↓reduceIte, zsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    ring

private lemma sum_step2_row_update {q : ℕ} (i j₀ : Fin (4 * q))
    (hagree : ∀ j : Fin (4 * q), j ≠ j₀ →
      karthikStep2Grid (4 * q) i j = karthikStep1Grid (4 * q) i j) :
    (∑ j : Fin (4 * q), karthikStep2Grid (4 * q) i j) =
      2 * (q : ZMod (4 * q * (4 * q))) +
        (karthikStep2Grid (4 * q) i j₀ - karthikStep1Grid (4 * q) i j₀) := by
  rw [sum_fin_update_one (karthikStep1Grid (4 * q) i) (karthikStep2Grid (4 * q) i) j₀ hagree,
    sum_row_karthikStep1Grid q i]
  ring

private lemma sum_row_karthikStep2Grid (q : ℕ) (i : Fin (4 * q)) :
    (∑ j : Fin (4 * q), karthikStep2Grid (4 * q) i j) =
      if (i.1 < 2 * q ↔ i.1 % 2 = 0) then
        (-2 * (i.1 : ℤ)) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))
      else
        (-2 * (i.1 : ℤ) - 1) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q))) := by
  have hi : i.1 < 4 * q := i.isLt
  have h0 := sixteen_mul_sq_eq_zero q
  by_cases hq1 : i.1 < q
  · rw [karthik_target_eq_even q i.1 _ (by omega)]
    let j₀ : Fin (4 * q) := ⟨i.1, hi⟩
    have hg0 : karthikStep2Grid (4 * q) i j₀ =
        karthikStep1Grid (4 * q) ⟨2 * q - 1 - i.1, by omega⟩ ⟨4 * q - 1 - i.1, by omega⟩ := by
      rw [karthikStep2Grid_def, karthikSwap2_case1 i j₀ rfl hq1]
    rw [sum_step2_row_update i j₀ (fun j hj ↦ by
      have : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
      rw [karthikStep2Grid_def,
        karthikSwap2_else i j (by omega) (by omega) (by omega) (by omega)]),
      hg0]
    by_cases hip : i.1 % 2 = 0
    · rw [karthikStep1Grid_diff_opp q ⟨2 * q - 1 - i.1, by omega⟩ ⟨4 * q - 1 - i.1, by omega⟩
          i j₀ (by dsimp; omega) hip,
        cast_sub_one_zmod q (2 * q) i.1 (by omega), cast_sub_one_zmod q (4 * q) i.1 (by omega)]
      simp only [hip, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination h0
    · rw [karthikStep1Grid_diff_opp_symm q i j₀
          ⟨2 * q - 1 - i.1, by omega⟩ ⟨4 * q - 1 - i.1, by omega⟩ hip (by dsimp; omega),
        cast_sub_one_zmod q (2 * q) i.1 (by omega), cast_sub_one_zmod q (4 * q) i.1 (by omega)]
      simp only [hip, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination h0
  · by_cases hq2 : i.1 < 2 * q
    · rw [karthik_target_eq_even q i.1 _ (by omega)]
      let j₀ : Fin (4 * q) := ⟨2 * q + i.1, by omega⟩
      have hg0 : karthikStep2Grid (4 * q) i j₀ =
          karthikStep1Grid (4 * q) ⟨2 * q - 1 - i.1, by omega⟩ ⟨2 * q - 1 - i.1, by omega⟩ := by
        rw [karthikStep2Grid_def,
          karthikSwap2_case2 i j₀ (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)]
        congr 1 <;> (ext; dsimp [j₀]; omega)
      rw [sum_step2_row_update i j₀ (fun j hj ↦ by
        have : j.1 ≠ 2 * q + i.1 := fun h ↦ hj (Fin.ext h)
        rw [karthikStep2Grid_def,
          karthikSwap2_else i j (by omega) (by omega) (by omega) (by omega)]),
        hg0]
      have hj₀ : (j₀.1 : ZMod (4 * q * (4 * q))) = 2 * (q : ZMod _) + (i.1 : ZMod _) := by
        simp only [j₀]; push_cast; rfl
      by_cases hip : i.1 % 2 = 0
      · rw [karthikStep1Grid_diff_opp q ⟨2 * q - 1 - i.1, by omega⟩ ⟨2 * q - 1 - i.1, by omega⟩
            i j₀ (by dsimp; omega) (by dsimp [j₀]; omega),
          cast_sub_one_zmod q (2 * q) i.1 (by omega), hj₀]
        simp only [hip, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
        ring
      · rw [karthikStep1Grid_diff_opp_symm q i j₀
            ⟨2 * q - 1 - i.1, by omega⟩ ⟨2 * q - 1 - i.1, by omega⟩
            (by dsimp [j₀]; omega) (by dsimp; omega),
          cast_sub_one_zmod q (2 * q) i.1 (by omega), hj₀]
        simp only [hip, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
        ring
    · by_cases hq3 : i.1 < 3 * q
      · rw [karthik_target_eq_odd q i.1 _ (by omega)]
        let j₀ : Fin (4 * q) := ⟨i.1 - 2 * q, by omega⟩
        have hg0 : karthikStep2Grid (4 * q) i j₀ =
            karthikStep1Grid (4 * q) ⟨6 * q - 1 - i.1, by omega⟩ ⟨6 * q - 1 - i.1, by omega⟩ := by
          rw [karthikStep2Grid_def,
            karthikSwap2_case3 i j₀ (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)]
          congr 1 <;> (ext; dsimp [j₀]; omega)
        rw [sum_step2_row_update i j₀ (fun j hj ↦ by
          have : j.1 ≠ i.1 - 2 * q := fun h ↦ hj (Fin.ext h)
          rw [karthikStep2Grid_def,
            karthikSwap2_else i j (by omega) (by omega) (by omega) (by omega)]),
          hg0]
        have hj₀ : (j₀.1 : ZMod (4 * q * (4 * q))) = (i.1 : ZMod _) - 2 * (q : ZMod _) := by
          simp only [j₀]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        by_cases hip : i.1 % 2 = 0
        · rw [karthikStep1Grid_diff_opp q ⟨6 * q - 1 - i.1, by omega⟩ ⟨6 * q - 1 - i.1, by omega⟩
              i j₀ (by dsimp; omega) (by dsimp [j₀]; omega),
            cast_sub_one_zmod q (6 * q) i.1 (by omega), hj₀]
          simp only [hip, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          linear_combination 2 * h0
        · rw [karthikStep1Grid_diff_opp_symm q i j₀
              ⟨6 * q - 1 - i.1, by omega⟩ ⟨6 * q - 1 - i.1, by omega⟩
              (by dsimp [j₀]; omega) (by dsimp; omega),
            cast_sub_one_zmod q (6 * q) i.1 (by omega), hj₀]
          simp only [hip, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          linear_combination 2 * h0
      · rw [karthik_target_eq_odd q i.1 _ (by omega)]
        let j₀ : Fin (4 * q) := ⟨i.1, hi⟩
        have hg0 : karthikStep2Grid (4 * q) i j₀ =
            karthikStep1Grid (4 * q) ⟨6 * q - 1 - i.1, by omega⟩ ⟨4 * q - 1 - i.1, by omega⟩ := by
          rw [karthikStep2Grid_def, karthikSwap2_case4 i j₀ rfl (by dsimp [j₀]; omega)]
        rw [sum_step2_row_update i j₀ (fun j hj ↦ by
          have : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
          rw [karthikStep2Grid_def,
            karthikSwap2_else i j (by omega) (by omega) (by omega) (by omega)]),
          hg0]
        by_cases hip : i.1 % 2 = 0
        · rw [karthikStep1Grid_diff_opp q ⟨6 * q - 1 - i.1, by omega⟩ ⟨4 * q - 1 - i.1, by omega⟩
              i j₀ (by dsimp; omega) hip,
            cast_sub_one_zmod q (6 * q) i.1 (by omega), cast_sub_one_zmod q (4 * q) i.1 (by omega)]
          simp only [hip, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          linear_combination h0
        · rw [karthikStep1Grid_diff_opp_symm q i j₀
              ⟨6 * q - 1 - i.1, by omega⟩ ⟨4 * q - 1 - i.1, by omega⟩ hip (by dsimp; omega),
            cast_sub_one_zmod q (6 * q) i.1 (by omega), cast_sub_one_zmod q (4 * q) i.1 (by omega)]
          simp only [hip, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          linear_combination h0

/-- Exact row-sum formula for `karthikFourGrid (4 * q)` in `ZMod (4 * q * (4 * q))`. -/
theorem sum_row_karthikFourGrid (q : ℕ) (i : Fin (4 * q)) :
    (∑ j : Fin (4 * q), karthikFourGrid (4 * q) i j) =
      if (i.1 < 2 * q ↔ i.1 % 2 = 0) then
        (-2 * (i.1 : ℤ)) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))
      else
        (-2 * (i.1 : ℤ) - 1) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q))) := by
  rw [← sum_row_karthikStep2Grid q i]
  by_cases hi : i.1 < 2 * q
  · let j₁ : Fin (4 * q) := ⟨i.1, i.isLt⟩
    let j₂ : Fin (4 * q) := ⟨i.1 + 2 * q, by omega⟩
    have hsw : ∀ j : Fin (4 * q), karthikFourGrid (4 * q) i j =
        karthikStep2Grid (4 * q) i (Equiv.swap j₁ j₂ j) := by
      intro j
      by_cases hj1 : j = j₁
      · subst hj1
        rw [Equiv.swap_apply_left, karthikFourGrid_def, karthikSwap3_case1 i j₁ hi rfl]
      · by_cases hj2 : j = j₂
        · subst hj2
          rw [Equiv.swap_apply_right, karthikFourGrid_def, karthikSwap3_case2 i j₂ hi rfl]
        · have hne1 : j.1 ≠ i.1 := fun h ↦ hj1 (Fin.ext h)
          have hne2 : j.1 ≠ i.1 + 2 * q := fun h ↦ hj2 (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, karthikFourGrid_def,
            karthikSwap3_else i j (by omega) (by omega)]
    simp_rw [hsw]
    exact Equiv.sum_comp (Equiv.swap j₁ j₂) (karthikStep2Grid (4 * q) i)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [karthikFourGrid_def, karthikSwap3_else i j (by omega) (by omega)]

private lemma karthikFourGrid_eq_step1_of_not_mem {q : ℕ} (i j : Fin (4 * q))
    (h3 : ¬ (i.1 < 2 * q ∧ (j.1 = i.1 ∨ j.1 = i.1 + 2 * q)))
    (h2a : ¬ (i.1 = j.1 ∧ (j.1 < q ∨ 3 * q ≤ j.1)))
    (h2b : ¬ (i.1 + 2 * q = j.1 ∧ 3 * q ≤ j.1))
    (h2c : ¬ (i.1 = 2 * q + j.1 ∧ j.1 < q)) :
    karthikFourGrid (4 * q) i j = karthikStep1Grid (4 * q) i j := by
  rw [karthikFourGrid_def, karthikSwap3_else i j (by omega) (by omega),
    karthikStep2Grid_def, karthikSwap2_else i j (by omega) h2b h2c (by omega)]

private lemma sum_four_col_update1 {q : ℕ} (j i₁ : Fin (4 * q))
    (hagree : ∀ i : Fin (4 * q), i ≠ i₁ →
      karthikFourGrid (4 * q) i j = karthikStep1Grid (4 * q) i j) :
    (∑ i : Fin (4 * q), karthikFourGrid (4 * q) i j) =
      8 * (q : ZMod (4 * q * (4 * q))) * (q : ZMod (4 * q * (4 * q))) +
        2 * (q : ZMod (4 * q * (4 * q))) +
        (karthikFourGrid (4 * q) i₁ j - karthikStep1Grid (4 * q) i₁ j) := by
  rw [sum_fin_update_one (fun i ↦ karthikStep1Grid (4 * q) i j)
      (fun i ↦ karthikFourGrid (4 * q) i j) i₁ hagree,
    sum_col_karthikStep1Grid q j]
  ring

private lemma sum_four_col_update2 {q : ℕ} (j i₁ i₂ : Fin (4 * q)) (hne : i₁ ≠ i₂)
    (hagree : ∀ i : Fin (4 * q), i ≠ i₁ → i ≠ i₂ →
      karthikFourGrid (4 * q) i j = karthikStep1Grid (4 * q) i j) :
    (∑ i : Fin (4 * q), karthikFourGrid (4 * q) i j) =
      8 * (q : ZMod (4 * q * (4 * q))) * (q : ZMod (4 * q * (4 * q))) +
        2 * (q : ZMod (4 * q * (4 * q))) +
        (karthikFourGrid (4 * q) i₁ j - karthikStep1Grid (4 * q) i₁ j) +
        (karthikFourGrid (4 * q) i₂ j - karthikStep1Grid (4 * q) i₂ j) := by
  rw [sum_fin_update_two (fun i ↦ karthikStep1Grid (4 * q) i j)
      (fun i ↦ karthikFourGrid (4 * q) i j) i₁ i₂ hne hagree,
    sum_col_karthikStep1Grid q j]
  ring

/-- Exact column-sum formula for `karthikFourGrid (4 * q)` in `ZMod (4 * q * (4 * q))`. -/
theorem sum_col_karthikFourGrid (q : ℕ) (j : Fin (4 * q)) :
    (∑ i : Fin (4 * q), karthikFourGrid (4 * q) i j) =
      if ((q ≤ j.1 ∧ j.1 < 3 * q) ↔ j.1 % 2 = 0) then
        (-2 * (j.1 : ℤ)) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))
      else
        (-2 * (j.1 : ℤ) - 1) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q))) := by
  have hj : j.1 < 4 * q := j.isLt
  have h0 := sixteen_mul_sq_eq_zero q
  by_cases hq1 : j.1 < q
  · rw [karthik_target_eq_odd q j.1 _ (by omega)]
    let i₁ : Fin (4 * q) := ⟨j.1, hj⟩
    let i₂ : Fin (4 * q) := ⟨2 * q + j.1, by omega⟩
    have hne : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
    have hg1 : karthikFourGrid (4 * q) i₁ j =
        karthikStep1Grid (4 * q) i₁ ⟨j.1 + 2 * q, by omega⟩ := by
      rw [karthikFourGrid_def, karthikSwap3_case1 i₁ j (by dsimp [i₁]; omega) rfl,
        karthikStep2Grid_def,
        karthikSwap2_else i₁ _ (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)
          (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)]
    have hg2 : karthikFourGrid (4 * q) i₂ j =
        karthikStep1Grid (4 * q) ⟨4 * q - 1 - j.1, by omega⟩ ⟨4 * q - 1 - j.1, by omega⟩ := by
      rw [karthikFourGrid_def, karthikSwap3_else i₂ j (by simp [i₂]) (by simp [i₂]),
        karthikStep2Grid_def, karthikSwap2_case3 i₂ j rfl hq1]
    rw [sum_four_col_update2 j i₁ i₂ hne (fun i hi1 hi2 ↦ by
      have : i.1 ≠ j.1 := fun h ↦ hi1 (Fin.ext h)
      have : i.1 ≠ 2 * q + j.1 := fun h ↦ hi2 (Fin.ext h)
      exact karthikFourGrid_eq_step1_of_not_mem i j (by omega) (by omega) (by omega) (by omega)),
      hg1, hg2]
    have hjc1 : ((j.1 + 2 * q : ℕ) : ZMod (4 * q * (4 * q))) =
        (j.1 : ZMod _) + 2 * (q : ZMod _) := by push_cast; rfl
    have hi2_cast : ((i₂.1 : ℕ) : ZMod (4 * q * (4 * q))) = 2 * (q : ZMod _) + (j.1 : ZMod _) := by
      simp only [i₂]; push_cast; rfl
    by_cases hjp : j.1 % 2 = 0
    · rw [karthikStep1Grid_diff_even q i₁ ⟨j.1 + 2 * q, by omega⟩ i₁ j (by dsimp; omega) hjp,
        karthikStep1Grid_diff_opp q ⟨4 * q - 1 - j.1, by omega⟩ ⟨4 * q - 1 - j.1, by omega⟩
          i₂ j (by dsimp; omega) hjp,
        hjc1, cast_sub_one_zmod q (4 * q) j.1 (by omega), hi2_cast]
      simp only [hjp, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination 2 * h0
    · rw [karthikStep1Grid_diff_odd q i₁ ⟨j.1 + 2 * q, by omega⟩ i₁ j (by dsimp; omega) hjp,
        karthikStep1Grid_diff_opp_symm q i₂ j
          ⟨4 * q - 1 - j.1, by omega⟩ ⟨4 * q - 1 - j.1, by omega⟩ hjp (by dsimp; omega),
        hjc1, cast_sub_one_zmod q (4 * q) j.1 (by omega), hi2_cast]
      simp only [hjp, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination 2 * h0
  · by_cases hq2 : j.1 < 2 * q
    · rw [karthik_target_eq_even q j.1 _ (by omega)]
      let i₁ : Fin (4 * q) := ⟨j.1, hj⟩
      have hg1 : karthikFourGrid (4 * q) i₁ j =
          karthikStep1Grid (4 * q) ⟨2 * q - 1 - j.1, by omega⟩ ⟨2 * q - 1 - j.1, by omega⟩ := by
        rw [karthikFourGrid_def, karthikSwap3_case1 i₁ j (by dsimp [i₁]; omega) rfl,
          karthikStep2Grid_def,
          karthikSwap2_case2 i₁ ⟨j.1 + 2 * q, by omega⟩ rfl (by dsimp; omega)]
        congr 1 <;> (ext; dsimp; omega)
      rw [sum_four_col_update1 j i₁ (fun i hi1 ↦ by
        have : i.1 ≠ j.1 := fun h ↦ hi1 (Fin.ext h)
        exact karthikFourGrid_eq_step1_of_not_mem i j (by omega) (by omega) (by omega) (by omega)),
        hg1]
      by_cases hjp : j.1 % 2 = 0
      · rw [karthikStep1Grid_diff_opp q ⟨2 * q - 1 - j.1, by omega⟩ ⟨2 * q - 1 - j.1, by omega⟩
            i₁ j (by dsimp; omega) hjp,
          cast_sub_one_zmod q (2 * q) j.1 (by omega)]
        simp only [hjp, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
        linear_combination h0
      · rw [karthikStep1Grid_diff_opp_symm q i₁ j
            ⟨2 * q - 1 - j.1, by omega⟩ ⟨2 * q - 1 - j.1, by omega⟩ hjp (by dsimp; omega),
          cast_sub_one_zmod q (2 * q) j.1 (by omega)]
        simp only [hjp, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
        linear_combination h0
    · by_cases hq3 : j.1 < 3 * q
      · rw [karthik_target_eq_even q j.1 _ (by omega)]
        let i₁ : Fin (4 * q) := ⟨j.1 - 2 * q, by omega⟩
        have hg1 : karthikFourGrid (4 * q) i₁ j =
            karthikStep1Grid (4 * q) ⟨4 * q - 1 - j.1, by omega⟩ ⟨6 * q - 1 - j.1, by omega⟩ := by
          rw [karthikFourGrid_def,
            karthikSwap3_case2 i₁ j (by dsimp [i₁]; omega) (by dsimp [i₁]; omega),
            karthikStep2Grid_def,
            karthikSwap2_case1 i₁ ⟨j.1 - 2 * q, by omega⟩ rfl (by dsimp; omega)]
          congr 1 <;> (ext; dsimp; omega)
        rw [sum_four_col_update1 j i₁ (fun i hi1 ↦ by
          have : i.1 ≠ j.1 - 2 * q := fun h ↦ hi1 (Fin.ext h)
          exact karthikFourGrid_eq_step1_of_not_mem i j
            (by omega) (by omega) (by omega) (by omega)),
          hg1]
        have hi1_cast : ((i₁.1 : ℕ) : ZMod (4 * q * (4 * q))) =
            (j.1 : ZMod _) - 2 * (q : ZMod _) := by
          simp only [i₁]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        by_cases hjp : j.1 % 2 = 0
        · rw [karthikStep1Grid_diff_opp q ⟨4 * q - 1 - j.1, by omega⟩ ⟨6 * q - 1 - j.1, by omega⟩
              i₁ j (by dsimp; omega) hjp,
            cast_sub_one_zmod q (4 * q) j.1 (by omega),
            cast_sub_one_zmod q (6 * q) j.1 (by omega), hi1_cast]
          simp only [hjp, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          linear_combination 2 * h0
        · rw [karthikStep1Grid_diff_opp_symm q i₁ j
              ⟨4 * q - 1 - j.1, by omega⟩ ⟨6 * q - 1 - j.1, by omega⟩ hjp (by dsimp; omega),
            cast_sub_one_zmod q (4 * q) j.1 (by omega),
            cast_sub_one_zmod q (6 * q) j.1 (by omega), hi1_cast]
          simp only [hjp, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          linear_combination 2 * h0
      · rw [karthik_target_eq_odd q j.1 _ (by omega)]
        let i₁ : Fin (4 * q) := ⟨j.1 - 2 * q, by omega⟩
        let i₂ : Fin (4 * q) := ⟨j.1, hj⟩
        have hne : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
        have hg1 : karthikFourGrid (4 * q) i₁ j = karthikStep1Grid (4 * q) i₁ i₁ := by
          rw [karthikFourGrid_def,
            karthikSwap3_case2 i₁ j (by dsimp [i₁]; omega) (by dsimp [i₁]; omega),
            karthikStep2Grid_def,
            karthikSwap2_else i₁ i₁ (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)
              (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)]
        have hg2 : karthikFourGrid (4 * q) i₂ j =
            karthikStep1Grid (4 * q) ⟨6 * q - 1 - j.1, by omega⟩ ⟨4 * q - 1 - j.1, by omega⟩ := by
          rw [karthikFourGrid_def,
            karthikSwap3_else i₂ j (by simp [i₂]; omega) (by simp [i₂]; omega),
            karthikStep2Grid_def, karthikSwap2_case4 i₂ j rfl (by omega)]
        rw [sum_four_col_update2 j i₁ i₂ hne (fun i hi1 hi2 ↦ by
          have : i.1 ≠ j.1 - 2 * q := fun h ↦ hi1 (Fin.ext h)
          have : i.1 ≠ j.1 := fun h ↦ hi2 (Fin.ext h)
          exact karthikFourGrid_eq_step1_of_not_mem i j
            (by omega) (by omega) (by omega) (by omega)),
          hg1, hg2]
        have hi1_cast : ((i₁.1 : ℕ) : ZMod (4 * q * (4 * q))) =
            (j.1 : ZMod _) - 2 * (q : ZMod _) := by
          simp only [i₁]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        by_cases hjp : j.1 % 2 = 0
        · rw [karthikStep1Grid_diff_even q i₁ i₁ i₁ j (by dsimp [i₁]; omega) hjp,
            karthikStep1Grid_diff_opp q ⟨6 * q - 1 - j.1, by omega⟩ ⟨4 * q - 1 - j.1, by omega⟩
              i₂ j (by dsimp; omega) hjp,
            cast_sub_one_zmod q (6 * q) j.1 (by omega), cast_sub_one_zmod q (4 * q) j.1 (by omega),
            hi1_cast]
          simp only [hjp, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          linear_combination h0
        · rw [karthikStep1Grid_diff_odd q i₁ i₁ i₁ j (by dsimp [i₁]; omega) hjp,
            karthikStep1Grid_diff_opp_symm q i₂ j
              ⟨6 * q - 1 - j.1, by omega⟩ ⟨4 * q - 1 - j.1, by omega⟩ hjp (by dsimp; omega),
            cast_sub_one_zmod q (6 * q) j.1 (by omega), cast_sub_one_zmod q (4 * q) j.1 (by omega),
            hi1_cast]
          simp only [hjp, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
          linear_combination h0

private lemma zsmul_zmod_sq_eq_iff (n : ℕ) (hn : 0 < n) (a b : ℤ) :
    a • (n : ZMod (n * n)) = b • (n : ZMod (n * n)) ↔ (n : ℤ) ∣ a - b := by
  simp only [zsmul_eq_mul]
  rw [← sub_eq_zero, ← sub_mul, ← Int.cast_natCast (R := ZMod (n * n)) n, ← Int.cast_sub,
    ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
  exact mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr hn.ne')

private lemma eq_add_two_mul_or_of_four_mul_dvd {q a b : ℕ} (hq : 0 < q) (ha : a < 4 * q)
    (hb : b < 4 * q) (hne : a ≠ b) (hdvd : (4 : ℤ) * (q : ℤ) ∣ 2 * ((b : ℤ) - (a : ℤ))) :
    b = a + 2 * q ∨ a = b + 2 * q := by
  have h2q : (2 : ℤ) * (q : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
    have hrew : (4 : ℤ) * (q : ℤ) = 2 * (2 * (q : ℤ)) := by ring
    rw [hrew] at hdvd
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdvd
  obtain ⟨k, hk⟩ := h2q
  have hq_nn : (0 : ℤ) ≤ 2 * (q : ℤ) := by omega
  have hk_gt : -2 < k := by
    by_contra hle
    have hmul : 2 * (q : ℤ) * k ≤ 2 * (q : ℤ) * (-2) :=
      mul_le_mul_of_nonneg_left (by omega) hq_nn
    omega
  have hk_lt : k < 2 := by
    by_contra hge
    have hmul : 2 * (q : ℤ) * 2 ≤ 2 * (q : ℤ) * k :=
      mul_le_mul_of_nonneg_left (by omega) hq_nn
    omega
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hk_cases : k = 1 ∨ k = -1 := by omega
  rcases hk_cases with rfl | rfl
  · left; omega
  · right; omega

private lemma range_zsmul_parity_shift {q : ℕ} (hq : 0 < q) (P : Fin (4 * q) → Prop)
    [DecidablePred P] (hP : ∀ x y : Fin (4 * q), y.1 = x.1 + 2 * q → ¬ (P x ↔ P y)) :
    Set.range (fun x : Fin (4 * q) ↦
      if (P x ↔ x.1 % 2 = 0) then
        (-2 * (x.1 : ℤ)) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))
      else
        (-2 * (x.1 : ℤ) - 1) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))) =
      (AddSubgroup.zmultiples ((4 * q : ℕ) : ZMod (4 * q * (4 * q))) :
        Set (ZMod (4 * q * (4 * q)))) := by
  classical
  have h4q : 0 < 4 * q := by omega
  have : NeZero (4 * q * (4 * q)) := ⟨(Nat.mul_pos h4q h4q).ne'⟩
  let c : Fin (4 * q) → ℤ := fun x ↦
    if (P x ↔ x.1 % 2 = 0) then -2 * (x.1 : ℤ) else -2 * (x.1 : ℤ) - 1
  have hc_eq : ∀ x : Fin (4 * q),
      (if (P x ↔ x.1 % 2 = 0) then
        (-2 * (x.1 : ℤ)) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))
      else
        (-2 * (x.1 : ℤ) - 1) • ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))) =
      c x • ((4 * q : ℕ) : ZMod (4 * q * (4 * q))) := by
    intro x; dsimp only [c]; split_ifs <;> rfl
  simp_rw [hc_eq]
  let H := AddSubgroup.zmultiples ((4 * q : ℕ) : ZMod (4 * q * (4 * q)))
  let _ : Fintype H := Subtype.fintype (· ∈ H)
  let f : Fin (4 * q) → H :=
    fun x ↦ ⟨c x • ((4 * q : ℕ) : ZMod (4 * q * (4 * q))), AddSubgroup.zsmul_mem_zmultiples _ _⟩
  have hf_inj : Function.Injective f := by
    intro x y heq
    have hdvd : ((4 * q : ℕ) : ℤ) ∣ c x - c y :=
      (zsmul_zmod_sq_eq_iff (4 * q) h4q _ _).mp (congrArg Subtype.val heq)
    push_cast at hdvd
    have hdvd2 : (2 : ℤ) ∣ c x - c y := dvd_trans ⟨2 * (q : ℤ), by ring⟩ hdvd
    by_cases hxy : x.1 = y.1
    · exact Fin.ext hxy
    · exfalso
      dsimp only [c] at hdvd hdvd2
      split_ifs at hdvd hdvd2 with h1 h2 h2
      · have hrew : -2 * (x.1 : ℤ) - -2 * (y.1 : ℤ) = 2 * ((y.1 : ℤ) - (x.1 : ℤ)) := by ring
        rw [hrew] at hdvd
        rcases eq_add_two_mul_or_of_four_mul_dvd hq x.isLt y.isLt hxy hdvd with h | h
        · exact hP x y h (h1.trans ((by omega : x.1 % 2 = 0 ↔ y.1 % 2 = 0).trans h2.symm))
        · exact hP y x h (h2.trans ((by omega : y.1 % 2 = 0 ↔ x.1 % 2 = 0).trans h1.symm))
      · omega
      · omega
      · have hrew : (-2 * (x.1 : ℤ) - 1) - (-2 * (y.1 : ℤ) - 1) =
            2 * ((y.1 : ℤ) - (x.1 : ℤ)) := by ring
        rw [hrew] at hdvd
        rcases eq_add_two_mul_or_of_four_mul_dvd hq x.isLt y.isLt hxy hdvd with h | h
        · exact hP x y h (by by_cases hxP : P x <;> by_cases hyP : P y <;> simp_all)
        · exact hP y x h (by by_cases hxP : P x <;> by_cases hyP : P y <;> simp_all)
  have hcard : Fintype.card (Fin (4 * q)) = Fintype.card H := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Additive.natCard_zmultiples_zmod_mul_right h4q h4q]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  ext z
  simp only [Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨x, rfl⟩
    exact AddSubgroup.zsmul_mem_zmultiples _ _
  · intro hz
    obtain ⟨x, hx⟩ := hf_bij.surjective ⟨z, hz⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- **Theorem 4.3**: for every positive multiple `n` of `4`, `karthikFourGrid n`
is an `n × n` subgroup magic rectangle over `ZMod (n * n)` with both row-sum and column-sum
subgroups equal to `AddSubgroup.zmultiples (n : ZMod (n * n))`. -/
theorem isSubgroupMagicRectangle_karthikFourGrid {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) :
    Additive.IsSubgroupMagicRectangle n n
      (AddSubgroup.zmultiples (n : ZMod (n * n)))
      (AddSubgroup.zmultiples (n : ZMod (n * n)))
      (karthikFourGrid n) := by
  obtain ⟨q, rfl⟩ := h4
  have hq : 0 < q := by omega
  have h4q : 0 < 4 * q := by omega
  have hcard := Additive.natCard_zmultiples_zmod_mul_right h4q h4q
  rw [Additive.isSubgroupMagicRectangle_iff]
  refine ⟨bijective_karthikFourGrid ⟨q, rfl⟩ h4q, ?_, hcard, ?_, hcard⟩
  · simp_rw [sum_row_karthikFourGrid q]
    exact range_zsmul_parity_shift hq (fun i ↦ i.1 < 2 * q) (fun x y hxy ↦ by omega)
  · simp_rw [sum_col_karthikFourGrid q]
    exact range_zsmul_parity_shift hq (fun j ↦ q ≤ j.1 ∧ j.1 < 3 * q) (fun x y hxy ↦ by omega)

/-! ### Example 4.4: Explicit `8 × 8` Construction over `ZMod 64` -/

/-- Step 1 `8 × 8` array `𝕄` over `ZMod 64` displayed in Example 4.4 (`main.tex` lines
845–852). -/
def example44Step1 : Fin 8 → Fin 8 → ZMod 64
  | 0, 0 => 1  | 0, 1 => 16 | 0, 2 => 17 | 0, 3 => 32
  | 0, 4 => 33 | 0, 5 => 48 | 0, 6 => 49 | 0, 7 => 64
  | 1, 0 => 2  | 1, 1 => 15 | 1, 2 => 18 | 1, 3 => 31
  | 1, 4 => 34 | 1, 5 => 47 | 1, 6 => 50 | 1, 7 => 63
  | 2, 0 => 3  | 2, 1 => 14 | 2, 2 => 19 | 2, 3 => 30
  | 2, 4 => 35 | 2, 5 => 46 | 2, 6 => 51 | 2, 7 => 62
  | 3, 0 => 4  | 3, 1 => 13 | 3, 2 => 20 | 3, 3 => 29
  | 3, 4 => 36 | 3, 5 => 45 | 3, 6 => 52 | 3, 7 => 61
  | 4, 0 => 5  | 4, 1 => 12 | 4, 2 => 21 | 4, 3 => 28
  | 4, 4 => 37 | 4, 5 => 44 | 4, 6 => 53 | 4, 7 => 60
  | 5, 0 => 6  | 5, 1 => 11 | 5, 2 => 22 | 5, 3 => 27
  | 5, 4 => 38 | 5, 5 => 43 | 5, 6 => 54 | 5, 7 => 59
  | 6, 0 => 7  | 6, 1 => 10 | 6, 2 => 23 | 6, 3 => 26
  | 6, 4 => 39 | 6, 5 => 42 | 6, 6 => 55 | 6, 7 => 58
  | 7, 0 => 8  | 7, 1 => 9  | 7, 2 => 24 | 7, 3 => 25
  | 7, 4 => 40 | 7, 5 => 41 | 7, 6 => 56 | 7, 7 => 57

/-- Step 2 `8 × 8` array `𝕄'` over `ZMod 64` displayed in Example 4.4 (`main.tex` lines
895–902). -/
def example44Step2 : Fin 8 → Fin 8 → ZMod 64
  | 0, 0 => 61 | 0, 1 => 16 | 0, 2 => 17 | 0, 3 => 32
  | 0, 4 => 33 | 0, 5 => 48 | 0, 6 => 49 | 0, 7 => 64
  | 1, 0 => 2  | 1, 1 => 51 | 1, 2 => 18 | 1, 3 => 31
  | 1, 4 => 34 | 1, 5 => 47 | 1, 6 => 50 | 1, 7 => 63
  | 2, 0 => 3  | 2, 1 => 14 | 2, 2 => 19 | 2, 3 => 30
  | 2, 4 => 35 | 2, 5 => 46 | 2, 6 => 15 | 2, 7 => 62
  | 3, 0 => 4  | 3, 1 => 13 | 3, 2 => 20 | 3, 3 => 29
  | 3, 4 => 36 | 3, 5 => 45 | 3, 6 => 52 | 3, 7 => 1
  | 4, 0 => 57 | 4, 1 => 12 | 4, 2 => 21 | 4, 3 => 28
  | 4, 4 => 37 | 4, 5 => 44 | 4, 6 => 53 | 4, 7 => 60
  | 5, 0 => 6  | 5, 1 => 55 | 5, 2 => 22 | 5, 3 => 27
  | 5, 4 => 38 | 5, 5 => 43 | 5, 6 => 54 | 5, 7 => 59
  | 6, 0 => 7  | 6, 1 => 10 | 6, 2 => 23 | 6, 3 => 26
  | 6, 4 => 39 | 6, 5 => 42 | 6, 6 => 11 | 6, 7 => 58
  | 7, 0 => 8  | 7, 1 => 9  | 7, 2 => 24 | 7, 3 => 25
  | 7, 4 => 40 | 7, 5 => 41 | 7, 6 => 56 | 7, 7 => 5

/-- Step 3 `8 × 8` subgroup magic rectangle `𝕄''` over `ZMod 64` displayed in Example 4.4
(`main.tex` lines 951–958). -/
@[expose] def example44Step3 : Fin 8 → Fin 8 → ZMod 64
  | 0, 0 => 33 | 0, 1 => 16 | 0, 2 => 17 | 0, 3 => 32
  | 0, 4 => 61 | 0, 5 => 48 | 0, 6 => 49 | 0, 7 => 64
  | 1, 0 => 2  | 1, 1 => 47 | 1, 2 => 18 | 1, 3 => 31
  | 1, 4 => 34 | 1, 5 => 51 | 1, 6 => 50 | 1, 7 => 63
  | 2, 0 => 3  | 2, 1 => 14 | 2, 2 => 15 | 2, 3 => 30
  | 2, 4 => 35 | 2, 5 => 46 | 2, 6 => 19 | 2, 7 => 62
  | 3, 0 => 4  | 3, 1 => 13 | 3, 2 => 20 | 3, 3 => 1
  | 3, 4 => 36 | 3, 5 => 45 | 3, 6 => 52 | 3, 7 => 29
  | 4, 0 => 57 | 4, 1 => 12 | 4, 2 => 21 | 4, 3 => 28
  | 4, 4 => 37 | 4, 5 => 44 | 4, 6 => 53 | 4, 7 => 60
  | 5, 0 => 6  | 5, 1 => 55 | 5, 2 => 22 | 5, 3 => 27
  | 5, 4 => 38 | 5, 5 => 43 | 5, 6 => 54 | 5, 7 => 59
  | 6, 0 => 7  | 6, 1 => 10 | 6, 2 => 23 | 6, 3 => 26
  | 6, 4 => 39 | 6, 5 => 42 | 6, 6 => 11 | 6, 7 => 58
  | 7, 0 => 8  | 7, 1 => 9  | 7, 2 => 24 | 7, 3 => 25
  | 7, 4 => 40 | 7, 5 => 41 | 7, 6 => 56 | 7, 7 => 5

/-- `example44Step1` agrees entrywise with `karthikStep1Grid 8`. -/
theorem example44Step1_eq : example44Step1 = karthikStep1Grid 8 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `example44Step2` agrees entrywise with `karthikStep2Grid 8`. -/
theorem example44Step2_eq : example44Step2 = karthikStep2Grid 8 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `example44Step3` agrees entrywise with `karthikFourGrid 8`. -/
theorem example44Step3_eq : example44Step3 = karthikFourGrid 8 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Verification of Example 4.4: `example44Step3` is an `8 × 8` subgroup magic
rectangle over `ZMod 64` with row and column subgroups `AddSubgroup.zmultiples (8 : ZMod 64)`,
and its row and column sum vectors match `main.tex` lines 964 and 976. -/
theorem example44_isSMR :
    Additive.IsSubgroupMagicRectangle 8 8
      (AddSubgroup.zmultiples (8 : ZMod 64))
      (AddSubgroup.zmultiples (8 : ZMod 64))
      example44Step3 := by
  rw [example44Step3_eq]
  exact isSubgroupMagicRectangle_karthikFourGrid ⟨2, rfl⟩ (by omega)

end Papers.arxiv_2607_18087
