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

public import Papers.arxiv_2602_20182.CellularAutomatonAlgebra

import Mathlib.Data.Nat.Bitwise

/-!
# Second-Order Cellular Automaton for Square Chocolate Game P-Positions

This module formalizes Section 5 (*Self-Similar Structure and Cellular Automata*, second-order
cellular automaton characterization) of Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida,
*"Recursive Patterns in the Chocolate Game"* (`arXiv:2602.20182`), building on the 2-adic and
combinatorial XOR algebra in `CellularAutomatonAlgebra`.

## Mathematical Overview

1. **Second-Order Cellular Automaton (`caState`)**:
   For integer coordinates `(i, j) : ℤ × ℤ`, the integer sequence `caState i j n` (`n : ℕ`) is
   defined by `caState i j 0 = 0`, `caState i j 1 = 1` if `(i, j) = (1, 1)` and `0` otherwise,
   and the five-term second-order recurrence
   `caState i j (n + 2) = caState i j (n + 1) + caState (i - 1) j (n + 1) +`
   `caState i (j - 1) (n + 1) + caState (i - 1) (j - 1) (n + 1) + caState (i - 1) (j - 1) n`.
   Every entry is nonnegative, vanishes outside `board m m` for `0 < m`, and satisfies exact
   reflection and transpose symmetries (`caState_symm_fst`, `caState_symm_snd`,
   `caState_symm_swap`).

2. **Parity Characterization of P-Positions (Theorem 5.4)**:
   For every positive integer `m`, the P-positions `pPositions m m` of the `m × m` square
   chocolate game coincide with the cells `(i, j) ∈ ℤ × ℤ` where `caState i j m` is odd:
   `mem_pPositions_iff_caState_mod_two`, `pPositions_eq_caState_odd`, and
   `squareValue_eq_zero_iff_caState_odd`.

## Main declarations

- `Papers.arxiv_2602_20182.caState`, `Papers.arxiv_2602_20182.caState_def`
- `Papers.arxiv_2602_20182.caState_zero`, `Papers.arxiv_2602_20182.caState_one`,
  `Papers.arxiv_2602_20182.caState_succ_succ`
- `Papers.arxiv_2602_20182.caState_nonneg`,
  `Papers.arxiv_2602_20182.caState_eq_zero_of_not_mem_board`
- `Papers.arxiv_2602_20182.caState_symm_fst`, `Papers.arxiv_2602_20182.caState_symm_snd`,
  `Papers.arxiv_2602_20182.caState_symm_swap`
- `Papers.arxiv_2602_20182.mem_pPositions_iff_caState_mod_two`,
  `Papers.arxiv_2602_20182.pPositions_eq_caState_odd`,
  `Papers.arxiv_2602_20182.squareValue_eq_zero_iff_caState_odd`,
  `Papers.arxiv_2602_20182.squareValue_eq_zero_iff_caState_mod_two`
- `Papers.arxiv_2602_20182.caState_nonvacuity_witness`

## Source correspondence

- `main.tex` (Section 5, lines 599–717):
  - Second-order cellular automaton definition and properties: `caState`, `caState_def`,
    `caState_zero`, `caState_one`, `caState_succ_succ`, `caState_nonneg`,
    `caState_eq_zero_of_not_mem_board`, `caState_symm_fst`, `caState_symm_snd`,
    `caState_symm_swap`.
  - Theorem 5.4 (lines 601–717): `mem_pPositions_iff_caState_mod_two`,
    `pPositions_eq_caState_odd`, `squareValue_eq_zero_iff_caState_odd`.
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

/-! ### 1. Second-Order Cellular Automaton -/

section CellularAutomatonDef

/-- Second-order cellular automaton state `a_{i,j}(n)` on `ℤ × ℤ` at generation `n : ℕ`. -/
def caState (i j : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => if i = 1 ∧ j = 1 then 1 else 0
  | n + 2 =>
      caState i j (n + 1) + caState (i - 1) j (n + 1) + caState i (j - 1) (n + 1) +
        caState (i - 1) (j - 1) (n + 1) + caState (i - 1) (j - 1) n

/-- Definitional unfolding of `caState`. -/
lemma caState_def (i j : ℤ) (n : ℕ) :
    caState i j n =
      match n with
      | 0 => 0
      | 1 => if i = 1 ∧ j = 1 then 1 else 0
      | k + 2 =>
          caState i j (k + 1) + caState (i - 1) j (k + 1) + caState i (j - 1) (k + 1) +
            caState (i - 1) (j - 1) (k + 1) + caState (i - 1) (j - 1) k := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Generation `0` of `caState` vanishes identically. -/
@[simp, grind =]
theorem caState_zero (i j : ℤ) : caState i j 0 = 0 := rfl

/-- Generation `1` of `caState` equals `1` at `(1, 1)` and `0` elsewhere. -/
@[simp, grind =]
theorem caState_one (i j : ℤ) : caState i j 1 = if i = 1 ∧ j = 1 then 1 else 0 := rfl

/-- Second-order recurrence step for `caState` at generation `n + 2`. -/
@[simp, grind =]
theorem caState_succ_succ (i j : ℤ) (n : ℕ) :
    caState i j (n + 2) =
      caState i j (n + 1) + caState (i - 1) j (n + 1) + caState i (j - 1) (n + 1) +
        caState (i - 1) (j - 1) (n + 1) + caState (i - 1) (j - 1) n := rfl

/-- Every entry `caState i j n` is nonnegative. -/
theorem caState_nonneg (i j : ℤ) (n : ℕ) : 0 ≤ caState i j n := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [caState_zero]
    · rw [caState_one]
      split_ifs <;> norm_num
    · rw [caState_succ_succ]
      have h1 := ih (k + 1) (by omega) i j
      have h2 := ih (k + 1) (by omega) (i - 1) j
      have h3 := ih (k + 1) (by omega) i (j - 1)
      have h4 := ih (k + 1) (by omega) (i - 1) (j - 1)
      have h5 := ih k (by omega) (i - 1) (j - 1)
      omega

/-- For `0 < m`, `caState i j m` vanishes outside `board m m`. -/
theorem caState_eq_zero_of_not_mem_board {m : ℕ} (hm : 0 < m) {i j : ℤ}
    (hij : (i, j) ∉ board m m) : caState i j m = 0 := by
  induction m using Nat.strong_induction_on generalizing i j with
  | ind m ih =>
    rw [mem_board_iff] at hij
    rcases m with _ | _ | k
    · omega
    · rw [caState_one]
      split_ifs with h
      · exact False.elim (hij ⟨by omega, by omega, by omega, by omega⟩)
      · rfl
    · rw [caState_succ_succ]
      have h_out : ∀ x y : ℤ, x ≤ i → i - 1 ≤ x → y ≤ j → j - 1 ≤ y →
          (∀ r ≤ k + 1, (x, y) ∉ board r r) := by
        intro x y hx1 hx2 hy1 hy2 r hr
        rw [mem_board_iff]
        dsimp only
        omega
      have h1 : caState i j (k + 1) = 0 :=
        ih (k + 1) (by omega) (by omega)
          (h_out i j le_rfl (by omega) le_rfl (by omega) (k + 1) le_rfl)
      have h2 : caState (i - 1) j (k + 1) = 0 :=
        ih (k + 1) (by omega) (by omega)
          (h_out (i - 1) j (by omega) le_rfl le_rfl (by omega) (k + 1) le_rfl)
      have h3 : caState i (j - 1) (k + 1) = 0 :=
        ih (k + 1) (by omega) (by omega)
          (h_out i (j - 1) le_rfl (by omega) (by omega) le_rfl (k + 1) le_rfl)
      have h4 : caState (i - 1) (j - 1) (k + 1) = 0 :=
        ih (k + 1) (by omega) (by omega)
          (h_out (i - 1) (j - 1) (by omega) le_rfl (by omega) le_rfl (k + 1) le_rfl)
      have h5 : caState (i - 1) (j - 1) k = 0 := by
        rcases k with _ | k'
        · rw [caState_zero]
        · exact ih (k' + 1) (by omega) (by omega)
            (h_out (i - 1) (j - 1) (by omega) le_rfl (by omega) le_rfl (k' + 1) (by omega))
      rw [h1, h2, h3, h4, h5]
      ring

/-- Diagonal transpose symmetry `caState j i m = caState i j m`. -/
theorem caState_symm_swap (i j : ℤ) (m : ℕ) : caState j i m = caState i j m := by
  induction m using Nat.strong_induction_on generalizing i j with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [caState_zero, caState_zero]
    · rw [caState_one, caState_one]
      split_ifs <;> omega
    · rw [caState_succ_succ, caState_succ_succ,
        ih (k + 1) (by omega) j i, ih (k + 1) (by omega) (j - 1) i,
        ih (k + 1) (by omega) j (i - 1), ih (k + 1) (by omega) (j - 1) (i - 1),
        ih k (by omega) (j - 1) (i - 1)]
      ring

/-- Horizontal reflection symmetry `caState (m + 1 - i) j m = caState i j m`. -/
theorem caState_symm_fst (i j : ℤ) (m : ℕ) : caState (m + 1 - i) j m = caState i j m := by
  induction m using Nat.strong_induction_on generalizing i j with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [caState_zero, caState_zero]
    · rw [caState_one, caState_one]
      split_ifs <;> omega
    · rw [caState_succ_succ, caState_succ_succ]
      have e1 : (((k + 2 : ℕ) : ℤ) + 1 - i) = ((k + 1 : ℕ) : ℤ) + 1 - (i - 1) := by omega
      have e2 : (((k + 1 : ℕ) : ℤ) + 1 - (i - 1)) - 1 = ((k + 1 : ℕ) : ℤ) + 1 - i := by omega
      have e3 : (((k + 1 : ℕ) : ℤ) + 1 - i) = (k : ℤ) + 1 - (i - 1) := by omega
      rw [e1, ih (k + 1) (by omega) (i - 1) j, e2, ih (k + 1) (by omega) i j,
        ih (k + 1) (by omega) (i - 1) (j - 1), ih (k + 1) (by omega) i (j - 1),
        e3, ih k (by omega) (i - 1) (j - 1)]
      ring

/-- Vertical reflection symmetry `caState i (m + 1 - j) m = caState i j m`. -/
theorem caState_symm_snd (i j : ℤ) (m : ℕ) : caState i (m + 1 - j) m = caState i j m := by
  rw [caState_symm_swap, caState_symm_fst, caState_symm_swap]

end CellularAutomatonDef

/-! ### 2. Theorem 5.4 and Intended-Domain Non-Vacuity Witness -/

section MainTheorem

private lemma mem_board_of_bounds {m : ℕ} {x y : ℤ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ m) (hy1 : 1 ≤ y) (hy2 : y ≤ m) :
    (x, y) ∈ board m m := by
  rw [mem_board_iff]
  exact ⟨hx1, hx2, hy1, hy2⟩

private lemma mem_pPositions_iff_caState_mod_two_row_one {n : ℕ} (hn : 0 < n)
    (ih_succ : ∀ x y : ℤ, (x, y) ∈ pPositions (n + 1) (n + 1) ↔ caState x y (n + 1) % 2 = 1)
    {j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 2) :
    (1, j) ∈ pPositions (n + 2) (n + 2) ↔ caState 1 j (n + 2) % 2 = 1 := by
  have h1sub : (1 : ℤ) - 1 = 0 := by norm_num
  rcases eq_or_lt_of_le hj1 with rfl | hj_gt
  · have hb2 : ((1 : ℤ), (1 : ℤ)) ∈ board (n + 2) (n + 2) :=
      mem_board_of_bounds le_rfl (by omega) le_rfl (by omega)
    have hb1 : ((1 : ℤ), (1 : ℤ)) ∈ board (n + 1) (n + 1) :=
      mem_board_of_bounds le_rfl (by omega) le_rfl (by omega)
    have hp2 : ((1 : ℤ), (1 : ℤ)) ∈ pPositions (n + 2) (n + 2) := by
      rw [nimCriterion hb2]
      simp
    have hp1 : ((1 : ℤ), (1 : ℤ)) ∈ pPositions (n + 1) (n + 1) := by
      rw [nimCriterion hb1]
      simp
    have hca : caState 1 1 (n + 2) = caState 1 1 (n + 1) := by
      rw [caState_succ_succ, h1sub]
      have z1 : caState 0 1 (n + 1) = 0 :=
        caState_eq_zero_of_not_mem_board (by omega) (by rw [mem_board_iff]; dsimp only; omega)
      have z2 : caState 1 0 (n + 1) = 0 :=
        caState_eq_zero_of_not_mem_board (by omega) (by rw [mem_board_iff]; dsimp only; omega)
      have z3 : caState 0 0 (n + 1) = 0 :=
        caState_eq_zero_of_not_mem_board (by omega) (by rw [mem_board_iff]; dsimp only; omega)
      have z4 : caState 0 0 n = 0 :=
        caState_eq_zero_of_not_mem_board hn (by rw [mem_board_iff]; dsimp only; omega)
      rw [z1, z2, z3, z4]
      ring
    rw [hca, ← ih_succ 1 1]
    exact iff_of_true hp2 hp1
  · rcases eq_or_lt_of_le hj2 with rfl | hj_lt
    · have hsnd := pPositions_symm_snd (n + 2) 1 1
      have hca_symm := caState_symm_snd 1 1 (n + 2)
      have heq_coord : (((n + 2 : ℕ) : ℤ) + 1 - 1) = (n : ℤ) + 2 := by omega
      rw [heq_coord] at hsnd hca_symm
      rw [hsnd, hca_symm]
      have hb2 : ((1 : ℤ), (1 : ℤ)) ∈ board (n + 2) (n + 2) :=
        mem_board_of_bounds le_rfl (by omega) le_rfl (by omega)
      have hb1 : ((1 : ℤ), (1 : ℤ)) ∈ board (n + 1) (n + 1) :=
        mem_board_of_bounds le_rfl (by omega) le_rfl (by omega)
      have hp2 : ((1 : ℤ), (1 : ℤ)) ∈ pPositions (n + 2) (n + 2) := by
        rw [nimCriterion hb2]
        simp
      have hp1 : ((1 : ℤ), (1 : ℤ)) ∈ pPositions (n + 1) (n + 1) := by
        rw [nimCriterion hb1]
        simp
      have hca : caState 1 1 (n + 2) = caState 1 1 (n + 1) := by
        rw [caState_succ_succ, h1sub]
        have z1 : caState 0 1 (n + 1) = 0 :=
          caState_eq_zero_of_not_mem_board (by omega) (by rw [mem_board_iff]; dsimp only; omega)
        have z2 : caState 1 0 (n + 1) = 0 :=
          caState_eq_zero_of_not_mem_board (by omega) (by rw [mem_board_iff]; dsimp only; omega)
        have z3 : caState 0 0 (n + 1) = 0 :=
          caState_eq_zero_of_not_mem_board (by omega) (by rw [mem_board_iff]; dsimp only; omega)
        have z4 : caState 0 0 n = 0 :=
          caState_eq_zero_of_not_mem_board hn (by rw [mem_board_iff]; dsimp only; omega)
        rw [z1, z2, z3, z4]
        ring
      rw [hca, ← ih_succ 1 1]
      exact iff_of_true hp2 hp1
    · have hca : caState 1 j (n + 2) = caState 1 j (n + 1) + caState 1 (j - 1) (n + 1) := by
        rw [caState_succ_succ, h1sub]
        have z1 : caState 0 j (n + 1) = 0 :=
          caState_eq_zero_of_not_mem_board (by omega) (by rw [mem_board_iff]; dsimp only; omega)
        have z2 : caState 0 (j - 1) (n + 1) = 0 :=
          caState_eq_zero_of_not_mem_board (by omega) (by rw [mem_board_iff]; dsimp only; omega)
        have z3 : caState 0 (j - 1) n = 0 :=
          caState_eq_zero_of_not_mem_board hn (by rw [mem_board_iff]; dsimp only; omega)
        rw [z1, z2, z3]
        ring
      rw [hca, int_add_mod_two_eq_one_iff, ← ih_succ 1 j, ← ih_succ 1 (j - 1)]
      obtain ⟨a, ha_def⟩ : ∃ a : ℕ, a = (j - 1).toNat := ⟨_, rfl⟩
      obtain ⟨b, hb_def⟩ : ∃ b : ℕ, b = (((n + 2 : ℕ) : ℤ) - j).toNat := ⟨_, rfl⟩
      have ha : a ≠ 0 := by omega
      have hb : b ≠ 0 := by omega
      have hab : a + b = n + 1 := by omega
      have hb_cur : ((1 : ℤ), j) ∈ board (n + 2) (n + 2) :=
        mem_board_of_bounds le_rfl (by omega) hj1 hj2
      have hb_p1 : ((1 : ℤ), j) ∈ board (n + 1) (n + 1) :=
        mem_board_of_bounds le_rfl (by omega) hj1 (by omega)
      have hb_p2 : ((1 : ℤ), j - 1) ∈ board (n + 1) (n + 1) :=
        mem_board_of_bounds le_rfl (by omega) (by omega) (by omega)
      have h0 : ((1 : ℤ), j) ∈ pPositions (n + 2) (n + 2) ↔ a ^^^ b = n + 1 := by
        rw [nimCriterion hb_cur]
        have e1 : (((1 : ℤ) - 1).toNat) = 0 := by omega
        have e2 : (((n + 2 : ℕ) : ℤ) - 1).toNat = n + 1 := by omega
        rw [e1, ← ha_def, e2, ← hb_def, Nat.zero_xor]
        exact xor3_eq_zero_iff a (n + 1) b
      have h1 : ((1 : ℤ), j) ∈ pPositions (n + 1) (n + 1) ↔ a ^^^ (b - 1) = n := by
        rw [nimCriterion hb_p1]
        have e1 : (((1 : ℤ) - 1).toNat) = 0 := by omega
        have e2 : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by omega
        have e3 : (((n + 1 : ℕ) : ℤ) - j).toNat = b - 1 := by omega
        rw [e1, ← ha_def, e2, e3, Nat.zero_xor]
        exact xor3_eq_zero_iff a n (b - 1)
      have h2 : ((1 : ℤ), j - 1) ∈ pPositions (n + 1) (n + 1) ↔ (a - 1) ^^^ b = n := by
        rw [nimCriterion hb_p2]
        have e1 : (((1 : ℤ) - 1).toNat) = 0 := by omega
        have e2 : ((j - 1 - 1).toNat) = a - 1 := by omega
        have e3 : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by omega
        have e4 : (((n + 1 : ℕ) : ℤ) - (j - 1)).toNat = b := by omega
        rw [e1, e2, e3, e4, Nat.zero_xor]
        exact xor3_eq_zero_iff (a - 1) n b
      rw [h0, h1, h2]
      exact boundary_xor_iff ha hb hab

private lemma mem_pPositions_iff_caState_mod_two_interior {n : ℕ} (hn : 0 < n)
    (ih_succ : ∀ x y : ℤ, (x, y) ∈ pPositions (n + 1) (n + 1) ↔ caState x y (n + 1) % 2 = 1)
    (ih_curr : ∀ x y : ℤ, (x, y) ∈ pPositions n n ↔ caState x y n % 2 = 1)
    {i j : ℤ} (hi1 : 1 < i) (hi2 : i < n + 2) (hj1 : 1 < j) (hj2 : j < n + 2) :
    (i, j) ∈ pPositions (n + 2) (n + 2) ↔ caState i j (n + 2) % 2 = 1 := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ, a = (i - 1).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℕ, b = (((n + 2 : ℕ) : ℤ) - i).toNat := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ, c = (j - 1).toNat := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = (((n + 2 : ℕ) : ℤ) - j).toNat := ⟨_, rfl⟩
  have ha : a ≠ 0 := by omega
  have hb_ne : b ≠ 0 := by omega
  have hc : c ≠ 0 := by omega
  have hd : d ≠ 0 := by omega
  have hsum : a + b = c + d := by omega
  have ha1 : a - 1 = (i - 1 - 1).toNat := by omega
  have hb1 : b - 1 = (((n + 1 : ℕ) : ℤ) - i).toNat := by omega
  have hb0 : b = (((n + 1 : ℕ) : ℤ) - (i - 1)).toNat := by omega
  have hc1 : c - 1 = (j - 1 - 1).toNat := by omega
  have hd1 : d - 1 = (((n + 1 : ℕ) : ℤ) - j).toNat := by omega
  have hd0 : d = (((n + 1 : ℕ) : ℤ) - (j - 1)).toNat := by omega
  have hb2_eq : b - 1 = ((n : ℤ) - (i - 1)).toNat := by omega
  have hd2_eq : d - 1 = ((n : ℤ) - (j - 1)).toNat := by omega
  have b00 := mem_board_of_bounds (m := n + 2) (x := i) (y := j)
    (by omega) (by omega) (by omega) (by omega)
  have b11 := mem_board_of_bounds (m := n + 1) (x := i) (y := j)
    (by omega) (by omega) (by omega) (by omega)
  have b12 := mem_board_of_bounds (m := n + 1) (x := i - 1) (y := j)
    (by omega) (by omega) (by omega) (by omega)
  have b13 := mem_board_of_bounds (m := n + 1) (x := i) (y := j - 1)
    (by omega) (by omega) (by omega) (by omega)
  have b14 := mem_board_of_bounds (m := n + 1) (x := i - 1) (y := j - 1)
    (by omega) (by omega) (by omega) (by omega)
  have b20 := mem_board_of_bounds (m := n) (x := i - 1) (y := j - 1)
    (by omega) (by omega) (by omega) (by omega)
  have p00 := mem_pPositions_iff_xor4 b00 a b c d ha_def hb_def hc_def hd_def
  have p11 := mem_pPositions_iff_xor4 b11 a (b - 1) c (d - 1) ha_def hb1 hc_def hd1
  have p12 := mem_pPositions_iff_xor4 b12 (a - 1) b c (d - 1) ha1 hb0 hc_def hd1
  have p13 := mem_pPositions_iff_xor4 b13 a (b - 1) (c - 1) d ha_def hb1 hc1 hd0
  have p14 := mem_pPositions_iff_xor4 b14 (a - 1) b (c - 1) d ha1 hb0 hc1 hd0
  have p20 := mem_pPositions_iff_xor4 b20 (a - 1) (b - 1) (c - 1) (d - 1)
    ha1 hb2_eq hc1 hd2_eq
  have hint := interior_xor_iff a b c d ha hb_ne hc hd hsum
  have hca_eq : caState i j (n + 2) % 2 = 1 ↔
      Xor
        (Xor
          (Xor ((a - 1) ^^^ b ^^^ (c - 1) ^^^ d = 0)
            ((a - 1) ^^^ b ^^^ c ^^^ (d - 1) = 0))
          (Xor (a ^^^ (b - 1) ^^^ (c - 1) ^^^ d = 0)
            (a ^^^ (b - 1) ^^^ c ^^^ (d - 1) = 0)))
        ((a - 1) ^^^ (b - 1) ^^^ (c - 1) ^^^ (d - 1) = 0) := by
    rw [caState_succ_succ]
    refine (int_add5_mod_two_eq_one_iff
      (caState i j (n + 1)) (caState (i - 1) j (n + 1)) (caState i (j - 1) (n + 1))
      (caState (i - 1) (j - 1) (n + 1)) (caState (i - 1) (j - 1) n)).trans ?_
    have h14 := (ih_succ (i - 1) (j - 1)).symm.trans p14
    have h12 := (ih_succ (i - 1) j).symm.trans p12
    have h13 := (ih_succ i (j - 1)).symm.trans p13
    have h11 := (ih_succ i j).symm.trans p11
    have h20 := (ih_curr (i - 1) (j - 1)).symm.trans p20
    rw [h14, h12, h13, h11, h20]
  exact p00.trans (hint.trans hca_eq.symm)

/-- **Theorem 5.4 (Cellular Automaton Parity Characterization).** For any positive integer `m`
and any `(i, j) ∈ ℤ × ℤ`, `(i, j)` is a P-position of `C_{m,m}` if and only if `caState i j m`
is odd (`caState i j m % 2 = 1`). -/
theorem mem_pPositions_iff_caState_mod_two {m : ℕ} (hm : 0 < m) (i j : ℤ) :
    (i, j) ∈ pPositions m m ↔ caState i j m % 2 = 1 := by
  induction m using Nat.strong_induction_on generalizing i j with
  | ind m ih =>
    by_cases hij : (i, j) ∈ board m m
    · rcases m with _ | _ | _ | k
      · omega
      · rw [mem_board_iff] at hij
        dsimp only at hij
        obtain rfl : i = 1 := by omega
        obtain rfl : j = 1 := by omega
        have hb : ((1 : ℤ), (1 : ℤ)) ∈ board 1 1 := by simp
        rw [nimCriterion hb, caState_one]
        decide
      · rw [mem_board_iff] at hij
        dsimp only at hij
        have hi : i = 1 ∨ i = 2 := by omega
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          · rw [nimCriterion hij]
            decide
      · obtain ⟨n, hm_eq⟩ : ∃ n, k + 1 + 1 + 1 = n + 2 := ⟨k + 1, rfl⟩
        rw [hm_eq] at hij ⊢
        have hn : 0 < n := by omega
        have ih_succ : ∀ x y : ℤ,
            (x, y) ∈ pPositions (n + 1) (n + 1) ↔ caState x y (n + 1) % 2 = 1 :=
          fun x y ↦ ih (n + 1) (by omega) (by omega) x y
        have ih_curr : ∀ x y : ℤ,
            (x, y) ∈ pPositions n n ↔ caState x y n % 2 = 1 :=
          fun x y ↦ ih n (by omega) hn x y
        have hb := mem_board_iff.mp hij
        dsimp only at hb
        rcases eq_or_lt_of_le hb.1 with rfl | hi_gt
        · exact mem_pPositions_iff_caState_mod_two_row_one hn ih_succ hb.2.2.1 hb.2.2.2
        · rcases eq_or_lt_of_le hb.2.1 with hi_eq | hi_lt
          · have hfst := pPositions_symm_fst (n + 2) 1 j
            have hca_fst := caState_symm_fst 1 j (n + 2)
            have heq_i : (((n + 2 : ℕ) : ℤ) + 1 - 1) = i := by omega
            rw [heq_i] at hfst hca_fst
            rw [hfst, hca_fst]
            exact mem_pPositions_iff_caState_mod_two_row_one hn ih_succ hb.2.2.1 hb.2.2.2
          · rcases eq_or_lt_of_le hb.2.2.1 with rfl | hj_gt
            · rw [← pPositions_symm_swap (n + 2) i 1, ← caState_symm_swap i 1 (n + 2)]
              exact mem_pPositions_iff_caState_mod_two_row_one hn ih_succ hb.1 hb.2.1
            · rcases eq_or_lt_of_le hb.2.2.2 with hj_eq | hj_lt
              · have hfst := pPositions_symm_fst (n + 2) 1 i
                have hca_fst := caState_symm_fst 1 i (n + 2)
                have heq_j : (((n + 2 : ℕ) : ℤ) + 1 - 1) = j := by omega
                rw [heq_j] at hfst hca_fst
                rw [← pPositions_symm_swap (n + 2) i j, ← caState_symm_swap i j (n + 2),
                  hfst, hca_fst]
                exact mem_pPositions_iff_caState_mod_two_row_one hn ih_succ hb.1 hb.2.1
              · exact mem_pPositions_iff_caState_mod_two_interior hn ih_succ ih_curr
                  hi_gt hi_lt hj_gt hj_lt
    · have h1 : (i, j) ∉ pPositions m m := fun h ↦ hij (pPositions_subset_board m m h)
      have h2 : caState i j m = 0 := caState_eq_zero_of_not_mem_board hm hij
      rw [h2]
      simp [h1]

/-- Set equality form of Theorem 5.4: for every positive integer `m`, `pPositions m m` equals the
set of integer pairs `(i, j)` where `caState i j m ≡ 1 [ZMOD 2]`. -/
theorem pPositions_eq_caState_odd {m : ℕ} (hm : 0 < m) :
    pPositions m m = {p : ℤ × ℤ | Int.ModEq 2 (caState p.1 p.2 m) 1} := by
  refine Set.ext fun ⟨i, j⟩ ↦ ?_
  change (i, j) ∈ pPositions m m ↔ Int.ModEq 2 (caState i j m) 1
  rw [mem_pPositions_iff_caState_mod_two hm i j, Int.ModEq]
  norm_num

/-- Binary square indicator characterization via `caState`: for any cell `(i, j) ∈ board m m`,
`squareValue m i j = 0` if and only if `caState i j m ≡ 1 [ZMOD 2]`. -/
theorem squareValue_eq_zero_iff_caState_odd {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m) :
    squareValue m i j = 0 ↔ Int.ModEq 2 (caState i j m) 1 := by
  have hm : 0 < m := by
    rw [mem_board_iff] at hij
    omega
  rw [← mem_pPositions_sq_iff_squareValue_eq_zero hij,
    mem_pPositions_iff_caState_mod_two hm i j, Int.ModEq]
  norm_num

/-- Mod-2 form of `squareValue_eq_zero_iff_caState_odd` on `board m m`. -/
theorem squareValue_eq_zero_iff_caState_mod_two {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m) :
    squareValue m i j = 0 ↔ caState i j m % 2 = 1 := by
  rw [squareValue_eq_zero_iff_caState_odd hij, Int.ModEq]
  norm_num

/-- Concrete intended-domain non-vacuity witness for `caState` and Theorem 5.4 on
`m = 1, 2, 3, 4`, verifying exact set equalities
`pPositions m m = {p | Int.ModEq 2 (caState p.1 p.2 m) 1}`, nontrivial integer cellular automaton
states `caState 1 2 3 = 2`, `caState 2 2 3 = 5`, `caState 1 2 4 = 3`, `caState 2 2 4 = 11`, and
boundary vanishing `caState 0 1 4 = 0`. -/
theorem caState_nonvacuity_witness :
    pPositions 1 1 = {p : ℤ × ℤ | Int.ModEq 2 (caState p.1 p.2 1) 1} ∧
      pPositions 2 2 = {p : ℤ × ℤ | Int.ModEq 2 (caState p.1 p.2 2) 1} ∧
      pPositions 3 3 = {p : ℤ × ℤ | Int.ModEq 2 (caState p.1 p.2 3) 1} ∧
      pPositions 4 4 = {p : ℤ × ℤ | Int.ModEq 2 (caState p.1 p.2 4) 1} ∧
      caState 1 1 1 = 1 ∧ (1, 1) ∈ pPositions 1 1 ∧
      caState 2 2 2 = 1 ∧ (2, 2) ∈ pPositions 2 2 ∧
      caState 1 2 3 = 2 ∧ ¬ Int.ModEq 2 (caState 1 2 3) 1 ∧ (1, 2) ∉ pPositions 3 3 ∧
      caState 2 2 3 = 5 ∧ Int.ModEq 2 (caState 2 2 3) 1 ∧ (2, 2) ∈ pPositions 3 3 ∧
      caState 1 2 4 = 3 ∧ Int.ModEq 2 (caState 1 2 4) 1 ∧ (1, 2) ∈ pPositions 4 4 ∧
      caState 2 2 4 = 11 ∧ Int.ModEq 2 (caState 2 2 4) 1 ∧ (2, 2) ∈ pPositions 4 4 ∧
      caState 0 1 4 = 0 := by
  refine ⟨pPositions_eq_caState_odd (by omega), pPositions_eq_caState_odd (by omega),
    pPositions_eq_caState_odd (by omega), pPositions_eq_caState_odd (by omega), ?_⟩
  have h111 : caState 1 1 1 = 1 := by decide
  have h222 : caState 2 2 2 = 1 := by decide
  have h123 : caState 1 2 3 = 2 := by decide
  have h223 : caState 2 2 3 = 5 := by decide
  have h124 : caState 1 2 4 = 3 := by decide
  have h224 : caState 2 2 4 = 11 := by decide
  have h014 : caState 0 1 4 = 0 := by decide
  refine ⟨h111, ?_, h222, ?_, h123, ?_, ?_, h223, ?_, ?_, h124, ?_, ?_, h224, ?_, ?_, h014⟩
  · rw [mem_pPositions_iff_caState_mod_two (by omega), h111]
    decide
  · rw [mem_pPositions_iff_caState_mod_two (by omega), h222]
    decide
  · rw [Int.ModEq, h123]
    norm_num
  · rw [mem_pPositions_iff_caState_mod_two (by omega), h123]
    norm_num
  · rw [Int.ModEq, h223]
    norm_num
  · rw [mem_pPositions_iff_caState_mod_two (by omega), h223]
    decide
  · rw [Int.ModEq, h124]
    norm_num
  · rw [mem_pPositions_iff_caState_mod_two (by omega), h124]
    decide
  · rw [Int.ModEq, h224]
    norm_num
  · rw [mem_pPositions_iff_caState_mod_two (by omega), h224]
    decide

end MainTheorem

end Papers.arxiv_2602_20182
