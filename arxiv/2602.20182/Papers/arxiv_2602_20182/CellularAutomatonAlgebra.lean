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

public import Papers.arxiv_2602_20182.Recurrence

import Mathlib.Data.Nat.Bitwise

/-!
# 2-Adic and Combinatorial XOR Algebra for the Cellular Automaton

This module collects the 2-adic valuation, bitwise XOR/AND, parity, and unrestricted board
symmetry identities supporting Theorem 5.4 in Section 5 (*Self-Similar Structure and Cellular
Automata*) of Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the
Chocolate Game"* (`arXiv:2602.20182`), proved in Lean under standard Lean axioms.

## Mathematical Overview

1. **2-Adic Valuation and Bitwise Carry Identities**:
   - `add_eq_xor_add_two_and`: binary addition identity `x + y = (x ^^^ y) + 2 * (x &&& y)`.
   - `twoVal_eq_iff_xor_sub_one`, `twoVal_xor_of_lt`, `twoVal_xor_of_eq`: 2-adic valuation
     comparisons governing subtraction by `1` and bitwise XOR via `twoVal` from `Recurrence`.

2. **XOR Recurrences and Unrestricted Board Symmetries**:
   - `boundary_xor_iff` and `interior_xor_iff`: five-term XOR parity equivalences underlying the
     boundary and interior steps of the second-order cellular automaton recurrence.
   - `mem_pPositions_iff_xor4`, `pPositions_symm_swap`, `pPositions_symm_fst`,
     `pPositions_symm_snd`: four-term Nim criterion bridge and unrestricted reflection and
     transpose symmetries of `pPositions m m` on `ℤ × ℤ`.

## Main declarations

- `Papers.arxiv_2602_20182.add_eq_xor_add_two_and`
- `Papers.arxiv_2602_20182.twoVal_eq_iff_xor_sub_one`
- `Papers.arxiv_2602_20182.twoVal_xor_of_lt`,
  `Papers.arxiv_2602_20182.twoVal_xor_of_eq`
- `Papers.arxiv_2602_20182.xor3_eq_zero_iff`,
  `Papers.arxiv_2602_20182.int_add_mod_two_eq_one_iff`,
  `Papers.arxiv_2602_20182.int_add5_mod_two_eq_one_iff`
- `Papers.arxiv_2602_20182.boundary_xor_iff`,
  `Papers.arxiv_2602_20182.interior_xor_iff`,
  `Papers.arxiv_2602_20182.mem_pPositions_iff_xor4`
- `Papers.arxiv_2602_20182.pPositions_symm_swap`,
  `Papers.arxiv_2602_20182.pPositions_symm_fst`,
  `Papers.arxiv_2602_20182.pPositions_symm_snd`

## Source correspondence

- `main.tex` (Section 5, lines 599–717):
  - Algebraic bitwise and 2-adic lemmas for Theorem 5.4: `boundary_xor_iff`,
    `interior_xor_iff`, `mem_pPositions_iff_xor4`.
  - Unrestricted symmetry wrappers over Proposition 3.1: `pPositions_symm_swap`,
    `pPositions_symm_fst`, `pPositions_symm_snd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_20182

/-! ### 1. Bitwise and 2-Adic Valuation Identities -/

section BitwiseAlgebra

private lemma two_mul_xor_two_mul (a b : ℕ) : (2 * a) ^^^ (2 * b) = 2 * (a ^^^ b) := by
  simpa [Nat.bit_val] using Nat.xor_bit false a false b

private lemma two_mul_add_one_xor_two_mul (a b : ℕ) :
    (2 * a + 1) ^^^ (2 * b) = 2 * (a ^^^ b) + 1 := by
  simpa [Nat.bit_val] using Nat.xor_bit true a false b

private lemma two_mul_xor_two_mul_add_one (a b : ℕ) :
    (2 * a) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 := by
  simpa [Nat.bit_val] using Nat.xor_bit false a true b

private lemma two_mul_add_one_xor_two_mul_add_one (a b : ℕ) :
    (2 * a + 1) ^^^ (2 * b + 1) = 2 * (a ^^^ b) := by
  simpa [Nat.bit_val] using Nat.xor_bit true a true b

private lemma two_mul_and_two_mul (a b : ℕ) : (2 * a) &&& (2 * b) = 2 * (a &&& b) := by
  simpa [Nat.bit_val] using Nat.land_bit false a false b

private lemma two_mul_add_one_and_two_mul (a b : ℕ) :
    (2 * a + 1) &&& (2 * b) = 2 * (a &&& b) := by
  simpa [Nat.bit_val] using Nat.land_bit true a false b

private lemma two_mul_and_two_mul_add_one (a b : ℕ) :
    (2 * a) &&& (2 * b + 1) = 2 * (a &&& b) := by
  simpa [Nat.bit_val] using Nat.land_bit false a true b

private lemma two_mul_add_one_and_two_mul_add_one (a b : ℕ) :
    (2 * a + 1) &&& (2 * b + 1) = 2 * (a &&& b) + 1 := by
  simpa [Nat.bit_val] using Nat.land_bit true a true b

private lemma nat_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  simpa [Nat.xor_assoc] using congrArg (· ^^^ b) h

private lemma nat_xor_cancel_right {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  simpa [Nat.xor_assoc] using congrArg (· ^^^ c) h

private lemma nat_xor_cancel_left {a b c : ℕ} (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [Nat.xor_comm c a, Nat.xor_comm c b] at h
  exact nat_xor_cancel_right h

/-- Binary addition decomposes into bitwise XOR plus twice bitwise AND:
`x + y = (x ^^^ y) + 2 * (x &&& y)`. -/
theorem add_eq_xor_add_two_and (x y : ℕ) : x + y = (x ^^^ y) + 2 * (x &&& y) := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩
      · have h := ih a (by omega) b
        rw [two_mul_xor_two_mul, two_mul_and_two_mul]; omega
      · have h := ih a (by omega) b
        rw [two_mul_xor_two_mul_add_one, two_mul_and_two_mul_add_one]; omega
      · have h := ih a (by omega) b
        rw [two_mul_add_one_xor_two_mul, two_mul_add_one_and_two_mul]; omega
      · have h := ih a (by omega) b
        rw [two_mul_add_one_xor_two_mul_add_one, two_mul_add_one_and_two_mul_add_one]; omega

private lemma pos_two_adic_ind {P : ℕ → ℕ → Prop}
    (h_even_even : ∀ a b : ℕ, 0 < a → 0 < b → P a b → P (2 * a) (2 * b))
    (h_even_odd : ∀ a b : ℕ, 0 < a → P (2 * a) (2 * b + 1))
    (h_odd_even : ∀ a b : ℕ, 0 < b → P (2 * a + 1) (2 * b))
    (h_odd_odd : ∀ a b : ℕ, P (2 * a + 1) (2 * b + 1))
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : P x y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩
    · exact h_even_even a b (by omega) (by omega) (ih a (by omega) (by omega) (by omega))
    · exact h_even_odd a b (by omega)
    · exact h_odd_even a b (by omega)
    · exact h_odd_odd a b

private lemma pos_two_adic_lt_ind {P : ℕ → ℕ → Prop}
    (h_even_even : ∀ a b : ℕ, 0 < a → 0 < b → twoVal a < twoVal b →
      P a b → P (2 * a) (2 * b))
    (h_odd_even : ∀ a b : ℕ, 0 < b → P (2 * a + 1) (2 * b))
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : twoVal x < twoVal y) : P x y := by
  refine pos_two_adic_ind (P := fun x y ↦ twoVal x < twoVal y → P x y)
    (fun a b ha hb ih hlt ↦ ?_) (fun a b ha hlt ↦ ?_) (fun a b hb _ ↦ h_odd_even a b hb)
    (fun a b hlt ↦ ?_) hx hy h
  · rw [twoVal_two_mul ha, twoVal_two_mul hb] at hlt
    exact h_even_even a b ha hb (by omega) (ih (by omega))
  · rw [twoVal_two_mul ha, twoVal_two_mul_add_one] at hlt; omega
  · simp only [twoVal_two_mul_add_one] at hlt; omega

private lemma pos_two_adic_eq_ind {P : ℕ → ℕ → Prop}
    (h_even_even : ∀ a b : ℕ, 0 < a → 0 < b → twoVal a = twoVal b →
      P a b → P (2 * a) (2 * b))
    (h_odd_odd : ∀ a b : ℕ, P (2 * a + 1) (2 * b + 1))
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : twoVal x = twoVal y) : P x y := by
  refine pos_two_adic_ind (P := fun x y ↦ twoVal x = twoVal y → P x y)
    (fun a b ha hb ih heq ↦ ?_) (fun a b ha heq ↦ ?_) (fun a b hb heq ↦ ?_)
    (fun a b _ ↦ h_odd_odd a b) hx hy h
  · rw [twoVal_two_mul ha, twoVal_two_mul hb] at heq
    exact h_even_even a b ha hb (by omega) (ih (by omega))
  · rw [twoVal_two_mul ha, twoVal_two_mul_add_one] at heq; omega
  · rw [twoVal_two_mul_add_one, twoVal_two_mul hb] at heq; omega

private lemma xor_eq_sub_one_cases {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^^^ y =
      if twoVal x < twoVal y then ((x - 1) ^^^ y) + 1
      else if twoVal y < twoVal x then (x ^^^ (y - 1)) + 1
      else (x - 1) ^^^ (y - 1) := by
  refine pos_two_adic_ind (P := fun x y ↦ x ^^^ y =
      if twoVal x < twoVal y then ((x - 1) ^^^ y) + 1
      else if twoVal y < twoVal x then (x ^^^ (y - 1)) + 1
      else (x - 1) ^^^ (y - 1)) ?_ ?_ ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)
  · intro a b ha hb ih
    rw [twoVal_two_mul ha, twoVal_two_mul hb,
      show 2 * a - 1 = 2 * (a - 1) + 1 by omega, show 2 * b - 1 = 2 * (b - 1) + 1 by omega,
      two_mul_xor_two_mul, two_mul_add_one_xor_two_mul, two_mul_xor_two_mul_add_one,
      two_mul_add_one_xor_two_mul_add_one]
    split_ifs at ih ⊢ <;> omega
  · intro a b ha
    rw [twoVal_two_mul ha, twoVal_two_mul_add_one, show (2 * b + 1) - 1 = 2 * b by omega,
      two_mul_xor_two_mul_add_one, two_mul_xor_two_mul]
    split_ifs <;> omega
  · intro a b hb
    rw [twoVal_two_mul_add_one, twoVal_two_mul hb, show (2 * a + 1) - 1 = 2 * a by omega,
      two_mul_add_one_xor_two_mul, two_mul_xor_two_mul]
    split_ifs <;> omega
  · intro a b
    rw [twoVal_two_mul_add_one, twoVal_two_mul_add_one,
      show (2 * a + 1) - 1 = 2 * a by omega, show (2 * b + 1) - 1 = 2 * b by omega,
      two_mul_add_one_xor_two_mul_add_one, two_mul_xor_two_mul]
    split_ifs <;> omega

/-- Positive integers `x` and `y` have equal 2-adic valuation if and only if
`x ^^^ (y - 1) = (x - 1) ^^^ y`. -/
theorem twoVal_eq_iff_xor_sub_one {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    twoVal x = twoVal y ↔ x ^^^ (y - 1) = (x - 1) ^^^ y := by
  refine pos_two_adic_ind
    (P := fun x y ↦ twoVal x = twoVal y ↔ x ^^^ (y - 1) = (x - 1) ^^^ y)
    ?_ ?_ ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)
  · intro a b ha hb _
    rw [twoVal_two_mul ha, twoVal_two_mul hb,
      show 2 * a - 1 = 2 * (a - 1) + 1 by omega, show 2 * b - 1 = 2 * (b - 1) + 1 by omega,
      two_mul_xor_two_mul_add_one, two_mul_add_one_xor_two_mul]
    omega
  · intro a b ha
    rw [twoVal_two_mul ha, twoVal_two_mul_add_one,
      show 2 * a - 1 = 2 * (a - 1) + 1 by omega, show (2 * b + 1) - 1 = 2 * b by omega,
      two_mul_xor_two_mul, two_mul_add_one_xor_two_mul_add_one]
    have hne : a ^^^ b ≠ (a - 1) ^^^ b := fun heq ↦ by
      have := nat_xor_cancel_right heq; omega
    omega
  · intro a b hb
    rw [twoVal_two_mul_add_one, twoVal_two_mul hb,
      show (2 * a + 1) - 1 = 2 * a by omega, show 2 * b - 1 = 2 * (b - 1) + 1 by omega,
      two_mul_add_one_xor_two_mul_add_one, two_mul_xor_two_mul]
    have hne : a ^^^ (b - 1) ≠ a ^^^ b := fun heq ↦ by
      have := nat_xor_cancel_left heq; omega
    omega
  · intro a b
    rw [twoVal_two_mul_add_one, twoVal_two_mul_add_one,
      show (2 * a + 1) - 1 = 2 * a by omega, show (2 * b + 1) - 1 = 2 * b by omega,
      two_mul_add_one_xor_two_mul, two_mul_xor_two_mul_add_one]
    simp

private lemma sub_one_xor_sub_one_of_lt {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : twoVal x < twoVal y) :
    (x - 1) ^^^ (y - 1) = (x ^^^ (y - 1)) + 1 := by
  refine pos_two_adic_lt_ind (P := fun x y ↦ (x - 1) ^^^ (y - 1) = (x ^^^ (y - 1)) + 1)
    ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) h
  · intro a b _ _ _ ih
    rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega, show 2 * b - 1 = 2 * (b - 1) + 1 by omega,
      two_mul_add_one_xor_two_mul_add_one, two_mul_xor_two_mul_add_one]
    omega
  · intro a b _
    rw [show (2 * a + 1) - 1 = 2 * a by omega, show 2 * b - 1 = 2 * (b - 1) + 1 by omega,
      two_mul_xor_two_mul_add_one, two_mul_add_one_xor_two_mul_add_one]

/-- When `twoVal x < twoVal y` for positive `x, y`, `twoVal (x ^^^ y) = twoVal x`. -/
theorem twoVal_xor_of_lt {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : twoVal x < twoVal y) : twoVal (x ^^^ y) = twoVal x := by
  refine pos_two_adic_lt_ind (P := fun x y ↦ twoVal (x ^^^ y) = twoVal x)
    ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) h
  · intro a b ha _ _ ih
    have hab : 0 < a ^^^ b := Nat.pos_of_ne_zero fun heq ↦ by
      obtain rfl := nat_xor_eq_zero heq; omega
    rw [two_mul_xor_two_mul, twoVal_two_mul hab, twoVal_two_mul ha, ih]
  · intro a b _
    rw [two_mul_add_one_xor_two_mul, twoVal_two_mul_add_one, twoVal_two_mul_add_one]

/-- When `twoVal x = twoVal y` for distinct positive `x, y`, `twoVal x < twoVal (x ^^^ y)`. -/
theorem twoVal_xor_of_eq {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : twoVal x = twoVal y) (hne : x ≠ y) :
    twoVal x < twoVal (x ^^^ y) := by
  refine pos_two_adic_eq_ind (P := fun x y ↦ x ≠ y → twoVal x < twoVal (x ^^^ y))
    ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) h hne
  · intro a b ha _ _ ih hne'
    have hab : 0 < a ^^^ b := Nat.pos_of_ne_zero fun heq ↦ by
      have := nat_xor_eq_zero heq; omega
    rw [twoVal_two_mul ha, two_mul_xor_two_mul, twoVal_two_mul hab]
    exact Nat.succ_lt_succ (ih (by omega))
  · intro a b hne'
    have hab : 0 < a ^^^ b := Nat.pos_of_ne_zero fun heq ↦ hne' (by rw [nat_xor_eq_zero heq])
    rw [twoVal_two_mul_add_one, two_mul_add_one_xor_two_mul_add_one, twoVal_two_mul hab]
    omega

private lemma twoVal_and_of_eq {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : twoVal x = twoVal y) :
    x &&& y ≠ 0 ∧ twoVal (x &&& y) = twoVal x := by
  refine pos_two_adic_eq_ind (P := fun x y ↦ x &&& y ≠ 0 ∧ twoVal (x &&& y) = twoVal x)
    ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) h
  · intro a b ha _ _ ⟨hand, hval⟩
    rw [two_mul_and_two_mul, twoVal_two_mul ha]
    exact ⟨by omega, by rw [twoVal_two_mul (Nat.pos_of_ne_zero hand), hval]⟩
  · intro a b
    rw [twoVal_two_mul_add_one, two_mul_add_one_and_two_mul_add_one, twoVal_two_mul_add_one]
    exact ⟨by omega, rfl⟩

private lemma twoVal_and_of_lt {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : twoVal x < twoVal y) (hand : x &&& y ≠ 0) :
    twoVal x < twoVal (x &&& y) := by
  refine pos_two_adic_lt_ind (P := fun x y ↦ x &&& y ≠ 0 → twoVal x < twoVal (x &&& y))
    ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) h hand
  · intro a b ha _ _ ih hand'
    rw [two_mul_and_two_mul] at hand'
    have hand'' : a &&& b ≠ 0 := by omega
    rw [twoVal_two_mul ha, two_mul_and_two_mul, twoVal_two_mul (Nat.pos_of_ne_zero hand'')]
    exact Nat.succ_lt_succ (ih hand'')
  · intro a b _ hand'
    rw [two_mul_add_one_and_two_mul] at hand' ⊢
    have hand'' : a &&& b ≠ 0 := by omega
    rw [twoVal_two_mul_add_one, twoVal_two_mul (Nat.pos_of_ne_zero hand'')]
    omega

private lemma twoVal_xor_sub_one_add_one {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : twoVal x < twoVal y) :
    twoVal ((x ^^^ (y - 1)) + 1) = twoVal x := by
  refine pos_two_adic_lt_ind (P := fun x y ↦ twoVal ((x ^^^ (y - 1)) + 1) = twoVal x)
    ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) h
  · intro a b ha _ _ ih
    have e3 : 2 * (a ^^^ (b - 1)) + 1 + 1 = 2 * ((a ^^^ (b - 1)) + 1) := by ring
    rw [show 2 * b - 1 = 2 * (b - 1) + 1 by omega, two_mul_xor_two_mul_add_one, e3,
      twoVal_two_mul (by omega), twoVal_two_mul ha, ih]
  · intro a b _
    rw [twoVal_two_mul_add_one, show 2 * b - 1 = 2 * (b - 1) + 1 by omega,
      two_mul_add_one_xor_two_mul_add_one, twoVal_two_mul_add_one]

private lemma twoVal_sub_one_and_sub_one_add_one {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : twoVal x < twoVal y) :
    twoVal (((x - 1) &&& (y - 1)) + 1) = twoVal x := by
  refine pos_two_adic_lt_ind
    (P := fun x y ↦ twoVal (((x - 1) &&& (y - 1)) + 1) = twoVal x)
    ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) h
  · intro a b ha _ _ ih
    have e3 : 2 * ((a - 1) &&& (b - 1)) + 1 + 1 = 2 * (((a - 1) &&& (b - 1)) + 1) := by ring
    rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega, show 2 * b - 1 = 2 * (b - 1) + 1 by omega,
      two_mul_add_one_and_two_mul_add_one, e3, twoVal_two_mul (by omega), twoVal_two_mul ha, ih]
  · intro a b _
    rw [twoVal_two_mul_add_one, show (2 * a + 1) - 1 = 2 * a by omega,
      show 2 * b - 1 = 2 * (b - 1) + 1 by omega,
      two_mul_and_two_mul_add_one, twoVal_two_mul_add_one]

private lemma and_sub_one_ne_zero_of_lt {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : twoVal x < twoVal y) : x &&& (y - 1) ≠ 0 := by
  refine pos_two_adic_lt_ind (P := fun x y ↦ x &&& (y - 1) ≠ 0)
    ?_ ?_ (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) h
  · intro a b _ _ _ ih
    rw [show 2 * b - 1 = 2 * (b - 1) + 1 by omega, two_mul_and_two_mul_add_one]; omega
  · intro a b _
    rw [show 2 * b - 1 = 2 * (b - 1) + 1 by omega, two_mul_add_one_and_two_mul_add_one]; omega

end BitwiseAlgebra

/-! ### 2. Combinatorial XOR Identities and Board Symmetries -/

section CombinatorialIdentities

private lemma xor_comm_iff (P Q : Prop) : Xor P Q ↔ Xor Q P := by rw [Xor, Xor]; exact or_comm

private lemma xor_assoc_iff (P Q R : Prop) : Xor (Xor P Q) R ↔ Xor P (Xor Q R) := by
  rw [Xor, Xor, Xor, Xor]; tauto

private lemma xor_false_left_iff (P : Prop) : Xor False P ↔ P := by rw [Xor]; simp

private lemma xor_false_right_iff (P : Prop) : Xor P False ↔ P := by rw [Xor]; simp

private lemma xor_self_iff (P : Prop) : Xor P P ↔ False := by rw [Xor]; tauto

private lemma xor_congr_iff {P₁ P₂ Q₁ Q₂ : Prop} (h₁ : P₁ ↔ P₂) (h₂ : Q₁ ↔ Q₂) :
    Xor P₁ Q₁ ↔ Xor P₂ Q₂ := by rw [h₁, h₂]

private lemma xor4_swap_pairs (A B C D : Prop) :
    Xor (Xor A B) (Xor C D) ↔ Xor (Xor B A) (Xor D C) :=
  xor_congr_iff (xor_comm_iff A B) (xor_comm_iff C D)

private lemma xor4_swap_outer (A B C D : Prop) :
    Xor (Xor A B) (Xor C D) ↔ Xor (Xor C D) (Xor A B) :=
  xor_comm_iff (Xor A B) (Xor C D)

private lemma xor4_transpose (A B C D : Prop) :
    Xor (Xor A B) (Xor C D) ↔ Xor (Xor A C) (Xor B D) := by
  rw [xor_assoc_iff, ← xor_assoc_iff B C D, xor_comm_iff B C,
    xor_assoc_iff C B D, ← xor_assoc_iff]

private lemma xor4_swap_34 (x y z w : ℕ) :
    x ^^^ y ^^^ z ^^^ w = x ^^^ y ^^^ w ^^^ z := by
  rw [Nat.xor_assoc (x ^^^ y) z w, Nat.xor_comm z w, ← Nat.xor_assoc (x ^^^ y) w z]

/-- Three-term XOR vanishing equivalence: `x ^^^ y ^^^ z = 0 ↔ x ^^^ z = y`. -/
theorem xor3_eq_zero_iff (x y z : ℕ) : x ^^^ y ^^^ z = 0 ↔ x ^^^ z = y := by
  rw [Nat.xor_assoc, Nat.xor_comm y z, ← Nat.xor_assoc]
  exact ⟨nat_xor_eq_zero, fun h ↦ h ▸ Nat.xor_self (x ^^^ z)⟩

/-- Binary sum parity equivalence: `(x + y) % 2 = 1 ↔ Xor (x % 2 = 1) (y % 2 = 1)`. -/
theorem int_add_mod_two_eq_one_iff (x y : ℤ) :
    (x + y) % 2 = 1 ↔ Xor (x % 2 = 1) (y % 2 = 1) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rw [Xor]
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1 <;> omega

/-- Five-term integer sum parity equivalence matching the cellular automaton recurrence order. -/
theorem int_add5_mod_two_eq_one_iff (x₁ x₂ x₃ x₄ x₅ : ℤ) :
    (x₁ + x₂ + x₃ + x₄ + x₅) % 2 = 1 ↔
      Xor
        (Xor
          (Xor (x₄ % 2 = 1) (x₂ % 2 = 1))
          (Xor (x₃ % 2 = 1) (x₁ % 2 = 1)))
        (x₅ % 2 = 1) := by
  rw [int_add_mod_two_eq_one_iff, int_add_mod_two_eq_one_iff,
    int_add_mod_two_eq_one_iff, int_add_mod_two_eq_one_iff]
  refine xor_congr_iff ?_ Iff.rfl
  rw [xor_assoc_iff (Xor (x₁ % 2 = 1) (x₂ % 2 = 1)) (x₃ % 2 = 1) (x₄ % 2 = 1),
    xor4_swap_outer, xor4_swap_pairs, xor4_transpose]

/-- Boundary XOR parity step: for positive `a, b` with `a + b = n + 1`, `a ^^^ b = n + 1` holds
if and only if exactly one of `a ^^^ (b - 1) = n` and `(a - 1) ^^^ b = n` holds. -/
theorem boundary_xor_iff {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b = n + 1) :
    a ^^^ b = n + 1 ↔ Xor (a ^^^ (b - 1) = n) ((a - 1) ^^^ b = n) := by
  have hcases := xor_eq_sub_one_cases ha hb
  rcases lt_trichotomy (twoVal a) (twoVal b) with hlt | heq | hgt
  · split_ifs at hcases <;> try omega
    have hand : a &&& (b - 1) ≠ 0 := and_sub_one_ne_zero_of_lt ha hb hlt
    have hsum : a + (b - 1) = (a ^^^ (b - 1)) + 2 * (a &&& (b - 1)) :=
      add_eq_xor_add_two_and a (b - 1)
    have hne : (a ^^^ (b - 1) = n) ↔ False := iff_false_intro (by omega)
    have hiff : a ^^^ b = n + 1 ↔ (a - 1) ^^^ b = n := by omega
    rw [hne, xor_false_left_iff, hiff]
  · split_ifs at hcases <;> try omega
    have hle_sum := add_eq_xor_add_two_and (a - 1) (b - 1)
    have hne : (a ^^^ b = n + 1) ↔ False := iff_false_intro (by omega)
    have hsub : a ^^^ (b - 1) = (a - 1) ^^^ b := (twoVal_eq_iff_xor_sub_one ha hb).mp heq
    rw [hne, hsub, xor_self_iff]
  · split_ifs at hcases <;> try omega
    have hand : b &&& (a - 1) ≠ 0 := and_sub_one_ne_zero_of_lt hb ha hgt
    rw [Nat.land_comm] at hand
    have hsum : (a - 1) + b = ((a - 1) ^^^ b) + 2 * ((a - 1) &&& b) :=
      add_eq_xor_add_two_and (a - 1) b
    have hne : ((a - 1) ^^^ b = n) ↔ False := iff_false_intro (by omega)
    have hiff : a ^^^ b = n + 1 ↔ a ^^^ (b - 1) = n := by omega
    rw [hne, xor_false_right_iff, hiff]

private lemma no_cross_of_lt {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hsum : a + b = c + d) (hab : twoVal a < twoVal b) (hcd : twoVal c < twoVal d) :
    (a - 1) ^^^ b ≠ c ^^^ (d - 1) := by
  intro heq
  have hx := xor_eq_sub_one_cases ha hb
  split_ifs at hx
  have h1 : a ^^^ b = (c ^^^ (d - 1)) + 1 := by omega
  have hval_ac : twoVal a = twoVal c := by
    have ha' := twoVal_xor_of_lt ha hb hab
    have hc' := twoVal_xor_sub_one_add_one hc hd hcd
    rw [← ha', h1, hc']
  have h2 : (c - 1) ^^^ (d - 1) = a ^^^ b := by
    rw [sub_one_xor_sub_one_of_lt hc hd hcd, h1]
  have hs1 := add_eq_xor_add_two_and a b
  have hs2 := add_eq_xor_add_two_and (c - 1) (d - 1)
  have hand_eq : a &&& b = ((c - 1) &&& (d - 1)) + 1 := by omega
  have hand_ne : a &&& b ≠ 0 := by omega
  have hlt1 := twoVal_and_of_lt ha hb hab hand_ne
  have hlt2 := twoVal_sub_one_and_sub_one_add_one hc hd hcd
  rw [hand_eq, hlt2] at hlt1
  omega

private lemma no_diag_of_eq_lt {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hsum : a + b = c + d) (hab : twoVal a = twoVal b)
    (hcd : twoVal c < twoVal d) :
    (a - 1) ^^^ (b - 1) ≠ (c - 1) ^^^ (d - 1) := by
  intro heq
  have hx := xor_eq_sub_one_cases ha hb
  split_ifs at hx <;> try omega
  have h1 : a ^^^ b = (c ^^^ (d - 1)) + 1 := by
    rw [hx, heq, sub_one_xor_sub_one_of_lt hc hd hcd]
  have hne : a ≠ b := fun h ↦ by subst h; simp at h1
  have hlt_ac : twoVal a < twoVal c := by
    have ha' := twoVal_xor_of_eq ha hb hab hne
    have hc' := twoVal_xor_sub_one_add_one hc hd hcd
    rw [h1, hc'] at ha'; exact ha'
  have hs1 := add_eq_xor_add_two_and a b
  have hs2 := add_eq_xor_add_two_and (c - 1) (d - 1)
  have h2 : (c - 1) ^^^ (d - 1) = a ^^^ b := by
    rw [sub_one_xor_sub_one_of_lt hc hd hcd, h1]
  have hand_eq : a &&& b = ((c - 1) &&& (d - 1)) + 1 := by omega
  obtain ⟨_, ha_and⟩ := twoVal_and_of_eq ha hb hab
  have hc_and := twoVal_sub_one_and_sub_one_add_one hc hd hcd
  rw [hand_eq, hc_and] at ha_and
  omega

private lemma no_xor_of_eq_lt {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hsum : a + b = c + d) (hab : twoVal a = twoVal b)
    (hcd : twoVal c < twoVal d) :
    a ^^^ b ≠ c ^^^ d := by
  intro heq
  have hne : a ≠ b := fun h ↦ by
    subst h; simp only [Nat.xor_self] at heq
    obtain rfl := nat_xor_eq_zero heq.symm; omega
  have hlt_ac : twoVal a < twoVal c := by
    have ha' := twoVal_xor_of_eq ha hb hab hne
    have hc' := twoVal_xor_of_lt hc hd hcd
    rw [heq, hc'] at ha'; exact ha'
  have hs1 := add_eq_xor_add_two_and a b
  have hs2 := add_eq_xor_add_two_and c d
  rw [heq] at hs1
  have hand_eq : a &&& b = c &&& d := by omega
  obtain ⟨hand_ne, ha_and⟩ := twoVal_and_of_eq ha hb hab
  have hc_and := twoVal_and_of_lt hc hd hcd (by omega)
  rw [← hand_eq, ha_and] at hc_and
  omega

private lemma interior_xor_iff_ordered (a b c d : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : twoVal a ≤ twoVal b) (hcd : twoVal c ≤ twoVal d) (hsum : a + b = c + d) :
    a ^^^ b ^^^ c ^^^ d = 0 ↔
      Xor
        (Xor
          (Xor ((a - 1) ^^^ b ^^^ (c - 1) ^^^ d = 0)
            ((a - 1) ^^^ b ^^^ c ^^^ (d - 1) = 0))
          (Xor (a ^^^ (b - 1) ^^^ (c - 1) ^^^ d = 0)
            (a ^^^ (b - 1) ^^^ c ^^^ (d - 1) = 0)))
        ((a - 1) ^^^ (b - 1) ^^^ (c - 1) ^^^ (d - 1) = 0) := by
  have hiff : ∀ x y : ℕ, (x ^^^ y = 0 ↔ x = y) :=
    fun x y ↦ ⟨nat_xor_eq_zero, fun h ↦ h ▸ Nat.xor_self x⟩
  rw [Nat.xor_assoc (a ^^^ b) c d, Nat.xor_assoc ((a - 1) ^^^ b) (c - 1) d,
    Nat.xor_assoc ((a - 1) ^^^ b) c (d - 1), Nat.xor_assoc (a ^^^ (b - 1)) (c - 1) d,
    Nat.xor_assoc (a ^^^ (b - 1)) c (d - 1), Nat.xor_assoc ((a - 1) ^^^ (b - 1)) (c - 1) (d - 1),
    hiff, hiff, hiff, hiff, hiff, hiff]
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt <;>
    rcases eq_or_lt_of_le hcd with hcd_eq | hcd_lt
  · have hx := xor_eq_sub_one_cases ha hb
    split_ifs at hx <;> try omega
    have hy := xor_eq_sub_one_cases hc hd
    split_ifs at hy <;> try omega
    have hs1 := (twoVal_eq_iff_xor_sub_one ha hb).mp hab_eq
    have hs2 := (twoVal_eq_iff_xor_sub_one hc hd).mp hcd_eq
    have h0 : ((a - 1) ^^^ (b - 1) = (c - 1) ^^^ (d - 1)) ↔ (a ^^^ b = c ^^^ d) := by
      rw [← hx, ← hy]
    rw [← hs1, ← hs2, xor_self_iff, xor_false_left_iff, h0]
  · have h_xor : (a ^^^ b = c ^^^ d) ↔ False :=
      iff_false_intro (no_xor_of_eq_lt ha hb hc hd hsum hab_eq hcd_lt)
    have h_diag : ((a - 1) ^^^ (b - 1) = (c - 1) ^^^ (d - 1)) ↔ False :=
      iff_false_intro (no_diag_of_eq_lt ha hb hc hd hsum hab_eq hcd_lt)
    have hs1 := (twoVal_eq_iff_xor_sub_one ha hb).mp hab_eq
    rw [h_xor, ← hs1, xor_self_iff, h_diag, xor_self_iff]
  · have h_xor : (a ^^^ b = c ^^^ d) ↔ False :=
      iff_false_intro (fun h ↦ no_xor_of_eq_lt hc hd ha hb hsum.symm hcd_eq hab_lt h.symm)
    have h_diag : ((a - 1) ^^^ (b - 1) = (c - 1) ^^^ (d - 1)) ↔ False :=
      iff_false_intro (fun h ↦ no_diag_of_eq_lt hc hd ha hb hsum.symm hcd_eq hab_lt h.symm)
    have hs2 := (twoVal_eq_iff_xor_sub_one hc hd).mp hcd_eq
    rw [h_xor, ← hs2, xor_self_iff, xor_self_iff, xor_self_iff, h_diag, xor_self_iff]
  · have hx := xor_eq_sub_one_cases ha hb
    split_ifs at hx <;> try omega
    have hy := xor_eq_sub_one_cases hc hd
    split_ifs at hy <;> try omega
    have h_main : (a ^^^ b = c ^^^ d) ↔ ((a - 1) ^^^ b = (c - 1) ^^^ d) := by omega
    have h_diag : ((a - 1) ^^^ (b - 1) = (c - 1) ^^^ (d - 1)) ↔
        (a ^^^ (b - 1) = c ^^^ (d - 1)) := by
      rw [sub_one_xor_sub_one_of_lt ha hb hab_lt, sub_one_xor_sub_one_of_lt hc hd hcd_lt]
      omega
    have h_c1 : ((a - 1) ^^^ b = c ^^^ (d - 1)) ↔ False :=
      iff_false_intro (no_cross_of_lt ha hb hc hd hsum hab_lt hcd_lt)
    have h_c2 : (a ^^^ (b - 1) = (c - 1) ^^^ d) ↔ False :=
      iff_false_intro (fun h ↦ no_cross_of_lt hc hd ha hb hsum.symm hcd_lt hab_lt h.symm)
    rw [h_c1, h_c2, xor_false_right_iff, xor_false_left_iff, h_diag, xor_assoc_iff,
      xor_self_iff, xor_false_right_iff, h_main]

/-- Interior five-term XOR parity equivalence: for positive `a, b, c, d` satisfying
`a + b = c + d`, `a ^^^ b ^^^ c ^^^ d = 0` holds if and only if an odd number of the five
shifted 4-tuples `(a-1,b,c-1,d)`, `(a-1,b,c,d-1)`, `(a,b-1,c-1,d)`, `(a,b-1,c,d-1)`, and
`(a-1,b-1,c-1,d-1)` have XOR equal to `0`. -/
theorem interior_xor_iff (a b c d : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hsum : a + b = c + d) :
    a ^^^ b ^^^ c ^^^ d = 0 ↔
      Xor
        (Xor
          (Xor ((a - 1) ^^^ b ^^^ (c - 1) ^^^ d = 0)
            ((a - 1) ^^^ b ^^^ c ^^^ (d - 1) = 0))
          (Xor (a ^^^ (b - 1) ^^^ (c - 1) ^^^ d = 0)
            (a ^^^ (b - 1) ^^^ c ^^^ (d - 1) = 0)))
        ((a - 1) ^^^ (b - 1) ^^^ (c - 1) ^^^ (d - 1) = 0) := by
  rcases le_total (twoVal a) (twoVal b) with hab | hba <;>
    rcases le_total (twoVal c) (twoVal d) with hcd | hdc
  · exact interior_xor_iff_ordered a b c d ha hb hc hd hab hcd hsum
  · have h := interior_xor_iff_ordered a b d c ha hb hd hc hab hdc (by omega)
    rw [xor4_swap_34 a b d c, xor4_swap_34 (a - 1) (b - 1) (d - 1) (c - 1),
      xor4_swap_34 (a - 1) b (d - 1) c, xor4_swap_34 (a - 1) b d (c - 1),
      xor4_swap_34 a (b - 1) (d - 1) c, xor4_swap_34 a (b - 1) d (c - 1)] at h
    rw [h, xor4_swap_pairs]
  · have h := interior_xor_iff_ordered b a c d hb ha hc hd hba hcd (by omega)
    rw [Nat.xor_comm b a, Nat.xor_comm (b - 1) (a - 1),
      Nat.xor_comm (b - 1) a, Nat.xor_comm b (a - 1)] at h
    rw [h, xor4_swap_outer]
  · have h := interior_xor_iff_ordered b a d c hb ha hd hc hba hdc (by omega)
    rw [Nat.xor_comm b a, Nat.xor_comm (b - 1) (a - 1),
      Nat.xor_comm (b - 1) a, Nat.xor_comm b (a - 1),
      xor4_swap_34 a b d c, xor4_swap_34 (a - 1) (b - 1) (d - 1) (c - 1),
      xor4_swap_34 (a - 1) b (d - 1) c, xor4_swap_34 (a - 1) b d (c - 1),
      xor4_swap_34 a (b - 1) (d - 1) c, xor4_swap_34 a (b - 1) d (c - 1)] at h
    rw [h, xor4_swap_outer, xor4_swap_pairs]

/-- Four-term XOR form of `nimCriterion` for `(i, j) ∈ board m m` with horizontal distances
`a, b` and vertical distances `c, d` grouped as `a ^^^ b ^^^ c ^^^ d = 0`. -/
theorem mem_pPositions_iff_xor4 {m : ℕ} {i j : ℤ} (hij : (i, j) ∈ board m m)
    (a b c d : ℕ) (ha : a = (i - 1).toNat) (hb : b = ((m : ℤ) - i).toNat)
    (hc : c = (j - 1).toNat) (hd : d = ((m : ℤ) - j).toNat) :
    (i, j) ∈ pPositions m m ↔ a ^^^ b ^^^ c ^^^ d = 0 := by
  rw [nimCriterion hij, ← ha, ← hb, ← hc, ← hd,
    Nat.xor_assoc a c b, Nat.xor_comm c b, ← Nat.xor_assoc a b c]

/-- Unrestricted diagonal transpose symmetry of `pPositions m m` across all `(i, j) ∈ ℤ × ℤ`. -/
theorem pPositions_symm_swap (m : ℕ) (i j : ℤ) :
    (j, i) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m := by
  by_cases hij : (i, j) ∈ board m m
  · exact mem_pPositions_symm_swap hij
  · have hji : (j, i) ∉ board m m := fun h ↦ hij <| by
      rw [mem_board_iff] at h ⊢; exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    exact ⟨fun h ↦ False.elim (hji (pPositions_subset_board m m h)),
      fun h ↦ False.elim (hij (pPositions_subset_board m m h))⟩

/-- Unrestricted horizontal reflection symmetry of `pPositions m m` across all
`(i, j) ∈ ℤ × ℤ`. -/
theorem pPositions_symm_fst (m : ℕ) (i j : ℤ) :
    ((m : ℤ) + 1 - i, j) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m := by
  by_cases hij : (i, j) ∈ board m m
  · rw [show (m : ℤ) + 1 - i = (m : ℤ) - i + 1 by omega]
    exact mem_pPositions_symm_fst hij
  · have hij' : ((m : ℤ) + 1 - i, j) ∉ board m m := fun h ↦ hij <| by
      rw [mem_board_iff] at h ⊢; dsimp only at h ⊢; omega
    exact ⟨fun h ↦ False.elim (hij' (pPositions_subset_board m m h)),
      fun h ↦ False.elim (hij (pPositions_subset_board m m h))⟩

/-- Unrestricted vertical reflection symmetry of `pPositions m m` across all
`(i, j) ∈ ℤ × ℤ`. -/
theorem pPositions_symm_snd (m : ℕ) (i j : ℤ) :
    (i, (m : ℤ) + 1 - j) ∈ pPositions m m ↔ (i, j) ∈ pPositions m m := by
  by_cases hij : (i, j) ∈ board m m
  · rw [show (m : ℤ) + 1 - j = (m : ℤ) - j + 1 by omega]
    exact mem_pPositions_symm_snd hij
  · have hij' : (i, (m : ℤ) + 1 - j) ∉ board m m := fun h ↦ hij <| by
      rw [mem_board_iff] at h ⊢; dsimp only at h ⊢; omega
    exact ⟨fun h ↦ False.elim (hij' (pPositions_subset_board m m h)),
      fun h ↦ False.elim (hij (pPositions_subset_board m m h))⟩

end CombinatorialIdentities

end Papers.arxiv_2602_20182
