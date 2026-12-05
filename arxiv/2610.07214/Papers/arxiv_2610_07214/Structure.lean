module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Structure and Separation for Primes $p \equiv 7 \pmod{36}$

This module formalizes Section 3 of Shen Harman and Dana Paquin, *"The One-Power Erdős Conjecture
for Primes $p \equiv 7 \pmod{36}$"* (`arXiv:2610.07214`).

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero custom axioms).

## Main declarations

- **Pairwise coprimality (`thm:coprime`)**:
  - Integer identities for $x = 6k + 1$ ($k \in \mathbb{Z}$): `int_gcd_self_six_mul_sub_one`,
    `int_gcd_self_two_mul_sub_one`, `int_gcd_six_mul_sub_one_two_mul_sub_one`,
    `int_gcd_six_mul_sub_one_six_mul_sub_seven`, `int_gcd_two_mul_sub_one_six_mul_sub_seven`,
    `int_gcd_self_six_mul_sub_seven`, `int_gcd_self_six_mul_sub_seven_eq_one_or_seven`,
    `int_gcd_self_six_mul_sub_seven_eq_seven_iff`,
    `int_seven_dvd_iff_seven_dvd_six_mul_sub_seven`,
    `int_not_fortynine_dvd_and_six_mul_sub_seven`, `pairwise_coprime_int`.
  - Natural-number counterparts for $x = 6k + 1$ ($k \in \mathbb{N}$):
    `nat_gcd_self_six_mul_sub_one`, `nat_gcd_self_two_mul_sub_one`,
    `nat_gcd_six_mul_sub_one_two_mul_sub_one`, `nat_gcd_six_mul_sub_one_six_mul_sub_seven`,
    `nat_gcd_two_mul_sub_one_six_mul_sub_seven`, `nat_gcd_self_six_mul_sub_seven`,
    `nat_gcd_self_six_mul_sub_seven_eq_one_or_seven`,
    `nat_gcd_self_six_mul_sub_seven_eq_seven_iff`,
    `nat_seven_dvd_iff_seven_dvd_six_mul_sub_seven`,
    `nat_not_fortynine_dvd_and_six_mul_sub_seven`, `pairwise_coprime_nat`.
- **Strong separation (`cor:separation`)**: `fourFormZ`, `fourFormNat`,
  `strong_separation_int_pairwise`, `strong_separation_int_card`, `strong_separation_int_modEq`,
  `strong_separation_nat_pairwise`, `strong_separation_nat_card`, `strong_separation_nat_modEq`,
  `strong_separation_of_isCompleteFailure`.
- **Primary failure lemma (`lem:primaryfailure`)**: `primary_failure_int`, `primary_failure_nat`.
- **Polynomial reformulation (`prop:poly`)**: `quarticP`, `quarticPEval`, `quarticPEvalNat`,
  `exists_distinct_primes_sq_dvd_of_isCompleteFailure`, `quarticP_expanded`, `quarticP_factored`,
  `quarticP_roots`, `squarefree_quarticP`, `associated_radical_quarticP`, `radical_quarticP`,
  `radical_quarticP_eq`, `discr_quarticP`, `discr_quarticP_eq_pow`,
  `sub_prod_eq_eighteen_mul_quarticPEvalNat`,
  `sub_prod_eq_eighteen_mul_quarticPEvalNat_of_isCompleteFailure`,
  `sub_prod_eq_eighteen_mul_quarticPEval`.
- **Order of $2$ modulo prime squares (`lem:ord`, `rem:wieferich`)**:
  `twenty_le_orderOf_two_zmod_sq`, `orderOf_two_zmod_sq_eq_twenty_iff`,
  `orderOf_two_zmod_twentyfive`, `twentyfive_dvd_sub_two_pow_iff_add_twenty`,
  `nat_twentyfive_dvd_sub_two_pow_iff_add_twenty`.
- **Windowed separation and six-form specialization (`prop:extended`)**:
  `windowed_separation_int`, `windowed_separation_int_pairwise`, `windowed_separation_nat`,
  `windowed_separation_nat_pairwise`, `sixFormZ`, `sixFormNat`,
  `int_sub_thirtytwo_eq_of_eq`, `int_sub_thirtytwo_eq`, `nat_sub_thirtytwo_eq_of_eq`,
  `nat_sub_thirtytwo_eq`, `int_sub_sixtyfour_eq_of_eq`, `int_sub_sixtyfour_eq`,
  `nat_sub_sixtyfour_eq_of_eq`, `nat_sub_sixtyfour_eq`, `int_sq_dvd_sub_sixtyfour_iff_of_eq`,
  `int_sq_dvd_sub_sixtyfour_iff`, `nat_sq_dvd_sub_sixtyfour_iff_of_eq`,
  `sq_dvd_sub_sixtyfour_iff`, `int_squarefree_sub_sixtyfour_iff_of_eq`,
  `int_squarefree_sub_sixtyfour_iff`, `nat_squarefree_sub_sixtyfour_iff_of_eq`,
  `squarefree_sub_sixtyfour_iff`, `six_form_separation_int_pairwise`,
  `six_form_separation_int_card`, `six_form_separation_int_modEq`,
  `six_form_separation_nat_pairwise`, `six_form_separation_nat_card`,
  `six_form_separation_nat_modEq`.

## Source correspondence

- `Harman-Paquin-arXiv.tex`, Section 3:
  `\label{thm:coprime}`, and `\label{prop:extended}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07214

/-! ### 1. Pairwise Coprimality -/

private lemma int_gcd_eq_one_of_bezout {a b u v : ℤ} (h : u * a + v * b = 1) :
    Int.gcd a b = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp ⟨u, v, h⟩

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`, `Int.gcd x (6 * x - 1) = 1`. -/
theorem int_gcd_self_six_mul_sub_one (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd x (6 * x - 1) = 1 :=
  int_gcd_eq_one_of_bezout (u := 6) (v := -1) (by ring)

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`, `Int.gcd x (2 * x - 1) = 1`. -/
theorem int_gcd_self_two_mul_sub_one (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd x (2 * x - 1) = 1 :=
  int_gcd_eq_one_of_bezout (u := 2) (v := -1) (by ring)

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`,
`Int.gcd (6 * x - 1) (2 * x - 1) = 1`. -/
theorem int_gcd_six_mul_sub_one_two_mul_sub_one (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd (6 * x - 1) (2 * x - 1) = 1 :=
  int_gcd_eq_one_of_bezout (u := 6 * k + 1) (v := -18 * k - 4) (by ring)

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`,
`Int.gcd (6 * x - 1) (6 * x - 7) = 1`. -/
theorem int_gcd_six_mul_sub_one_six_mul_sub_seven (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd (6 * x - 1) (6 * x - 7) = 1 :=
  int_gcd_eq_one_of_bezout (u := 6 * k) (v := -6 * k - 1) (by ring)

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`,
`Int.gcd (2 * x - 1) (6 * x - 7) = 1`. -/
theorem int_gcd_two_mul_sub_one_six_mul_sub_seven (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd (2 * x - 1) (6 * x - 7) = 1 :=
  int_gcd_eq_one_of_bezout (u := -9 * k + 1) (v := 3 * k) (by ring)

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`,
`Int.gcd x (6 * x - 7) = Int.gcd x 7`. -/
theorem int_gcd_self_six_mul_sub_seven (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd x (6 * x - 7) = Int.gcd x 7 := by
  intro x
  have h1 : (Int.gcd x (6 * x - 7) : ℤ) ∣ 7 := by
    have hsub : (Int.gcd x (6 * x - 7) : ℤ) ∣ 6 * x - (6 * x - 7) :=
      dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left x (6 * x - 7)) 6)
        (Int.gcd_dvd_right x (6 * x - 7))
    have h7 : 6 * x - (6 * x - 7) = 7 := by ring
    rwa [h7] at hsub
  have h2 : (Int.gcd x 7 : ℤ) ∣ 6 * x - 7 :=
    dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left x 7) 6) (Int.gcd_dvd_right x 7)
  exact Nat.dvd_antisymm (Int.dvd_gcd (Int.gcd_dvd_left x (6 * x - 7)) h1)
    (Int.dvd_gcd (Int.gcd_dvd_left x 7) h2)

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`,
`Int.gcd x (6 * x - 7) = 1 ∨ Int.gcd x (6 * x - 7) = 7`. -/
theorem int_gcd_self_six_mul_sub_seven_eq_one_or_seven (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd x (6 * x - 7) = 1 ∨ Int.gcd x (6 * x - 7) = 7 := by
  intro x
  rw [int_gcd_self_six_mul_sub_seven k]
  exact (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _
    (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right x 7))

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`,
`Int.gcd x (6 * x - 7) = 7 ↔ (7 : ℤ) ∣ x`. -/
theorem int_gcd_self_six_mul_sub_seven_eq_seven_iff (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd x (6 * x - 7) = 7 ↔ (7 : ℤ) ∣ x := by
  intro x
  rw [int_gcd_self_six_mul_sub_seven k]
  constructor
  · intro h
    have hdvd : ((Int.gcd x 7 : ℕ) : ℤ) ∣ x := Int.gcd_dvd_left x 7
    rw [h] at hdvd
    exact hdvd
  · intro hx
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right x 7))
      (Int.dvd_gcd hx (dvd_refl (7 : ℤ)))

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`,
`(7 : ℤ) ∣ x ↔ (7 : ℤ) ∣ 6 * x - 7`. -/
theorem int_seven_dvd_iff_seven_dvd_six_mul_sub_seven (k : ℤ) :
    let x := 6 * k + 1
    (7 : ℤ) ∣ x ↔ (7 : ℤ) ∣ 6 * x - 7 := by
  intro x
  constructor
  · intro hx
    exact dvd_sub (dvd_mul_of_dvd_right hx 6) (dvd_refl (7 : ℤ))
  · intro hsub
    have h6x : (7 : ℤ) ∣ 6 * x := by
      have heq : 6 * x = (6 * x - 7) + 7 := by ring
      rw [heq]
      exact dvd_add hsub (dvd_refl (7 : ℤ))
    have hcop : IsCoprime (7 : ℤ) 6 := ⟨1, -1, by ring⟩
    exact hcop.dvd_of_dvd_mul_left h6x

/-- Over `ℤ`, for any `k : ℤ` and `x = 6 * k + 1`, `49` does not divide both `x` and
`6 * x - 7`. -/
theorem int_not_fortynine_dvd_and_six_mul_sub_seven (k : ℤ) :
    let x := 6 * k + 1
    ¬ ((49 : ℤ) ∣ x ∧ (49 : ℤ) ∣ 6 * x - 7) := by
  intro x ⟨hx, hsub⟩
  have h7 : (49 : ℤ) ∣ 7 := by
    have hsub' : (49 : ℤ) ∣ 6 * x - (6 * x - 7) :=
      dvd_sub (dvd_mul_of_dvd_right hx 6) hsub
    have heq : 6 * x - (6 * x - 7) = 7 := by ring
    rwa [heq] at hsub'
  have hle := Int.le_of_dvd (by norm_num) h7
  omega

/-- Bundled pairwise coprimality theorem over `ℤ` for `x = 6 * k + 1`. -/
theorem pairwise_coprime_int (k : ℤ) :
    let x := 6 * k + 1
    Int.gcd x (6 * x - 1) = 1 ∧ Int.gcd x (2 * x - 1) = 1 ∧
      Int.gcd (6 * x - 1) (2 * x - 1) = 1 ∧ Int.gcd (6 * x - 1) (6 * x - 7) = 1 ∧
      Int.gcd (2 * x - 1) (6 * x - 7) = 1 ∧ Int.gcd x (6 * x - 7) = Int.gcd x 7 ∧
      (Int.gcd x (6 * x - 7) = 1 ∨ Int.gcd x (6 * x - 7) = 7) ∧
      (Int.gcd x (6 * x - 7) = 7 ↔ (7 : ℤ) ∣ x) ∧
      ((7 : ℤ) ∣ x ↔ (7 : ℤ) ∣ 6 * x - 7) ∧
      ¬ ((49 : ℤ) ∣ x ∧ (49 : ℤ) ∣ 6 * x - 7) :=
  ⟨int_gcd_self_six_mul_sub_one k, int_gcd_self_two_mul_sub_one k,
    int_gcd_six_mul_sub_one_two_mul_sub_one k, int_gcd_six_mul_sub_one_six_mul_sub_seven k,
    int_gcd_two_mul_sub_one_six_mul_sub_seven k, int_gcd_self_six_mul_sub_seven k,
    int_gcd_self_six_mul_sub_seven_eq_one_or_seven k,
    int_gcd_self_six_mul_sub_seven_eq_seven_iff k,
    int_seven_dvd_iff_seven_dvd_six_mul_sub_seven k,
    int_not_fortynine_dvd_and_six_mul_sub_seven k⟩

/-- Over `ℕ`, for any `k : ℕ` and `x = 6 * k + 1`, `Nat.gcd x (6 * x - 1) = 1`. -/
theorem nat_gcd_self_six_mul_sub_one (k : ℕ) :
    let x := 6 * k + 1
    Nat.gcd x (6 * x - 1) = 1 := by
  intro x
  rw [← Int.gcd_natCast_natCast x (6 * x - 1), Int.ofNat_sub (by omega : 1 ≤ 6 * x)]
  push_cast
  exact int_gcd_self_six_mul_sub_one (k : ℤ)

/-- Over `ℕ`, for any `k : ℕ` and `x = 6 * k + 1`, `Nat.gcd x (2 * x - 1) = 1`. -/
theorem nat_gcd_self_two_mul_sub_one (k : ℕ) :
    let x := 6 * k + 1
    Nat.gcd x (2 * x - 1) = 1 := by
  intro x
  rw [← Int.gcd_natCast_natCast x (2 * x - 1), Int.ofNat_sub (by omega : 1 ≤ 2 * x)]
  push_cast
  exact int_gcd_self_two_mul_sub_one (k : ℤ)

/-- Over `ℕ`, for any `k : ℕ` and `x = 6 * k + 1`,
`Nat.gcd (6 * x - 1) (2 * x - 1) = 1`. -/
theorem nat_gcd_six_mul_sub_one_two_mul_sub_one (k : ℕ) :
    let x := 6 * k + 1
    Nat.gcd (6 * x - 1) (2 * x - 1) = 1 := by
  intro x
  rw [← Int.gcd_natCast_natCast (6 * x - 1) (2 * x - 1),
    Int.ofNat_sub (by omega : 1 ≤ 6 * x), Int.ofNat_sub (by omega : 1 ≤ 2 * x)]
  push_cast
  exact int_gcd_six_mul_sub_one_two_mul_sub_one (k : ℤ)

/-- Over `ℕ`, for any `1 ≤ k` and `x = 6 * k + 1`,
`Nat.gcd (6 * x - 1) (6 * x - 7) = 1`. -/
theorem nat_gcd_six_mul_sub_one_six_mul_sub_seven {k : ℕ} (hk : 1 ≤ k) :
    let x := 6 * k + 1
    Nat.gcd (6 * x - 1) (6 * x - 7) = 1 := by
  intro x
  rw [← Int.gcd_natCast_natCast (6 * x - 1) (6 * x - 7),
    Int.ofNat_sub (by omega : 1 ≤ 6 * x), Int.ofNat_sub (by omega : 7 ≤ 6 * x)]
  push_cast
  exact int_gcd_six_mul_sub_one_six_mul_sub_seven (k : ℤ)

/-- Over `ℕ`, for any `k : ℕ` and `x = 6 * k + 1`,
`Nat.gcd (2 * x - 1) (6 * x - 7) = 1`. -/
theorem nat_gcd_two_mul_sub_one_six_mul_sub_seven (k : ℕ) :
    let x := 6 * k + 1
    Nat.gcd (2 * x - 1) (6 * x - 7) = 1 := by
  intro x
  rcases eq_or_ne k 0 with rfl | hk0
  · decide
  · rw [← Int.gcd_natCast_natCast (2 * x - 1) (6 * x - 7),
      Int.ofNat_sub (by omega : 1 ≤ 2 * x), Int.ofNat_sub (by omega : 7 ≤ 6 * x)]
    push_cast
    exact int_gcd_two_mul_sub_one_six_mul_sub_seven (k : ℤ)

/-- Over `ℕ`, for any `1 ≤ k` and `x = 6 * k + 1`,
`Nat.gcd x (6 * x - 7) = Nat.gcd x 7`. -/
theorem nat_gcd_self_six_mul_sub_seven {k : ℕ} (hk : 1 ≤ k) :
    let x := 6 * k + 1
    Nat.gcd x (6 * x - 7) = Nat.gcd x 7 := by
  intro x
  rw [← Int.gcd_natCast_natCast x (6 * x - 7), Int.ofNat_sub (by omega : 7 ≤ 6 * x),
    ← Int.gcd_natCast_natCast x 7]
  push_cast
  exact int_gcd_self_six_mul_sub_seven (k : ℤ)

/-- Over `ℕ`, for any `1 ≤ k` and `x = 6 * k + 1`,
`Nat.gcd x (6 * x - 7) = 1 ∨ Nat.gcd x (6 * x - 7) = 7`. -/
theorem nat_gcd_self_six_mul_sub_seven_eq_one_or_seven {k : ℕ} (hk : 1 ≤ k) :
    let x := 6 * k + 1
    Nat.gcd x (6 * x - 7) = 1 ∨ Nat.gcd x (6 * x - 7) = 7 := by
  intro x
  rw [nat_gcd_self_six_mul_sub_seven hk]
  exact (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right x 7)

/-- Over `ℕ`, for any `1 ≤ k` and `x = 6 * k + 1`, `Nat.gcd x (6 * x - 7) = 7 ↔ 7 ∣ x`. -/
theorem nat_gcd_self_six_mul_sub_seven_eq_seven_iff {k : ℕ} (hk : 1 ≤ k) :
    let x := 6 * k + 1
    Nat.gcd x (6 * x - 7) = 7 ↔ 7 ∣ x := by
  intro x
  rw [← Int.gcd_natCast_natCast x (6 * x - 7), Int.ofNat_sub (by omega : 7 ≤ 6 * x),
    ← Int.natCast_dvd_natCast (m := 7) (n := x)]
  push_cast
  exact int_gcd_self_six_mul_sub_seven_eq_seven_iff (k : ℤ)

/-- Over `ℕ`, for any `1 ≤ k` and `x = 6 * k + 1`, `7 ∣ x ↔ 7 ∣ 6 * x - 7`. -/
theorem nat_seven_dvd_iff_seven_dvd_six_mul_sub_seven {k : ℕ} (hk : 1 ≤ k) :
    let x := 6 * k + 1
    7 ∣ x ↔ 7 ∣ 6 * x - 7 := by
  intro x
  rw [← Int.natCast_dvd_natCast (m := 7) (n := x),
    ← Int.natCast_dvd_natCast (m := 7) (n := 6 * x - 7), Int.ofNat_sub (by omega : 7 ≤ 6 * x)]
  push_cast
  exact int_seven_dvd_iff_seven_dvd_six_mul_sub_seven (k : ℤ)

/-- Over `ℕ`, for any `k : ℕ` and `x = 6 * k + 1`, `49` does not divide both `x` and
`6 * x - 7`. -/
theorem nat_not_fortynine_dvd_and_six_mul_sub_seven (k : ℕ) :
    let x := 6 * k + 1
    ¬ (49 ∣ x ∧ 49 ∣ 6 * x - 7) := by
  intro x ⟨hx, hsub⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (by decide : ¬ 49 ∣ 6 * 0 + 1) hx
  · have hxZ : (49 : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr hx
    have hsubZ : (49 : ℤ) ∣ ((6 * x - 7 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hsub
    rw [Int.ofNat_sub (by omega : 7 ≤ 6 * x)] at hsubZ
    push_cast at hxZ hsubZ
    exact int_not_fortynine_dvd_and_six_mul_sub_seven (k : ℤ) ⟨hxZ, hsubZ⟩

/-- Bundled pairwise coprimality theorem over `ℕ` for `1 ≤ k` and `x = 6 * k + 1`. -/
theorem pairwise_coprime_nat {k : ℕ} (hk : 1 ≤ k) :
    let x := 6 * k + 1
    Nat.gcd x (6 * x - 1) = 1 ∧ Nat.gcd x (2 * x - 1) = 1 ∧
      Nat.gcd (6 * x - 1) (2 * x - 1) = 1 ∧ Nat.gcd (6 * x - 1) (6 * x - 7) = 1 ∧
      Nat.gcd (2 * x - 1) (6 * x - 7) = 1 ∧ Nat.gcd x (6 * x - 7) = Nat.gcd x 7 ∧
      (Nat.gcd x (6 * x - 7) = 1 ∨ Nat.gcd x (6 * x - 7) = 7) ∧
      (Nat.gcd x (6 * x - 7) = 7 ↔ 7 ∣ x) ∧ (7 ∣ x ↔ 7 ∣ 6 * x - 7) ∧
      ¬ (49 ∣ x ∧ 49 ∣ 6 * x - 7) :=
  ⟨nat_gcd_self_six_mul_sub_one k, nat_gcd_self_two_mul_sub_one k,
    nat_gcd_six_mul_sub_one_two_mul_sub_one k, nat_gcd_six_mul_sub_one_six_mul_sub_seven hk,
    nat_gcd_two_mul_sub_one_six_mul_sub_seven k, nat_gcd_self_six_mul_sub_seven hk,
    nat_gcd_self_six_mul_sub_seven_eq_one_or_seven hk,
    nat_gcd_self_six_mul_sub_seven_eq_seven_iff hk,
    nat_seven_dvd_iff_seven_dvd_six_mul_sub_seven hk,
    nat_not_fortynine_dvd_and_six_mul_sub_seven k⟩

/-! ### 2. Strong Separation -/

/-- The four integer linear forms `(x, 6x - 1, 2x - 1, 6x - 7)`. -/
def fourFormZ (x : ℤ) : Fin 4 → ℤ :=
  ![x, 6 * x - 1, 2 * x - 1, 6 * x - 7]

/-- Definitional equality for `fourFormZ`. -/
theorem fourFormZ_def (x : ℤ) :
    fourFormZ x = ![x, 6 * x - 1, 2 * x - 1, 6 * x - 7] := rfl

@[simp, grind =] theorem fourFormZ_zero (x : ℤ) : fourFormZ x 0 = x := rfl
@[simp, grind =] theorem fourFormZ_one (x : ℤ) : fourFormZ x 1 = 6 * x - 1 := rfl
@[simp, grind =] theorem fourFormZ_two (x : ℤ) : fourFormZ x 2 = 2 * x - 1 := rfl
@[simp, grind =] theorem fourFormZ_three (x : ℤ) : fourFormZ x 3 = 6 * x - 7 := rfl

/-- The four natural-number linear forms `(x, 6x - 1, 2x - 1, 6x - 7)`. -/
def fourFormNat (x : ℕ) : Fin 4 → ℕ :=
  ![x, 6 * x - 1, 2 * x - 1, 6 * x - 7]

/-- Definitional equality for `fourFormNat`. -/
theorem fourFormNat_def (x : ℕ) :
    fourFormNat x = ![x, 6 * x - 1, 2 * x - 1, 6 * x - 7] := rfl

@[simp, grind =] theorem fourFormNat_zero (x : ℕ) : fourFormNat x 0 = x := rfl
@[simp, grind =] theorem fourFormNat_one (x : ℕ) : fourFormNat x 1 = 6 * x - 1 := rfl
@[simp, grind =] theorem fourFormNat_two (x : ℕ) : fourFormNat x 2 = 2 * x - 1 := rfl
@[simp, grind =] theorem fourFormNat_three (x : ℕ) : fourFormNat x 3 = 6 * x - 7 := rfl

private lemma intCast_fourFormNat {x : ℕ} (hx : 2 ≤ x) (i : Fin 4) :
    ((fourFormNat x i : ℕ) : ℤ) = fourFormZ (x : ℤ) i := by
  fin_cases i
  · simp
  · simp [Int.ofNat_sub (by omega : 1 ≤ 6 * x)]
  · simp [Int.ofNat_sub (by omega : 1 ≤ 2 * x)]
  · simp [Int.ofNat_sub (by omega : 7 ≤ 6 * x)]

private lemma not_prime_sq_dvd_coprime_int {a b : ℤ} {q : ℕ} (hq5 : 5 ≤ q)
    (hgcd : Int.gcd a b = 1) (ha : (q : ℤ) ^ 2 ∣ a) (hb : (q : ℤ) ^ 2 ∣ b) : False := by
  have hqa : (q : ℤ) ∣ a := dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) ha
  have hqb : (q : ℤ) ∣ b := dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hb
  have hqdvd : q ∣ Int.gcd a b := Int.dvd_gcd hqa hqb
  rw [hgcd] at hqdvd
  have hle := Nat.le_of_dvd (by decide) hqdvd
  omega

private lemma not_prime_sq_dvd_self_and_six_sub_seven (k : ℤ) {q : ℕ} (hq : q.Prime)
    (hx : (q : ℤ) ^ 2 ∣ 6 * k + 1) (hsub : (q : ℤ) ^ 2 ∣ 6 * (6 * k + 1) - 7) : False := by
  set x : ℤ := 6 * k + 1
  have hqa : (q : ℤ) ∣ x := dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hx
  have hqb : (q : ℤ) ∣ 6 * x - 7 := dvd_trans (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)) hsub
  have hqdvd : q ∣ Int.gcd x (6 * x - 7) := Int.dvd_gcd hqa hqb
  rw [int_gcd_self_six_mul_sub_seven k] at hqdvd
  have hq7 : q ∣ 7 := dvd_trans hqdvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right x 7))
  have hq_eq : q = 7 := ((by decide : Nat.Prime 7).dvd_iff_eq hq.ne_one).mp hq7 |>.symm
  subst hq_eq
  exact int_not_fortynine_dvd_and_six_mul_sub_seven k ⟨by simpa using hx, by simpa using hsub⟩

/-- Strong separation over `ℤ` (pairwise form): for any `k : ℤ` (`x = 6 * k + 1`), prime
`q ≥ 5`, and distinct indices `i ≠ j`, `(q : ℤ) ^ 2` cannot divide both `fourFormZ x i` and
`fourFormZ x j`. -/
theorem strong_separation_int_pairwise (k : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {i j : Fin 4} (hij : i ≠ j) :
    let x := 6 * k + 1
    ¬ ((q : ℤ) ^ 2 ∣ fourFormZ x i ∧ (q : ℤ) ^ 2 ∣ fourFormZ x j) := by
  intro x ⟨hi, hj⟩
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact not_prime_sq_dvd_coprime_int hq5 (int_gcd_self_six_mul_sub_one k) hi hj
  · exact not_prime_sq_dvd_coprime_int hq5 (int_gcd_self_two_mul_sub_one k) hi hj
  · exact not_prime_sq_dvd_self_and_six_sub_seven k hq hi hj
  · exact not_prime_sq_dvd_coprime_int hq5
      (by rw [Int.gcd_comm]; exact int_gcd_self_six_mul_sub_one k) hi hj
  · exact hij rfl
  · exact not_prime_sq_dvd_coprime_int hq5 (int_gcd_six_mul_sub_one_two_mul_sub_one k) hi hj
  · exact not_prime_sq_dvd_coprime_int hq5 (int_gcd_six_mul_sub_one_six_mul_sub_seven k) hi hj
  · exact not_prime_sq_dvd_coprime_int hq5
      (by rw [Int.gcd_comm]; exact int_gcd_self_two_mul_sub_one k) hi hj
  · exact not_prime_sq_dvd_coprime_int hq5
      (by rw [Int.gcd_comm]; exact int_gcd_six_mul_sub_one_two_mul_sub_one k) hi hj
  · exact hij rfl
  · exact not_prime_sq_dvd_coprime_int hq5 (int_gcd_two_mul_sub_one_six_mul_sub_seven k) hi hj
  · exact not_prime_sq_dvd_self_and_six_sub_seven k hq hj hi
  · exact not_prime_sq_dvd_coprime_int hq5
      (by rw [Int.gcd_comm]; exact int_gcd_six_mul_sub_one_six_mul_sub_seven k) hi hj
  · exact not_prime_sq_dvd_coprime_int hq5
      (by rw [Int.gcd_comm]; exact int_gcd_two_mul_sub_one_six_mul_sub_seven k) hi hj
  · exact hij rfl

/-- Strong separation over `ℤ` (cardinality form): for any `k : ℤ` (`x = 6 * k + 1`) and prime
`q ≥ 5`, `(q : ℤ) ^ 2` divides at most one of the four forms `fourFormZ x i`. -/
theorem strong_separation_int_card (k : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    let x := 6 * k + 1
    (Finset.univ.filter fun i : Fin 4 ↦ (q : ℤ) ^ 2 ∣ fourFormZ x i).card ≤ 1 := by
  intro x
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  by_contra hij
  exact strong_separation_int_pairwise k hq hq5 hij
    ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-- Strong separation over `ℤ` for `p ≡ 7 [ZMOD 36]`. -/
theorem strong_separation_int_modEq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) {q : ℕ} (hq : q.Prime)
    (hq5 : 5 ≤ q) :
    (Finset.univ.filter fun i : Fin 4 ↦ (q : ℤ) ^ 2 ∣ fourFormZ (xCoordZ p) i).card ≤ 1 := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoordZ_36_mul_add_7]
  exact strong_separation_int_card k hq hq5

/-- Strong separation over `ℕ` (pairwise form): for any `1 ≤ k` (`x = 6 * k + 1`), prime
`q ≥ 5`, and distinct indices `i ≠ j`, `q ^ 2` cannot divide both `fourFormNat x i` and
`fourFormNat x j`. -/
theorem strong_separation_nat_pairwise {k : ℕ} (hk : 1 ≤ k) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {i j : Fin 4} (hij : i ≠ j) :
    let x := 6 * k + 1
    ¬ (q ^ 2 ∣ fourFormNat x i ∧ q ^ 2 ∣ fourFormNat x j) := by
  intro x ⟨hi, hj⟩
  have hx2 : 2 ≤ x := by omega
  have hcast : ((x : ℕ) : ℤ) = 6 * (k : ℤ) + 1 := rfl
  have hiZ : (q : ℤ) ^ 2 ∣ fourFormZ (6 * (k : ℤ) + 1) i := by
    rw [← hcast, ← intCast_fourFormNat hx2 i]
    have hd := Int.natCast_dvd_natCast.mpr hi
    push_cast at hd
    exact hd
  have hjZ : (q : ℤ) ^ 2 ∣ fourFormZ (6 * (k : ℤ) + 1) j := by
    rw [← hcast, ← intCast_fourFormNat hx2 j]
    have hd := Int.natCast_dvd_natCast.mpr hj
    push_cast at hd
    exact hd
  exact strong_separation_int_pairwise (k : ℤ) hq hq5 hij ⟨hiZ, hjZ⟩

/-- Strong separation over `ℕ` (cardinality form): for any `1 ≤ k` (`x = 6 * k + 1`) and prime
`q ≥ 5`, `q ^ 2` divides at most one of the four forms `fourFormNat x i`. -/
theorem strong_separation_nat_card {k : ℕ} (hk : 1 ≤ k) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    let x := 6 * k + 1
    (Finset.univ.filter fun i : Fin 4 ↦ q ^ 2 ∣ fourFormNat x i).card ≤ 1 := by
  intro x
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  by_contra hij
  exact strong_separation_nat_pairwise hk hq hq5 hij
    ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-- Strong separation over `ℕ` for `p ≡ 7 [MOD 36]` with `7 < p`. -/
theorem strong_separation_nat_modEq {p : ℕ} (hp : p ≡ 7 [MOD 36]) (hp7 : 7 < p) {q : ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) :
    (Finset.univ.filter fun i : Fin 4 ↦ q ^ 2 ∣ fourFormNat (xCoord p) i).card ≤ 1 := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoord_36_mul_add_7]
  exact strong_separation_nat_card (by omega : 1 ≤ k) hq hq5

/-- Strong separation over `ℕ` for any complete failure `p`. -/
theorem strong_separation_of_isCompleteFailure {p : ℕ} (hp : IsCompleteFailure p) {q : ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) :
    (Finset.univ.filter fun i : Fin 4 ↦ q ^ 2 ∣ fourFormNat (xCoord p) i).card ≤ 1 :=
  strong_separation_nat_modEq hp.modEq (seven_lt_of_isCompleteFailure hp) hq hq5

/-! ### 3. Primary Failure Lemma -/

/-- Primary failure lemma over `ℤ`: for any `k : ℤ` (`x = 6 * k + 1`) and prime `q ≥ 5`, if
`(q : ℤ) ^ 2 ∣ x`, then `(q : ℤ) ^ 2` divides none of `6 * x - 1`, `2 * x - 1`, `6 * x - 7`. -/
theorem primary_failure_int (k : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    let x := 6 * k + 1
    (q : ℤ) ^ 2 ∣ x →
      ¬ (q : ℤ) ^ 2 ∣ 6 * x - 1 ∧ ¬ (q : ℤ) ^ 2 ∣ 2 * x - 1 ∧ ¬ (q : ℤ) ^ 2 ∣ 6 * x - 7 := by
  intro x hx
  exact ⟨fun h1 ↦ strong_separation_int_pairwise k hq hq5 (by decide : (0 : Fin 4) ≠ 1) ⟨hx, h1⟩,
    fun h2 ↦ strong_separation_int_pairwise k hq hq5 (by decide : (0 : Fin 4) ≠ 2) ⟨hx, h2⟩,
    fun h3 ↦ strong_separation_int_pairwise k hq hq5 (by decide : (0 : Fin 4) ≠ 3) ⟨hx, h3⟩⟩

/-- Primary failure lemma over `ℕ`: for any `k : ℕ` (`x = 6 * k + 1`) and prime `q ≥ 5`, if
`q ^ 2 ∣ x`, then `q ^ 2` divides none of `6 * x - 1`, `2 * x - 1`, `6 * x - 7`. -/
theorem primary_failure_nat (k : ℕ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    let x := 6 * k + 1
    q ^ 2 ∣ x →
      ¬ q ^ 2 ∣ 6 * x - 1 ∧ ¬ q ^ 2 ∣ 2 * x - 1 ∧ ¬ q ^ 2 ∣ 6 * x - 7 := by
  intro x hx
  have hle : q ^ 2 ≤ x := Nat.le_of_dvd (by omega) hx
  have h25 : 5 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq5 2
  have hk : 1 ≤ k := by omega
  exact ⟨fun h1 ↦ strong_separation_nat_pairwise hk hq hq5 (by decide : (0 : Fin 4) ≠ 1) ⟨hx, h1⟩,
    fun h2 ↦ strong_separation_nat_pairwise hk hq hq5 (by decide : (0 : Fin 4) ≠ 2) ⟨hx, h2⟩,
    fun h3 ↦ strong_separation_nat_pairwise hk hq hq5 (by decide : (0 : Fin 4) ≠ 3) ⟨hx, h3⟩⟩

/-! ### 4. Polynomial Reformulation -/

/-- The quartic polynomial `P(X) = X * (6 * X - 1) * (2 * X - 1) * (6 * X - 7)` over `ℚ`. -/
noncomputable def quarticP : Polynomial ℚ :=
  Polynomial.X * (6 * Polynomial.X - 1) * (2 * Polynomial.X - 1) * (6 * Polynomial.X - 7)

/-- Definitional equality for `quarticP`. -/
theorem quarticP_def :
    quarticP =
      Polynomial.X * (6 * Polynomial.X - 1) * (2 * Polynomial.X - 1) * (6 * Polynomial.X - 7) :=
  rfl

/-- Integer evaluation `P(x) = x * (6 * x - 1) * (2 * x - 1) * (6 * x - 7)`. -/
def quarticPEval (x : ℤ) : ℤ :=
  x * (6 * x - 1) * (2 * x - 1) * (6 * x - 7)

/-- Definitional equality for `quarticPEval`. -/
theorem quarticPEval_def (x : ℤ) :
    quarticPEval x = x * (6 * x - 1) * (2 * x - 1) * (6 * x - 7) := rfl

/-- Natural-number evaluation `P(x) = x * (6 * x - 1) * (2 * x - 1) * (6 * x - 7)`. -/
def quarticPEvalNat (x : ℕ) : ℕ :=
  x * (6 * x - 1) * (2 * x - 1) * (6 * x - 7)

/-- Definitional equality for `quarticPEvalNat`. -/
theorem quarticPEvalNat_def (x : ℕ) :
    quarticPEvalNat x = x * (6 * x - 1) * (2 * x - 1) * (6 * x - 7) := rfl

/-- Every complete failure `p` produces four distinct primes `q₁, q₂, q₃, q₄ ≥ 5` whose squares
divide `x`, `6 * x - 1`, `2 * x - 1`, and `6 * x - 7` respectively (for `x = xCoord p`), and whose
product square divides `quarticPEvalNat x`. -/
theorem exists_distinct_primes_sq_dvd_of_isCompleteFailure {p : ℕ} (hp : IsCompleteFailure p) :
    let x := xCoord p
    ∃ q₁ q₂ q₃ q₄ : ℕ,
      q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
      5 ≤ q₁ ∧ 5 ≤ q₂ ∧ 5 ≤ q₃ ∧ 5 ≤ q₄ ∧
      q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₁ ≠ q₄ ∧ q₂ ≠ q₃ ∧ q₂ ≠ q₄ ∧ q₃ ≠ q₄ ∧
      q₁ ^ 2 ∣ x ∧ q₂ ^ 2 ∣ 6 * x - 1 ∧ q₃ ^ 2 ∣ 2 * x - 1 ∧ q₄ ^ 2 ∣ 6 * x - 7 ∧
      (q₁ * q₂ * q₃ * q₄) ^ 2 ∣ quarticPEvalNat x := by
  intro x
  have hp36 : p ≡ 7 [MOD 36] := hp.modEq
  have hp43 : 43 ≤ p := forty_three_le_of_isCompleteFailure hp
  obtain ⟨hf0, hf1, hf2, hf3⟩ := (isCompleteFailure_iff_forms hp.prime hp36).mp hp
  obtain ⟨q₁, hq₁, hd₁⟩ := not_squarefree_iff_exists_prime_sq_dvd.mp hf0
  obtain ⟨q₂, hq₂, hd₂⟩ := not_squarefree_iff_exists_prime_sq_dvd.mp hf1
  obtain ⟨q₃, hq₃, hd₃⟩ := not_squarefree_iff_exists_prime_sq_dvd.mp hf2
  obtain ⟨q₄, hq₄, hd₄⟩ := not_squarefree_iff_exists_prime_sq_dvd.mp hf3
  have hq₁_5 : 5 ≤ q₁ := five_le_prime_of_sq_dvd_nat_sub_two_pow (a := 0) hp36
    (lt_of_lt_of_le (by decide) hp43) (by decide) hq₁
    (by rw [pow_zero, nat_sub_one_eq hp36]; exact dvd_mul_of_dvd_right hd₁ 6)
  have hq₂_5 : 5 ≤ q₂ := five_le_prime_of_sq_dvd_nat_sub_two_pow (a := 1) hp36
    (lt_of_lt_of_le (by decide) hp43) (by decide) hq₂
    (by rw [pow_one, nat_sub_two_eq hp36]; exact hd₂)
  have hdvd3 : q₃ ^ 2 ∣ p - 2 ^ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, nat_sub_four_eq hp36]
    exact dvd_mul_of_dvd_right hd₃ 3
  have hq₃_5 : 5 ≤ q₃ := five_le_prime_of_sq_dvd_nat_sub_two_pow (a := 2) hp36
    (lt_of_lt_of_le (by decide) hp43) (by decide) hq₃ hdvd3
  have hq₄_5 : 5 ≤ q₄ := five_le_prime_of_sq_dvd_nat_sub_two_pow (a := 3) hp36
    (lt_of_lt_of_le (by decide) hp43) (by decide) hq₄
    (by rw [show (2 : ℕ) ^ 3 = 8 by norm_num, nat_sub_eight_eq hp36]; exact hd₄)
  obtain ⟨k, hpk⟩ := exists_eq_36_mul_add_7_of_modEq hp36
  have hk : 1 ≤ k := by omega
  have hx_eq : x = 6 * k + 1 := by
    change xCoord p = 6 * k + 1
    rw [hpk, xCoord_36_mul_add_7]
  have hsep : ∀ {q : ℕ}, q.Prime → 5 ≤ q → ∀ {i j : Fin 4}, i ≠ j →
      ¬ (q ^ 2 ∣ fourFormNat x i ∧ q ^ 2 ∣ fourFormNat x j) := by
    intro q hq hq5 i j hij
    rw [hx_eq]
    exact strong_separation_nat_pairwise hk hq hq5 hij
  refine ⟨q₁, q₂, q₃, q₄, hq₁, hq₂, hq₃, hq₄, hq₁_5, hq₂_5, hq₃_5, hq₄_5,
    fun h ↦ hsep hq₁ hq₁_5 (by decide : (0 : Fin 4) ≠ 1) ⟨hd₁, h ▸ hd₂⟩,
    fun h ↦ hsep hq₁ hq₁_5 (by decide : (0 : Fin 4) ≠ 2) ⟨hd₁, h ▸ hd₃⟩,
    fun h ↦ hsep hq₁ hq₁_5 (by decide : (0 : Fin 4) ≠ 3) ⟨hd₁, h ▸ hd₄⟩,
    fun h ↦ hsep hq₂ hq₂_5 (by decide : (1 : Fin 4) ≠ 2) ⟨hd₂, h ▸ hd₃⟩,
    fun h ↦ hsep hq₂ hq₂_5 (by decide : (1 : Fin 4) ≠ 3) ⟨hd₂, h ▸ hd₄⟩,
    fun h ↦ hsep hq₃ hq₃_5 (by decide : (2 : Fin 4) ≠ 3) ⟨hd₃, h ▸ hd₄⟩,
    hd₁, hd₂, hd₃, hd₄, ?_⟩
  rw [quarticPEvalNat_def]
  have hsq : (q₁ * q₂ * q₃ * q₄) ^ 2 = q₁ ^ 2 * q₂ ^ 2 * q₃ ^ 2 * q₄ ^ 2 := by ring
  rw [hsq]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hd₁ hd₂) hd₃) hd₄

/-- Expanded form `72 * X ^ 4 - 132 * X ^ 3 + 62 * X ^ 2 - 7 * X` of `quarticP`. -/
theorem quarticP_expanded :
    quarticP =
      72 * Polynomial.X ^ 4 - 132 * Polynomial.X ^ 3 +
        62 * Polynomial.X ^ 2 - 7 * Polynomial.X := by
  rw [quarticP_def]
  ring

private lemma linear_factor_eq (a b : ℚ) (ha : a ≠ 0) :
    Polynomial.C a * Polynomial.X - Polynomial.C b =
      Polynomial.C a * (Polynomial.X - Polynomial.C (b / a)) := by
  rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ ha]

/-- Factored form `72 * (X - 0) * (X - 1/6) * (X - 1/2) * (X - 7/6)` of `quarticP`. -/
theorem quarticP_factored :
    quarticP =
      Polynomial.C 72 * (Polynomial.X - Polynomial.C 0) *
        (Polynomial.X - Polynomial.C (1 / 6)) *
        (Polynomial.X - Polynomial.C (1 / 2)) *
        (Polynomial.X - Polynomial.C (7 / 6)) := by
  have h1 : (6 * Polynomial.X - 1 : Polynomial ℚ) =
      Polynomial.C 6 * (Polynomial.X - Polynomial.C (1 / 6)) := by
    simpa only [map_ofNat, map_one] using linear_factor_eq 6 1 (by norm_num)
  have h2 : (2 * Polynomial.X - 1 : Polynomial ℚ) =
      Polynomial.C 2 * (Polynomial.X - Polynomial.C (1 / 2)) := by
    simpa only [map_ofNat, map_one] using linear_factor_eq 2 1 (by norm_num)
  have h3 : (6 * Polynomial.X - 7 : Polynomial ℚ) =
      Polynomial.C 6 * (Polynomial.X - Polynomial.C (7 / 6)) := by
    simpa only [map_ofNat] using linear_factor_eq 6 7 (by norm_num)
  have h72 : Polynomial.C (6 : ℚ) * Polynomial.C 2 * Polynomial.C 6 = Polynomial.C 72 := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    norm_num
  rw [quarticP_def, h1, h2, h3, Polynomial.C_0, sub_zero, ← h72]
  ring

/-- The multiset of rational roots of `quarticP` is `{0, 1 / 6, 1 / 2, 7 / 6}`. -/
theorem quarticP_roots :
    quarticP.roots = {0, 1 / 6, 1 / 2, 7 / 6} := by
  rw [quarticP_factored]
  have h72 : (72 : ℚ) ≠ 0 := by norm_num
  have h0 : Polynomial.X - Polynomial.C (0 : ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero 0
  have h1 : Polynomial.X - Polynomial.C (1 / 6 : ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero (1 / 6)
  have h2 : Polynomial.X - Polynomial.C (1 / 2 : ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero (1 / 2)
  have h3 : Polynomial.X - Polynomial.C (7 / 6 : ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero (7 / 6)
  have hc0 : Polynomial.C (72 : ℚ) * (Polynomial.X - Polynomial.C 0) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr h72) h0
  have hc01 : Polynomial.C (72 : ℚ) * (Polynomial.X - Polynomial.C 0) *
      (Polynomial.X - Polynomial.C (1 / 6)) ≠ 0 := mul_ne_zero hc0 h1
  have hc012 : Polynomial.C (72 : ℚ) * (Polynomial.X - Polynomial.C 0) *
      (Polynomial.X - Polynomial.C (1 / 6)) *
      (Polynomial.X - Polynomial.C (1 / 2)) ≠ 0 := mul_ne_zero hc01 h2
  rw [Polynomial.roots_mul (mul_ne_zero hc012 h3),
    Polynomial.roots_mul (mul_ne_zero hc01 h2),
    Polynomial.roots_mul (mul_ne_zero hc0 h1),
    Polynomial.roots_C_mul _ h72,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma isRelPrime_X_sub_C_of_ne {a b : ℚ} (hab : a ≠ b) :
    IsRelPrime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine IsCoprime.isRelPrime ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have h1 : Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
      -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b) =
      Polynomial.C ((b - a)⁻¹ * (b - a)) := by
    rw [Polynomial.C_mul, Polynomial.C_sub]
    ring
  rw [h1, inv_mul_cancel₀ hba, Polynomial.C_1]

/-- `quarticP` is squarefree in `ℚ[X]`. -/
theorem squarefree_quarticP : Squarefree quarticP := by
  rw [quarticP_factored]
  have hu : IsUnit (Polynomial.C (72 : ℚ)) :=
    Polynomial.isUnit_C.mpr (by norm_num : IsUnit (72 : ℚ))
  have hs0 : Squarefree (Polynomial.X - Polynomial.C (0 : ℚ)) :=
    (Polynomial.irreducible_X_sub_C 0).squarefree
  have hs1 : Squarefree (Polynomial.X - Polynomial.C (1 / 6 : ℚ)) :=
    (Polynomial.irreducible_X_sub_C (1 / 6)).squarefree
  have hs2 : Squarefree (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) :=
    (Polynomial.irreducible_X_sub_C (1 / 2)).squarefree
  have hs3 : Squarefree (Polynomial.X - Polynomial.C (7 / 6 : ℚ)) :=
    (Polynomial.irreducible_X_sub_C (7 / 6)).squarefree
  have hs01 : Squarefree ((Polynomial.X - Polynomial.C (0 : ℚ)) *
      (Polynomial.X - Polynomial.C (1 / 6 : ℚ))) :=
    squarefree_mul_iff.mpr ⟨isRelPrime_X_sub_C_of_ne (by norm_num), hs0, hs1⟩
  have hs012 : Squarefree ((Polynomial.X - Polynomial.C (0 : ℚ)) *
      (Polynomial.X - Polynomial.C (1 / 6 : ℚ)) *
      (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) :=
    squarefree_mul_iff.mpr ⟨IsRelPrime.mul_left (isRelPrime_X_sub_C_of_ne (by norm_num))
      (isRelPrime_X_sub_C_of_ne (by norm_num)), hs01, hs2⟩
  have hs0123 : Squarefree ((Polynomial.X - Polynomial.C (0 : ℚ)) *
      (Polynomial.X - Polynomial.C (1 / 6 : ℚ)) *
      (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) *
      (Polynomial.X - Polynomial.C (7 / 6 : ℚ))) :=
    squarefree_mul_iff.mpr ⟨IsRelPrime.mul_left (IsRelPrime.mul_left
      (isRelPrime_X_sub_C_of_ne (by norm_num)) (isRelPrime_X_sub_C_of_ne (by norm_num)))
      (isRelPrime_X_sub_C_of_ne (by norm_num)), hs012, hs3⟩
  have hassoc : Polynomial.C (72 : ℚ) * (Polynomial.X - Polynomial.C 0) *
      (Polynomial.X - Polynomial.C (1 / 6)) * (Polynomial.X - Polynomial.C (1 / 2)) *
      (Polynomial.X - Polynomial.C (7 / 6)) =
      Polynomial.C (72 : ℚ) * ((Polynomial.X - Polynomial.C 0) *
      (Polynomial.X - Polynomial.C (1 / 6)) * (Polynomial.X - Polynomial.C (1 / 2)) *
      (Polynomial.X - Polynomial.C (7 / 6))) := by
    ring
  rw [hassoc]
  exact squarefree_mul_iff.mpr ⟨hu.isRelPrime_left, hu.squarefree, hs0123⟩

/-- `quarticP` is associated to its polynomial radical `UniqueFactorizationMonoid.radical quarticP`
(`def:squarefree`, `prop:poly`). -/
theorem associated_radical_quarticP :
    Associated (UniqueFactorizationMonoid.radical quarticP) quarticP :=
  associated_radical_iff_squarefree.mpr squarefree_quarticP

/-- The polynomial radical of `quarticP` equals its monic normalization `normalize quarticP`. -/
theorem radical_quarticP :
    UniqueFactorizationMonoid.radical quarticP = normalize quarticP :=
  (polynomial_radical_eq_normalize_iff_squarefree squarefree_quarticP.ne_zero).mpr
    squarefree_quarticP

/-- Explicit factored form of `UniqueFactorizationMonoid.radical quarticP` in `ℚ[X]`. -/
theorem radical_quarticP_eq :
    UniqueFactorizationMonoid.radical quarticP =
      Polynomial.X * (Polynomial.X - Polynomial.C (1 / 6)) *
        (Polynomial.X - Polynomial.C (1 / 2)) * (Polynomial.X - Polynomial.C (7 / 6)) := by
  let monicP : Polynomial ℚ :=
    Polynomial.X * (Polynomial.X - Polynomial.C (1 / 6)) *
      (Polynomial.X - Polynomial.C (1 / 2)) * (Polynomial.X - Polynomial.C (7 / 6))
  have hm0 : (Polynomial.X : Polynomial ℚ).Monic := Polynomial.monic_X
  have hm1 : (Polynomial.X - Polynomial.C (1 / 6 : ℚ)).Monic := Polynomial.monic_X_sub_C _
  have hm2 : (Polynomial.X - Polynomial.C (1 / 2 : ℚ)).Monic := Polynomial.monic_X_sub_C _
  have hm3 : (Polynomial.X - Polynomial.C (7 / 6 : ℚ)).Monic := Polynomial.monic_X_sub_C _
  have hmonic : monicP.Monic := ((hm0.mul hm1).mul hm2).mul hm3
  have hmul : quarticP = Polynomial.C 72 * monicP := by
    rw [quarticP_factored]
    simp only [monicP, Polynomial.C_0, sub_zero]
    ring
  have hu : IsUnit (Polynomial.C (72 : ℚ)) :=
    Polynomial.isUnit_C.mpr (by norm_num : IsUnit (72 : ℚ))
  have hassoc : Associated quarticP monicP := by
    refine ⟨hu.unit⁻¹, ?_⟩
    rw [hmul, mul_comm (Polynomial.C 72) monicP, mul_assoc]
    conv_lhs => rhs; lhs; rw [← hu.unit_spec]
    rw [Units.mul_inv, mul_one]
  exact Polynomial.eq_of_monic_of_associated (monic_polynomial_radical quarticP) hmonic
    (associated_radical_quarticP.trans hassoc)

private lemma leadingCoeff_quarticP : quarticP.leadingCoeff = 72 := by
  rw [quarticP_factored]
  simp only [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (Polynomial.monic_X_sub_C _).leadingCoeff]
  norm_num

private lemma natDegree_quarticP : quarticP.natDegree = 4 := by
  rw [quarticP_factored]
  have hm0 : (Polynomial.X - Polynomial.C (0 : ℚ)).Monic := Polynomial.monic_X_sub_C 0
  have hm1 : (Polynomial.X - Polynomial.C (1 / 6 : ℚ)).Monic := Polynomial.monic_X_sub_C (1 / 6)
  have hm2 : (Polynomial.X - Polynomial.C (1 / 2 : ℚ)).Monic := Polynomial.monic_X_sub_C (1 / 2)
  have hm3 : (Polynomial.X - Polynomial.C (7 / 6 : ℚ)).Monic := Polynomial.monic_X_sub_C (7 / 6)
  have hm012 : ((Polynomial.X - Polynomial.C (0 : ℚ)) * (Polynomial.X - Polynomial.C (1 / 6 : ℚ)) *
      (Polynomial.X - Polynomial.C (1 / 2 : ℚ))).Monic := (hm0.mul hm1).mul hm2
  have hassoc : Polynomial.C (72 : ℚ) * (Polynomial.X - Polynomial.C 0) *
      (Polynomial.X - Polynomial.C (1 / 6)) * (Polynomial.X - Polynomial.C (1 / 2)) *
      (Polynomial.X - Polynomial.C (7 / 6)) =
      Polynomial.C (72 : ℚ) * ((Polynomial.X - Polynomial.C 0) *
      (Polynomial.X - Polynomial.C (1 / 6)) * (Polynomial.X - Polynomial.C (1 / 2)) *
      (Polynomial.X - Polynomial.C (7 / 6))) := by
    ring
  rw [hassoc, Polynomial.natDegree_mul' (by simp), hm012.natDegree_mul hm3,
    (hm0.mul hm1).natDegree_mul hm2, hm0.natDegree_mul hm1]
  simp

private lemma derivative_quarticP :
    Polynomial.derivative quarticP =
      288 * Polynomial.X ^ 3 - 396 * Polynomial.X ^ 2 + 124 * Polynomial.X - 7 := by
  rw [quarticP_expanded]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, mul_one]
  norm_num
  simp only [map_ofNat]
  ring

private lemma natDegree_derivative_quarticP_le :
    (Polynomial.derivative quarticP).natDegree ≤ 3 := by
  rw [derivative_quarticP]
  have h1 : (288 * Polynomial.X ^ 3 : Polynomial ℚ).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (396 * Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have h3 : (124 * Polynomial.X : Polynomial ℚ).natDegree ≤ 3 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have h4 : (7 : Polynomial ℚ).natDegree ≤ 3 := by simp
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) h3)) h4)

private lemma resultant_deriv_X_sub_C (r : ℚ) :
    (Polynomial.derivative quarticP).resultant (Polynomial.X - Polynomial.C r) 3 1 =
      -(288 * r ^ 3 - 396 * r ^ 2 + 124 * r - 7) := by
  have h := Polynomial.resultant_X_sub_C_pow_right
    (Polynomial.derivative quarticP) r 3 1 natDegree_derivative_quarticP_le
  rw [pow_one] at h
  rw [h, derivative_quarticP]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- The discriminant of `quarticP` equals `65028096`. -/
theorem discr_quarticP : quarticP.discr = 65028096 := by
  have hdeg : quarticP.natDegree = 4 := natDegree_quarticP
  have hpos : 0 < quarticP.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hderiv := Polynomial.resultant_deriv hpos
  rw [hdeg, leadingCoeff_quarticP] at hderiv
  norm_num at hderiv
  let dP := Polynomial.derivative quarticP
  have hdP : dP.natDegree ≤ 3 := natDegree_derivative_quarticP_le
  have hcomm : quarticP.resultant dP 4 3 = dP.resultant quarticP 3 4 := by
    rw [Polynomial.resultant_comm]
    norm_num
  let L0 : Polynomial ℚ := Polynomial.X - Polynomial.C 0
  let L1 : Polynomial ℚ := Polynomial.X - Polynomial.C (1 / 6)
  let L2 : Polynomial ℚ := Polynomial.X - Polynomial.C (1 / 2)
  let L3 : Polynomial ℚ := Polynomial.X - Polynomial.C (7 / 6)
  have hL0 : L0.natDegree = 1 := Polynomial.natDegree_X_sub_C 0
  have hL1 : L1.natDegree = 1 := Polynomial.natDegree_X_sub_C (1 / 6)
  have hL2 : L2.natDegree = 1 := Polynomial.natDegree_X_sub_C (1 / 2)
  have hL3 : L3.natDegree = 1 := Polynomial.natDegree_X_sub_C (7 / 6)
  have hL01 : (L0 * L1).natDegree = 2 := by
    rw [(Polynomial.monic_X_sub_C 0).natDegree_mul (Polynomial.monic_X_sub_C (1 / 6)), hL0, hL1]
  have hL23 : (L2 * L3).natDegree = 2 := by
    rw [(Polynomial.monic_X_sub_C (1 / 2)).natDegree_mul (Polynomial.monic_X_sub_C (7 / 6)),
      hL2, hL3]
  have hP : quarticP = Polynomial.C 72 * ((L0 * L1) * (L2 * L3)) := by
    rw [quarticP_factored]
    dsimp only [L0, L1, L2, L3]
    ring
  have hr0 : dP.resultant L0 3 1 = 7 := by
    dsimp only [dP, L0]; rw [resultant_deriv_X_sub_C]; norm_num
  have hr1 : dP.resultant L1 3 1 = -4 := by
    dsimp only [dP, L1]; rw [resultant_deriv_X_sub_C]; norm_num
  have hr2 : dP.resultant L2 3 1 = 8 := by
    dsimp only [dP, L2]; rw [resultant_deriv_X_sub_C]; norm_num
  have hr3 : dP.resultant L3 3 1 = -56 := by
    dsimp only [dP, L3]; rw [resultant_deriv_X_sub_C]; norm_num
  have hres : dP.resultant quarticP 3 4 = 72 ^ 3 * (7 * -4 * 8 * -56) := by
    rw [hP, Polynomial.resultant_C_mul_right]
    have h4 : (4 : ℕ) = (L0 * L1).natDegree + (L2 * L3).natDegree := by rw [hL01, hL23]
    rw [h4, Polynomial.resultant_mul_right dP (L0 * L1) (L2 * L3) 3 hdP]
    have hm01 := Polynomial.resultant_mul_right dP L0 L1 3 hdP
    have hm23 := Polynomial.resultant_mul_right dP L2 L3 3 hdP
    rw [hL0, hL1] at hm01
    rw [hL2, hL3] at hm23
    rw [hL01, show (2 : ℕ) = 1 + 1 from rfl, hm01, hL23, show (2 : ℕ) = 1 + 1 from rfl, hm23,
      hr0, hr1, hr2, hr3]
    ring
  have htot : 72 * quarticP.discr = 72 ^ 3 * (7 * -4 * 8 * -56) := by
    rw [← hderiv]
    change quarticP.resultant dP 4 3 = _
    rw [hcomm, hres]
  linarith

/-- Prime-power factorization `2 ^ 14 * 3 ^ 4 * 7 ^ 2` of `quarticP.discr`. -/
theorem discr_quarticP_eq_pow :
    quarticP.discr = 2 ^ 14 * 3 ^ 4 * 7 ^ 2 := by
  rw [discr_quarticP]
  norm_num

/-- Remainder product identity `(p - 1) * (p - 2) * (p - 4) * (p - 8) = 18 * P(x)` over `ℕ` for
`p ≡ 7 [MOD 36]` with `7 < p`. -/
theorem sub_prod_eq_eighteen_mul_quarticPEvalNat {p : ℕ} (hp : p ≡ 7 [MOD 36]) (_hp7 : 7 < p) :
    (p - 1) * (p - 2) * (p - 4) * (p - 8) = 18 * quarticPEvalNat (xCoord p) := by
  rw [nat_sub_one_eq hp, nat_sub_two_eq hp, nat_sub_four_eq hp, nat_sub_eight_eq hp,
    quarticPEvalNat_def]
  ring

/-- Remainder product identity `(p - 1) * (p - 2) * (p - 4) * (p - 8) = 18 * P(x)` over `ℕ` for
any complete failure `p`. -/
theorem sub_prod_eq_eighteen_mul_quarticPEvalNat_of_isCompleteFailure {p : ℕ}
    (hp : IsCompleteFailure p) :
    (p - 1) * (p - 2) * (p - 4) * (p - 8) = 18 * quarticPEvalNat (xCoord p) :=
  sub_prod_eq_eighteen_mul_quarticPEvalNat hp.modEq (seven_lt_of_isCompleteFailure hp)

/-- Remainder product identity `(p - 1) * (p - 2) * (p - 4) * (p - 8) = 18 * P(x)` over `ℤ` for
`p ≡ 7 [ZMOD 36]`. -/
theorem sub_prod_eq_eighteen_mul_quarticPEval {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    (p - 1) * (p - 2) * (p - 4) * (p - 8) = 18 * quarticPEval (xCoordZ p) := by
  rw [int_sub_one_eq hp, int_sub_two_eq hp, int_sub_four_eq hp, int_sub_eight_eq hp,
    quarticPEval_def]
  ring

/-! ### 5. Order of 2 Modulo Prime Squares -/

private lemma two_pow_eq_one_zmod_iff_dvd {n m : ℕ} (_hm : 1 ≤ m) :
    (2 : ZMod n) ^ m = 1 ↔ n ∣ 2 ^ m - 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hcast : ((2 ^ m - 1 : ℕ) : ZMod n) = (2 : ZMod n) ^ m - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← ZMod.natCast_eq_zero_iff (2 ^ m - 1) n, hcast, sub_eq_zero]

private lemma orderOf_two_zmod_sq_pos {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    0 < orderOf (2 : ZMod (q ^ 2)) := by
  have h2 : ¬ q ∣ 2 := fun h ↦ by
    have hle := Nat.le_of_dvd (by decide) h
    omega
  have hcop : Nat.Coprime 2 (q ^ 2) := (hq.coprime_iff_not_dvd.mpr h2).symm.pow_right 2
  have hpos_q2 : 0 < q ^ 2 := by positivity
  let _inst : NeZero (q ^ 2) := ⟨hpos_q2.ne'⟩
  let u : (ZMod (q ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod (q ^ 2)) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  have hpow : (2 : ZMod (q ^ 2)) ^ Fintype.card (ZMod (q ^ 2))ˣ = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, hpow⟩).orderOf_pos

private def noSqDvdTree (n lo : ℕ) : ℕ → Bool
  | 0 => !(lo ^ 2 ∣ n)
  | d + 1 => noSqDvdTree n lo d && noSqDvdTree n (lo + 2 ^ d) d

private lemma not_sq_dvd_of_noSqDvdTree {n lo d q : ℕ}
    (h : noSqDvdTree n lo d = true) (hlo : lo ≤ q) (hhi : q < lo + 2 ^ d) :
    ¬ q ^ 2 ∣ n := by
  induction d generalizing lo with
  | zero =>
    have hq : q = lo := by omega
    subst hq
    simpa [noSqDvdTree] using h
  | succ d ih =>
    simp only [noSqDvdTree, Bool.and_eq_true] at h
    rcases lt_or_ge q (lo + 2 ^ d) with hlt | hge
    · exact ih h.1 hlo hlt
    · exact ih h.2 hge (by rw [pow_succ'] at hhi; omega)

private def noSqDvdWindow : ℕ → Bool
  | 0 => true
  | m + 1 => noSqDvdTree (2 ^ (m + 1) - 1) 5 10 && noSqDvdWindow m

private lemma noSqDvdWindow_down {m d : ℕ} (h : noSqDvdWindow (m + d) = true) :
    noSqDvdWindow m = true := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [← add_assoc, noSqDvdWindow, Bool.and_eq_true] at h
    exact ih h.2

private lemma no_prime_five_le_sq_dvd_two_pow_sub_one {m q : ℕ} (hm1 : 1 ≤ m) (hm19 : m ≤ 19)
    (hq5 : 5 ≤ q) (hdvd : q ^ 2 ∣ 2 ^ m - 1) : False := by
  have hpos : 0 < 2 ^ m - 1 := by
    have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    omega
  have hle_pow : q ^ 2 ≤ 2 ^ m - 1 := Nat.le_of_dvd hpos hdvd
  have hpow_le : 2 ^ m - 1 ≤ 2 ^ 19 - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hm19) 1
  have hq1029 : q < 5 + 2 ^ 10 := by
    by_contra hge
    have h1 : 5 + 2 ^ 10 ≤ q := by omega
    have h2 : (5 + 2 ^ 10) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm19
  have hwin19 : noSqDvdWindow 19 = true := by decide
  rw [hd] at hwin19
  have hwinm : noSqDvdWindow m = true := noSqDvdWindow_down hwin19
  rcases m with _ | m'
  · omega
  · rw [noSqDvdWindow, Bool.and_eq_true] at hwinm
    exact not_sq_dvd_of_noSqDvdTree hwinm.1 hq5 hq1029 hdvd

/-- For every prime `q ≥ 5`, the multiplicative order of `2` modulo `q ^ 2` is at least `20`. -/
theorem twenty_le_orderOf_two_zmod_sq {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    20 ≤ orderOf (2 : ZMod (q ^ 2)) := by
  by_contra hlt
  have hpos : 0 < orderOf (2 : ZMod (q ^ 2)) := orderOf_two_zmod_sq_pos hq hq5
  have hm19 : orderOf (2 : ZMod (q ^ 2)) ≤ 19 := by omega
  have hpow : (2 : ZMod (q ^ 2)) ^ orderOf (2 : ZMod (q ^ 2)) = 1 := pow_orderOf_eq_one 2
  rw [two_pow_eq_one_zmod_iff_dvd hpos] at hpow
  exact no_prime_five_le_sq_dvd_two_pow_sub_one hpos hm19 hq5 hpow

/-- The multiplicative order of `2` modulo `25` equals `20`. -/
theorem orderOf_two_zmod_twentyfive : orderOf (2 : ZMod 25) = 20 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm20 hm0 ↦ ?_⟩
  interval_cases m <;> decide

/-- For a prime `q ≥ 5`, `orderOf (2 : ZMod (q ^ 2)) = 20` if and only if `q = 5`. -/
theorem orderOf_two_zmod_sq_eq_twenty_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    orderOf (2 : ZMod (q ^ 2)) = 20 ↔ q = 5 := by
  constructor
  · intro hord
    by_contra hq5'
    have hgt5 : 6 ≤ q := by omega
    have hpow : (2 : ZMod (q ^ 2)) ^ 20 = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one 2
    rw [two_pow_eq_one_zmod_iff_dvd (by decide)] at hpow
    have hdecomp : 2 ^ 20 - 1 = 25 * 41943 := by norm_num
    rw [hdecomp] at hpow
    have hcop5 : Nat.Coprime q 5 := hq.coprime_iff_not_dvd.mpr fun h ↦ by
      have hle := Nat.le_of_dvd (by decide) h
      omega
    have hcop25 : Nat.Coprime (q ^ 2) 25 := by simpa using hcop5.pow 2 2
    have hdvd41943 : q ^ 2 ∣ 41943 := hcop25.dvd_of_dvd_mul_left hpow
    have hle41943 : q ^ 2 ≤ 41943 := Nat.le_of_dvd (by decide) hdvd41943
    have hq262 : q < 6 + 2 ^ 8 := by
      by_contra hge
      have h1 : 6 + 2 ^ 8 ≤ q := by omega
      have h2 : (6 + 2 ^ 8) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    have htree : noSqDvdTree 41943 6 8 = true := by decide
    exact not_sq_dvd_of_noSqDvdTree htree hgt5 hq262 hdvd41943
  · rintro rfl
    simpa using orderOf_two_zmod_twentyfive

/-- Wieferich-type periodicity at modulus `25` over `ℤ`:
`(25 : ℤ) ∣ p - 2 ^ a ↔ (25 : ℤ) ∣ p - 2 ^ (a + 20)`. -/
theorem twentyfive_dvd_sub_two_pow_iff_add_twenty (p : ℤ) (a : ℕ) :
    (25 : ℤ) ∣ p - (2 : ℤ) ^ a ↔ (25 : ℤ) ∣ p - (2 : ℤ) ^ (a + 20) := by
  have hdiff : p - (2 : ℤ) ^ (a + 20) = (p - (2 : ℤ) ^ a) - (2 : ℤ) ^ a * ((2 : ℤ) ^ 20 - 1) := by
    rw [pow_add]
    ring
  have h25 : (25 : ℤ) ∣ (2 : ℤ) ^ a * ((2 : ℤ) ^ 20 - 1) := by
    refine dvd_mul_of_dvd_right ?_ ((2 : ℤ) ^ a)
    norm_num
  rw [hdiff]
  exact (dvd_sub_left h25).symm

/-- Wieferich-type periodicity at modulus `25` over `ℕ` when `2 ^ (a + 20) ≤ p`. -/
theorem nat_twentyfive_dvd_sub_two_pow_iff_add_twenty {p a : ℕ} (ha : 2 ^ (a + 20) ≤ p) :
    25 ∣ p - 2 ^ a ↔ 25 ∣ p - 2 ^ (a + 20) := by
  have ha1 : 2 ^ a ≤ p := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) ha
  have h1 : (25 ∣ p - 2 ^ a) ↔ ((25 : ℤ) ∣ (p : ℤ) - (2 : ℤ) ^ a) := by
    rw [← Int.natCast_dvd_natCast (m := 25) (n := p - 2 ^ a), Int.ofNat_sub ha1]
    push_cast
    rfl
  have h2 : (25 ∣ p - 2 ^ (a + 20)) ↔ ((25 : ℤ) ∣ (p : ℤ) - (2 : ℤ) ^ (a + 20)) := by
    rw [← Int.natCast_dvd_natCast (m := 25) (n := p - 2 ^ (a + 20)), Int.ofNat_sub ha]
    push_cast
    rfl
  exact h1.trans ((twentyfive_dvd_sub_two_pow_iff_add_twenty (p : ℤ) a).trans h2.symm)

/-! ### 6. Windowed Separation and Six-Form Specialization -/

/-- Pairwise windowed separation over `ℤ`: for `p ≡ 7 [ZMOD 36]`, admissible exponents `a < b`
with `b - a ≤ 19`, and prime `q ≥ 5`, `(q : ℤ) ^ 2` cannot divide both `p - 2 ^ a` and
`p - 2 ^ b`. -/
theorem windowed_separation_int_pairwise {p : ℤ} (_hp : p ≡ 7 [ZMOD 36])
    {a b : ℕ} (_ha : IsAdmissibleExponent a) (_hb : IsAdmissibleExponent b)
    (hab : a < b) (hba : b - a ≤ 19)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ¬ ((q : ℤ) ^ 2 ∣ p - (2 : ℤ) ^ a ∧ (q : ℤ) ^ 2 ∣ p - (2 : ℤ) ^ b) := by
  rintro ⟨hqa, hqb⟩
  set d : ℕ := b - a
  have hd_pos : 0 < d := by omega
  have hb_eq : b = a + d := by omega
  have hdiff : (q : ℤ) ^ 2 ∣ (2 : ℤ) ^ a * ((2 : ℤ) ^ d - 1) := by
    have heq : (2 : ℤ) ^ a * ((2 : ℤ) ^ d - 1) = (p - (2 : ℤ) ^ a) - (p - (2 : ℤ) ^ b) := by
      rw [hb_eq, pow_add]
      ring
    rw [heq]
    exact dvd_sub hqa hqb
  have h2 : ¬ q ∣ 2 := fun h ↦ by
    have hle := Nat.le_of_dvd (by decide) h
    omega
  have hcop : IsCoprime ((q : ℤ) ^ 2) ((2 : ℤ) ^ a) :=
    (Nat.isCoprime_iff_coprime.mpr (hq.coprime_iff_not_dvd.mpr h2)).pow
  have hdvdZ : (q : ℤ) ^ 2 ∣ (2 : ℤ) ^ d - 1 := hcop.dvd_of_dvd_mul_left hdiff
  have hdvdN : q ^ 2 ∣ 2 ^ d - 1 := by
    rw [← Int.natCast_dvd_natCast (m := q ^ 2) (n := 2 ^ d - 1),
      Int.ofNat_sub Nat.one_le_two_pow]
    push_cast
    exact hdvdZ
  have hpow : (2 : ZMod (q ^ 2)) ^ d = 1 := (two_pow_eq_one_zmod_iff_dvd hd_pos).mpr hdvdN
  have hord_dvd : orderOf (2 : ZMod (q ^ 2)) ∣ d := orderOf_dvd_of_pow_eq_one hpow
  have hord_le : orderOf (2 : ZMod (q ^ 2)) ≤ d := Nat.le_of_dvd hd_pos hord_dvd
  have h20 : 20 ≤ orderOf (2 : ZMod (q ^ 2)) := twenty_le_orderOf_two_zmod_sq hq hq5
  omega

/-- Windowed separation over `ℤ`: for `p ≡ 7 [ZMOD 36]`, any `Finset ℕ` of admissible exponents
contained in an interval of length at most `19`, and any prime `q ≥ 5`, `(q : ℤ) ^ 2` divides at
most one remainder `p - (2 : ℤ) ^ a` (`a ∈ A`). -/
theorem windowed_separation_int {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) (A : Finset ℕ)
    (hA : ∀ a ∈ A, IsAdmissibleExponent a)
    (hwin : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → b - a ≤ 19)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (A.filter fun a ↦ (q : ℤ) ^ 2 ∣ p - (2 : ℤ) ^ a).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  obtain ⟨haA, hqa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbA, hqb⟩ := Finset.mem_filter.mp hb
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact False.elim (windowed_separation_int_pairwise hp (hA a haA) (hA b hbA)
      hab (hwin a haA b hbA hab.le) hq hq5 ⟨hqa, hqb⟩)
  · rfl
  · exact False.elim (windowed_separation_int_pairwise hp (hA b hbA) (hA a haA)
      hba (hwin b hbA a haA hba.le) hq hq5 ⟨hqb, hqa⟩)

/-- Pairwise windowed separation over `ℕ`: for `p ≡ 7 [MOD 36]`, admissible exponents `a < b`
with `b - a ≤ 19` and `2 ^ b < p`, and prime `q ≥ 5`, `q ^ 2` cannot divide both `p - 2 ^ a` and
`p - 2 ^ b`. -/
theorem windowed_separation_nat_pairwise {p : ℕ} (hp : p ≡ 7 [MOD 36])
    {a b : ℕ} (ha : IsAdmissibleExponent a) (hb : IsAdmissibleExponent b)
    (hab : a < b) (hba : b - a ≤ 19) (hbp : 2 ^ b < p)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ¬ (q ^ 2 ∣ p - 2 ^ a ∧ q ^ 2 ∣ p - 2 ^ b) := by
  rintro ⟨hqa, hqb⟩
  have hap : 2 ^ a ≤ p := le_trans (Nat.pow_le_pow_right (by decide) hab.le) hbp.le
  have hsubA : ((p - 2 ^ a : ℕ) : ℤ) = (p : ℤ) - (2 : ℤ) ^ a := by
    rw [Int.ofNat_sub hap]; push_cast; rfl
  have hsubB : ((p - 2 ^ b : ℕ) : ℤ) = (p : ℤ) - (2 : ℤ) ^ b := by
    rw [Int.ofNat_sub hbp.le]; push_cast; rfl
  have hqaZ : (q : ℤ) ^ 2 ∣ (p : ℤ) - (2 : ℤ) ^ a := by
    rw [← hsubA]; have hcast := Int.natCast_dvd_natCast.mpr hqa; push_cast at hcast; exact hcast
  have hqbZ : (q : ℤ) ^ 2 ∣ (p : ℤ) - (2 : ℤ) ^ b := by
    rw [← hsubB]; have hcast := Int.natCast_dvd_natCast.mpr hqb; push_cast at hcast; exact hcast
  exact windowed_separation_int_pairwise (Int.natCast_modEq_iff.mpr hp) ha hb hab hba hq hq5
    ⟨hqaZ, hqbZ⟩

/-- Windowed separation over `ℕ`: for `p ≡ 7 [MOD 36]`, any `Finset ℕ` of admissible exponents
contained in an interval of length at most `19`, and any prime `q ≥ 5`, `q ^ 2` divides at most
one positive remainder `p - 2 ^ a` (`a ∈ A`). -/
theorem windowed_separation_nat {p : ℕ} (hp : p ≡ 7 [MOD 36]) (A : Finset ℕ)
    (hA : ∀ a ∈ A, IsAdmissibleExponent a)
    (hwin : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → b - a ≤ 19)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (A.filter fun a ↦ 2 ^ a < p ∧ q ^ 2 ∣ p - 2 ^ a).card ≤ 1 := by
  have hsub : (A.filter fun a ↦ 2 ^ a < p ∧ q ^ 2 ∣ p - 2 ^ a) ⊆
      (A.filter fun a ↦ (q : ℤ) ^ 2 ∣ (p : ℤ) - (2 : ℤ) ^ a) := by
    intro a ha
    obtain ⟨haA, hlt, hdvd⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haA, ?_⟩
    have hsubA : ((p - 2 ^ a : ℕ) : ℤ) = (p : ℤ) - (2 : ℤ) ^ a := by
      rw [Int.ofNat_sub hlt.le]; push_cast; rfl
    rw [← hsubA]
    have hcast := Int.natCast_dvd_natCast.mpr hdvd
    push_cast at hcast
    exact hcast
  exact (Finset.card_le_card hsub).trans
    (windowed_separation_int (Int.natCast_modEq_iff.mpr hp) A hA hwin hq hq5)

/-- The six integer linear forms `(x, 6x - 1, 2x - 1, 6x - 7, 6x - 31, 2x - 21)` corresponding
to admissible exponents `a ∈ {0, 1, 2, 3, 5, 6}`. -/
def sixFormZ (x : ℤ) : Fin 6 → ℤ :=
  ![x, 6 * x - 1, 2 * x - 1, 6 * x - 7, 6 * x - 31, 2 * x - 21]

/-- Definitional equality for `sixFormZ`. -/
theorem sixFormZ_def (x : ℤ) :
    sixFormZ x = ![x, 6 * x - 1, 2 * x - 1, 6 * x - 7, 6 * x - 31, 2 * x - 21] := rfl

@[simp, grind =] theorem sixFormZ_zero (x : ℤ) : sixFormZ x 0 = x := rfl
@[simp, grind =] theorem sixFormZ_one (x : ℤ) : sixFormZ x 1 = 6 * x - 1 := rfl
@[simp, grind =] theorem sixFormZ_two (x : ℤ) : sixFormZ x 2 = 2 * x - 1 := rfl
@[simp, grind =] theorem sixFormZ_three (x : ℤ) : sixFormZ x 3 = 6 * x - 7 := rfl
@[simp, grind =] theorem sixFormZ_four (x : ℤ) : sixFormZ x 4 = 6 * x - 31 := rfl
@[simp, grind =] theorem sixFormZ_five (x : ℤ) : sixFormZ x 5 = 2 * x - 21 := rfl

/-- The six natural-number linear forms `(x, 6x - 1, 2x - 1, 6x - 7, 6x - 31, 2x - 21)`
corresponding to admissible exponents `a ∈ {0, 1, 2, 3, 5, 6}`. -/
def sixFormNat (x : ℕ) : Fin 6 → ℕ :=
  ![x, 6 * x - 1, 2 * x - 1, 6 * x - 7, 6 * x - 31, 2 * x - 21]

/-- Definitional equality for `sixFormNat`. -/
theorem sixFormNat_def (x : ℕ) :
    sixFormNat x = ![x, 6 * x - 1, 2 * x - 1, 6 * x - 7, 6 * x - 31, 2 * x - 21] := rfl

@[simp, grind =] theorem sixFormNat_zero (x : ℕ) : sixFormNat x 0 = x := rfl
@[simp, grind =] theorem sixFormNat_one (x : ℕ) : sixFormNat x 1 = 6 * x - 1 := rfl
@[simp, grind =] theorem sixFormNat_two (x : ℕ) : sixFormNat x 2 = 2 * x - 1 := rfl
@[simp, grind =] theorem sixFormNat_three (x : ℕ) : sixFormNat x 3 = 6 * x - 7 := rfl
@[simp, grind =] theorem sixFormNat_four (x : ℕ) : sixFormNat x 4 = 6 * x - 31 := rfl
@[simp, grind =] theorem sixFormNat_five (x : ℕ) : sixFormNat x 5 = 2 * x - 21 := rfl

private lemma intCast_sixFormNat {x : ℕ} (hx : 11 ≤ x) (i : Fin 6) :
    ((sixFormNat x i : ℕ) : ℤ) = sixFormZ (x : ℤ) i := by
  fin_cases i
  · simp
  · simp [Int.ofNat_sub (by omega : 1 ≤ 6 * x)]
  · simp [Int.ofNat_sub (by omega : 1 ≤ 2 * x)]
  · simp [Int.ofNat_sub (by omega : 7 ≤ 6 * x)]
  · simp [Int.ofNat_sub (by omega : 31 ≤ 6 * x)]
  · simp [Int.ofNat_sub (by omega : 21 ≤ 2 * x)]

/-- Integer remainder identity `p - 32 = 6 * x - 31` for `p = 36 * k + 7` and `x = 6 * k + 1`. -/
theorem int_sub_thirtytwo_eq_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 32 = 6 * x - 31 := by
  subst hp hx; ring

/-- Integer remainder identity `p - 32 = 6 * xCoordZ p - 31` for `p ≡ 7 [ZMOD 36]`. -/
theorem int_sub_thirtytwo_eq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    p - 32 = 6 * xCoordZ p - 31 := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sub_thirtytwo_eq_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- Natural-number remainder identity `p - 32 = 6 * x - 31` for `p = 36 * k + 7` and
`x = 6 * k + 1`. -/
theorem nat_sub_thirtytwo_eq_of_eq {p x k : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 32 = 6 * x - 31 := by
  omega

/-- Natural-number remainder identity `p - 32 = 6 * xCoord p - 31` for `p ≡ 7 [MOD 36]`. -/
theorem nat_sub_thirtytwo_eq {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    p - 32 = 6 * xCoord p - 31 := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sub_thirtytwo_eq_of_eq rfl (xCoord_36_mul_add_7 k)

/-- Integer remainder identity `p - 64 = 3 * (2 * x - 21)` for `p = 36 * k + 7` and
`x = 6 * k + 1`. -/
theorem int_sub_sixtyfour_eq_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 64 = 3 * (2 * x - 21) := by
  subst hp hx; ring

/-- Integer remainder identity `p - 64 = 3 * (2 * xCoordZ p - 21)` for `p ≡ 7 [ZMOD 36]`. -/
theorem int_sub_sixtyfour_eq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    p - 64 = 3 * (2 * xCoordZ p - 21) := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sub_sixtyfour_eq_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- Natural-number remainder identity `p - 64 = 3 * (2 * x - 21)` for `p = 36 * k + 7` and
`x = 6 * k + 1`. -/
theorem nat_sub_sixtyfour_eq_of_eq {p x k : ℕ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1) :
    p - 64 = 3 * (2 * x - 21) := by
  omega

/-- Natural-number remainder identity `p - 64 = 3 * (2 * xCoord p - 21)` for
`p ≡ 7 [MOD 36]`. -/
theorem nat_sub_sixtyfour_eq {p : ℕ} (hp : p ≡ 7 [MOD 36]) :
    p - 64 = 3 * (2 * xCoord p - 21) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sub_sixtyfour_eq_of_eq rfl (xCoord_36_mul_add_7 k)

private lemma prime_five_le_coprime_three_struct {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    Nat.Coprime q 3 :=
  hq.coprime_iff_not_dvd.mpr fun h ↦ by
    have hle := Nat.le_of_dvd (by decide) h
    omega

/-- Over `ℤ`, for any prime `q ≥ 5`, `p = 36 * k + 7`, and `x = 6 * k + 1`,
`(q : ℤ) ^ 2 ∣ p - 64 ↔ (q : ℤ) ^ 2 ∣ 2 * x - 21`. -/
theorem int_sq_dvd_sub_sixtyfour_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7) (hx : x = 6 * k + 1)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (q : ℤ) ^ 2 ∣ p - 64 ↔ (q : ℤ) ^ 2 ∣ 2 * x - 21 := by
  rw [int_sub_sixtyfour_eq_of_eq hp hx]
  have hcop : IsCoprime ((q : ℤ) ^ 2) 3 :=
    (Nat.isCoprime_iff_coprime.mpr (prime_five_le_coprime_three_struct hq hq5)).pow_left
  exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h 3⟩

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]` and prime `q ≥ 5`,
`(q : ℤ) ^ 2 ∣ p - 64 ↔ (q : ℤ) ^ 2 ∣ 2 * xCoordZ p - 21`. -/
theorem int_sq_dvd_sub_sixtyfour_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) {q : ℕ} (hq : q.Prime)
    (hq5 : 5 ≤ q) :
    (q : ℤ) ^ 2 ∣ p - 64 ↔ (q : ℤ) ^ 2 ∣ 2 * xCoordZ p - 21 := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_sq_dvd_sub_sixtyfour_iff_of_eq rfl (xCoordZ_36_mul_add_7 k) hq hq5

/-- Over `ℕ`, for any prime `q ≥ 5`, `p = 36 * k + 7`, and `x = 6 * k + 1`,
`q ^ 2 ∣ p - 64 ↔ q ^ 2 ∣ 2 * x - 21`. -/
theorem nat_sq_dvd_sub_sixtyfour_iff_of_eq {p x k q : ℕ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) (hq : q.Prime) (hq5 : 5 ≤ q) :
    q ^ 2 ∣ p - 64 ↔ q ^ 2 ∣ 2 * x - 21 := by
  rw [nat_sub_sixtyfour_eq_of_eq hp hx]
  exact ((prime_five_le_coprime_three_struct hq hq5).pow_left 2).dvd_mul_left

/-- Over `ℕ`, for `p ≡ 7 [MOD 36]` and prime `q ≥ 5`,
`q ^ 2 ∣ p - 64 ↔ q ^ 2 ∣ 2 * xCoord p - 21`. -/
theorem sq_dvd_sub_sixtyfour_iff {p q : ℕ} (hp : p ≡ 7 [MOD 36]) (hq : q.Prime) (hq5 : 5 ≤ q) :
    q ^ 2 ∣ p - 64 ↔ q ^ 2 ∣ 2 * xCoord p - 21 := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  exact nat_sq_dvd_sub_sixtyfour_iff_of_eq rfl (xCoord_36_mul_add_7 k) hq hq5

/-- Over `ℤ`, for all `k : ℤ` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 64) ↔ Squarefree (2 * x - 21)`. -/
theorem int_squarefree_sub_sixtyfour_iff_of_eq {p x k : ℤ} (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 64) ↔ Squarefree (2 * x - 21) := by
  rw [int_sub_sixtyfour_eq_of_eq hp hx, squarefree_mul_iff]
  have hrel : IsRelPrime (3 : ℤ) (2 * x - 21) := by
    subst hx
    exact IsCoprime.isRelPrime ⟨4 * k - 6, -1, by ring⟩
  have hsq3 : Squarefree (3 : ℤ) := Int.squarefree_natCast.mpr Nat.prime_three.squarefree
  simp [hrel, hsq3]

/-- Over `ℤ`, for `p ≡ 7 [ZMOD 36]`, `Squarefree (p - 64) ↔ Squarefree (2 * xCoordZ p - 21)`. -/
theorem int_squarefree_sub_sixtyfour_iff {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) :
    Squarefree (p - 64) ↔ Squarefree (2 * xCoordZ p - 21) := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  exact int_squarefree_sub_sixtyfour_iff_of_eq rfl (xCoordZ_36_mul_add_7 k)

/-- Over `ℕ`, for `4 ≤ k` with `p = 36 * k + 7` and `x = 6 * k + 1`,
`Squarefree (p - 64) ↔ Squarefree (2 * x - 21)`. -/
theorem nat_squarefree_sub_sixtyfour_iff_of_eq {p x k : ℕ} (hk : 4 ≤ k) (hp : p = 36 * k + 7)
    (hx : x = 6 * k + 1) :
    Squarefree (p - 64) ↔ Squarefree (2 * x - 21) := by
  rw [nat_sub_sixtyfour_eq_of_eq hp hx]
  have hcop : Nat.Coprime 3 (2 * x - 21) := by
    have heq : 2 * x - 21 = 2 + 3 * (4 * k - 7) := by omega
    rw [Nat.coprime_comm, heq, Nat.coprime_add_mul_left_left]
    decide
  rw [Nat.squarefree_mul hcop]
  simp [Nat.prime_three.squarefree]

/-- Over `ℕ`, for `p ≡ 7 [MOD 36]` with `64 < p`,
`Squarefree (p - 64) ↔ Squarefree (2 * xCoord p - 21)`. -/
theorem squarefree_sub_sixtyfour_iff {p : ℕ} (hp : p ≡ 7 [MOD 36]) (hp64 : 64 < p) :
    Squarefree (p - 64) ↔ Squarefree (2 * xCoord p - 21) := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  have hk2 : 2 ≤ k := by omega
  rw [xCoord_36_mul_add_7, nat_sub_sixtyfour_eq_of_eq rfl rfl]
  have hcop : Nat.Coprime 3 (2 * (6 * k + 1) - 21) := by
    have heq : 2 * (6 * k + 1) - 21 = 2 + 3 * (4 * k - 7) := by omega
    rw [Nat.coprime_comm, heq, Nat.coprime_add_mul_left_left]
    decide
  rw [Nat.squarefree_mul hcop]
  simp [Nat.prime_three.squarefree]

private def expOfSix : Fin 6 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 6

private lemma expOfSix_injective : Function.Injective expOfSix := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [expOfSix]

private lemma expOfSix_admissible (i : Fin 6) : IsAdmissibleExponent (expOfSix i) := by
  fin_cases i <;> decide

private lemma expOfSix_window (i j : Fin 6) (hij : expOfSix i ≤ expOfSix j) :
    expOfSix j - expOfSix i ≤ 19 := by
  fin_cases i <;> fin_cases j <;> simp [expOfSix] at hij ⊢

private lemma sq_dvd_sixFormZ_iff_sub_two_pow (k : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (i : Fin 6) :
    (q : ℤ) ^ 2 ∣ sixFormZ (6 * k + 1) i ↔
      (q : ℤ) ^ 2 ∣ (36 * k + 7 : ℤ) - (2 : ℤ) ^ (expOfSix i) := by
  fin_cases i
  · exact (int_sq_dvd_sub_one_iff_of_eq rfl rfl hq hq5).symm
  · exact (int_sq_dvd_sub_two_iff_of_eq rfl rfl q).symm
  · exact (int_sq_dvd_sub_four_iff_of_eq rfl rfl hq hq5).symm
  · exact (int_sq_dvd_sub_eight_iff_of_eq rfl rfl q).symm
  · change (q : ℤ) ^ 2 ∣ 6 * (6 * k + 1) - 31 ↔ (q : ℤ) ^ 2 ∣ (36 * k + 7 : ℤ) - 32
    rw [int_sub_thirtytwo_eq_of_eq rfl rfl]
  · exact (int_sq_dvd_sub_sixtyfour_iff_of_eq rfl rfl hq hq5).symm

/-- Six-form separation over `ℤ` (pairwise form): for any `k : ℤ` (`x = 6 * k + 1`), prime
`q ≥ 5`, and distinct indices `i ≠ j`, `(q : ℤ) ^ 2` cannot divide both `sixFormZ x i` and
`sixFormZ x j`. -/
theorem six_form_separation_int_pairwise (k : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {i j : Fin 6} (hij : i ≠ j) :
    let x := 6 * k + 1
    ¬ ((q : ℤ) ^ 2 ∣ sixFormZ x i ∧ (q : ℤ) ^ 2 ∣ sixFormZ x j) := by
  intro x ⟨hi, hj⟩
  rw [sq_dvd_sixFormZ_iff_sub_two_pow k hq hq5 i] at hi
  rw [sq_dvd_sixFormZ_iff_sub_two_pow k hq hq5 j] at hj
  have hp : (36 * k + 7 : ℤ) ≡ 7 [ZMOD 36] := by
    rw [Int.ModEq]
    omega
  have hne : expOfSix i ≠ expOfSix j := fun h ↦ hij (expOfSix_injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact windowed_separation_int_pairwise hp (expOfSix_admissible i) (expOfSix_admissible j)
      hlt (expOfSix_window i j hlt.le) hq hq5 ⟨hi, hj⟩
  · exact windowed_separation_int_pairwise hp (expOfSix_admissible j) (expOfSix_admissible i)
      hgt (expOfSix_window j i hgt.le) hq hq5 ⟨hj, hi⟩

/-- Six-form separation over `ℤ` (cardinality form): for any `k : ℤ` (`x = 6 * k + 1`) and prime
`q ≥ 5`, `(q : ℤ) ^ 2` divides at most one of the six forms `sixFormZ x i`. -/
theorem six_form_separation_int_card (k : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    let x := 6 * k + 1
    (Finset.univ.filter fun i : Fin 6 ↦ (q : ℤ) ^ 2 ∣ sixFormZ x i).card ≤ 1 := by
  intro x
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  by_contra hij
  exact six_form_separation_int_pairwise k hq hq5 hij
    ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-- Six-form separation over `ℤ` for `p ≡ 7 [ZMOD 36]`. -/
theorem six_form_separation_int_modEq {p : ℤ} (hp : p ≡ 7 [ZMOD 36]) {q : ℕ} (hq : q.Prime)
    (hq5 : 5 ≤ q) :
    (Finset.univ.filter fun i : Fin 6 ↦ (q : ℤ) ^ 2 ∣ sixFormZ (xCoordZ p) i).card ≤ 1 := by
  obtain ⟨k, rfl⟩ := int_exists_eq_36_mul_add_7_of_modEq hp
  rw [xCoordZ_36_mul_add_7]
  exact six_form_separation_int_card k hq hq5

/-- Six-form separation over `ℕ` (pairwise form): for any `4 ≤ k` (`x = 6 * k + 1`), prime
`q ≥ 5`, and distinct indices `i ≠ j`, `q ^ 2` cannot divide both `sixFormNat x i` and
`sixFormNat x j`. -/
theorem six_form_separation_nat_pairwise {k : ℕ} (hk : 4 ≤ k) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {i j : Fin 6} (hij : i ≠ j) :
    let x := 6 * k + 1
    ¬ (q ^ 2 ∣ sixFormNat x i ∧ q ^ 2 ∣ sixFormNat x j) := by
  intro x ⟨hi, hj⟩
  have hx11 : 11 ≤ x := by omega
  have hcast : ((x : ℕ) : ℤ) = 6 * (k : ℤ) + 1 := rfl
  have hiZ : (q : ℤ) ^ 2 ∣ sixFormZ (6 * (k : ℤ) + 1) i := by
    rw [← hcast, ← intCast_sixFormNat hx11 i]
    have hd := Int.natCast_dvd_natCast.mpr hi
    push_cast at hd
    exact hd
  have hjZ : (q : ℤ) ^ 2 ∣ sixFormZ (6 * (k : ℤ) + 1) j := by
    rw [← hcast, ← intCast_sixFormNat hx11 j]
    have hd := Int.natCast_dvd_natCast.mpr hj
    push_cast at hd
    exact hd
  exact six_form_separation_int_pairwise (k : ℤ) hq hq5 hij ⟨hiZ, hjZ⟩

/-- Six-form separation over `ℕ` (cardinality form): for any `4 ≤ k` (`x = 6 * k + 1`) and prime
`q ≥ 5`, `q ^ 2` divides at most one of the six forms `sixFormNat x i`. -/
theorem six_form_separation_nat_card {k : ℕ} (hk : 4 ≤ k) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    let x := 6 * k + 1
    (Finset.univ.filter fun i : Fin 6 ↦ q ^ 2 ∣ sixFormNat x i).card ≤ 1 := by
  intro x
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  by_contra hij
  exact six_form_separation_nat_pairwise hk hq hq5 hij
    ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-- Six-form separation over `ℕ` for `p ≡ 7 [MOD 36]` with `64 < p`. -/
theorem six_form_separation_nat_modEq {p : ℕ} (hp : p ≡ 7 [MOD 36]) (hp64 : 64 < p) {q : ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) :
    (Finset.univ.filter fun i : Fin 6 ↦ q ^ 2 ∣ sixFormNat (xCoord p) i).card ≤ 1 := by
  obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp
  have hx11 : 11 ≤ 6 * k + 1 := by omega
  have hcast : ((6 * k + 1 : ℕ) : ℤ) = 6 * (k : ℤ) + 1 := by
    push_cast
    rfl
  rw [xCoord_36_mul_add_7]
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  by_contra hij
  have hiZ : (q : ℤ) ^ 2 ∣ sixFormZ (6 * (k : ℤ) + 1) i := by
    rw [← hcast, ← intCast_sixFormNat hx11 i]
    have hd := Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hi).2
    push_cast at hd
    exact hd
  have hjZ : (q : ℤ) ^ 2 ∣ sixFormZ (6 * (k : ℤ) + 1) j := by
    rw [← hcast, ← intCast_sixFormNat hx11 j]
    have hd := Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hj).2
    push_cast at hd
    exact hd
  exact six_form_separation_int_pairwise (k : ℤ) hq hq5 hij ⟨hiZ, hjZ⟩

end Papers.arxiv_2610_07214
