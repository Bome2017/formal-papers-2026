module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "On APN Exponents and the Differential and Boomerang Properties of Binomials in
   Characteristic 3", arXiv:2605.23224 (v1), https://arxiv.org/abs/2605.23224v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2605_23224.Defs

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2605_23224.BinomialFramework
import Papers.arxiv_2605_23224.InverseCubeBoomerangBlocks
import Papers.arxiv_2605_23224.InverseCubeSpectrum
import Papers.arxiv_2605_23224.Preliminaries
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Boomerang Uniformity of $F_{3^n - 3}$, Section 6 Equivalences, and Non-Vacuity Witness

This module completes the formalization of Section 5 and Section 6 of `arXiv:2605.23224v1`
(building on `InverseCubeDifferential`, `InverseCubeBoomerangBlocks`, and `InverseCubeSpectrum`),
together with a compiling non-vacuity witness for Theorem 2.8(3), completely under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_23224.boomerangSpectrum_inv_cube_card_twenty_seven`,
  `Papers.arxiv_2605_23224.boomerangUniformity_unitBinomialMap_inv_cube_card_twenty_seven`,
  `Papers.arxiv_2605_23224.boomerangSpectrum_inv_cube_one_pos`,
  `Papers.arxiv_2605_23224.boomerangUniformity_unitBinomialMap_inv_cube_eq_one`
* `Papers.arxiv_2605_23224.unitBinomialMap_frobenius_comp`,
  `Papers.arxiv_2605_23224.unitBinomialMap_add_half_card_sub_one`
* `Papers.arxiv_2605_23224.witness_thm28_part3_inhabited_zmod7`

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 5, Thm 5.5 (`\label{BS_theorem}`, `OnAPNexponentsArxiv.tex:1412-1417`) & Table 3 (`n = 3`).
* Sec 6 (`OnAPNexponentsArxiv.tex:1455-1460`).
* Sec 2.3, Thm 2.8(3) (`\label{KKKK25 BU_thm}`, `OnAPNexponentsArxiv.tex:562`):
  `witness_thm28_part3_inhabited_zmod7` verifies joint satisfiability of all hypotheses over
  $\mathbb{F}_7$ (`ZMod 7`, $r = 4$, $\alpha = 1$).
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField Polynomial

/-! ### 1. Local Arithmetic and Quadratic-Character Helpers -/

section LocalHelpers

private lemma three_pow_mod_eight_of_odd {n : ℕ} (hn : Odd n) : 3 ^ n % 8 = 3 := by
  rcases hn with ⟨m, rfl⟩; rw [pow_add, pow_one, pow_mul]; norm_num
  induction m with | zero => norm_num | succ _ ih => omega

private lemma card_mod_four_eq_three_of_char3 {F : Type*} [Fintype F]
    {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) : Fintype.card F % 4 = 3 := by
  have := three_pow_mod_eight_of_odd hn; omega

private lemma ringChar_ne_two_char3 (F : Type*) [Field F] [CharP F 3] : ringChar F ≠ 2 := by
  rw [ringChar.eq F 3]; decide

private lemma eq_of_sub_eq_three_mul {R : Type*} [CommRing R] [CharP R 3]
    {a b : R} (q : R) (h : a - b = 3 * q) : a = b := by
  have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
  rw [h3, zero_mul, sub_eq_zero] at h; exact h

private lemma one_lt_three_pow_sub_three {n : ℕ} (hn3 : 3 ≤ n) : 1 < 3 ^ n - 3 := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 3) hn3; omega

private lemma pow_inv_cube_eq_inv_sq {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {z : F} (hz : z ≠ 0) :
    z ^ (3 ^ n - 3) = (z ^ 2)⁻¹ := by
  have := one_lt_three_pow_sub_three hn3; refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add, show 3 ^ n - 3 + 2 = Fintype.card F - 1 by omega]
  exact FiniteField.pow_card_sub_one_eq_one z hz

private lemma ne_zero_of_chi_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} {c : ℤ} (hc : c ≠ 0) (h : quadraticChar F x = c) : x ≠ 0 :=
  fun hx ↦ hc (by rw [hx, quadraticChar_zero] at h; exact h.symm)

private lemma quadraticChar_neg_of_odd_deg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (x : F) :
    quadraticChar F (-x) = -quadraticChar F x := by
  rw [show (-x : F) = (-1 : F) * x by ring, map_mul,
    quadraticChar_neg_one_of_card_mod_four_eq_three (card_mod_four_eq_three_of_char3 hn hcard),
    neg_one_mul]

private lemma eq_of_sq_eq_of_quadraticChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard4 : Fintype.card F % 4 = 3) {x y : F} (hx0 : x ≠ 0) (hsq : x ^ 2 = y ^ 2)
    (hχ : quadraticChar F x = quadraticChar F y) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | rfl
  · exact h
  · exfalso; have hy0 : y ≠ 0 := fun hy ↦ hx0 (by simp [hy])
    rw [show (-y : F) = (-1 : F) * y by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, neg_one_mul] at hχ
    rcases quadraticChar_dichotomy hy0 with h1 | hm1 <;> omega

private lemma unitBinomialMap_of_quadraticChar_one_char3 {F : Type*} [Field F] [Fintype F]
    [CharP F 3] [DecidableEq F] {r : ℕ} {x : F} (hx : quadraticChar F x = 1) :
    unitBinomialMap F r x = -(x ^ r) := by
  rw [unitBinomialMap_apply, hx, Int.cast_one]; exact eq_of_sub_eq_three_mul (x ^ r) (by ring)

private lemma unitBinomialMap_of_quadraticChar_neg_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : ℕ} {x : F} (hx : quadraticChar F x = -1) :
    unitBinomialMap F r x = 0 := by
  rw [unitBinomialMap_apply, hx]; simp

end LocalHelpers

/-! ### 2. Boomerang Spectrum at $n = 3$ and Boomerang Uniformity for Odd $n \ge 5$ -/

section BoomerangUniformityInvCube

/-- Over a finite field $F$ of characteristic $3$ with $|F| = 27$ ($n = 3$), the boomerang
spectrum of $F_{24}$ satisfies $\nu_0 = 26$, $\nu_1 = 0$, and $\nu_i = 0$ for $i \ge 2$. -/
theorem boomerangSpectrum_inv_cube_card_twenty_seven
    {F : Type*} [Field F] [Fintype F] [CharP F 3] (hcard : Fintype.card F = 27) :
    boomerangSpectrum (unitBinomialMap F 24) 0 = 26 ∧
      boomerangSpectrum (unitBinomialMap F 24) 1 = 0 ∧
      ∀ i : ℕ, 2 ≤ i → boomerangSpectrum (unitBinomialMap F 24) i = 0 := by
  classical
  have hn : Odd 3 := by decide
  have hcard3 : Fintype.card F = 3 ^ 3 := hcard
  have hcard4 := card_mod_four_eq_three_of_char3 hn hcard3
  have hgcd : Nat.gcd 24 (Fintype.card F - 1) ∣ 2 := by rw [hcard]; decide
  have hF2 := ringChar_ne_two_char3 F
  have h24 : (24 : ℕ) = 3 ^ 3 - 3 := by decide
  have hS00 : ∀ x ∈ quadPairSet F false false, x ^ 3 - x - 1 = 0 ∨ x ^ 3 + x ^ 2 - 1 = 0 :=
    fun x hx ↦ by
      rw [mem_quadPairSet, quadSign_false] at hx
      have hp : ∀ z : F, quadraticChar F z = 1 → z ^ 13 = 1 := fun z hz ↦ by
        have h := quadraticChar_eq_pow_of_char_ne_two' hF2 z
        rw [hcard, show 27 / 2 = 13 by decide, hz, Int.cast_one] at h; exact h.symm
      have hx13 := hp x hx.1; have hx1_13 := hp (x + 1) hx.2
      have hcu : ∀ z : F, (z + 1) ^ 3 = z ^ 3 + 1 :=
        fun z ↦ eq_of_sub_eq_three_mul (z ^ 2 + z) (by ring)
      have hC : x ^ 12 + x ^ 10 + x ^ 9 + x ^ 4 + x ^ 3 + x + 1 = 0 := by
        have hexp : (x + 1) ^ 13 = (x ^ 9 + 1) * (x ^ 3 + 1) * (x + 1) := by
          rw [show (x + 1) ^ 13 = ((x + 1) ^ 3) ^ 3 * (x + 1) ^ 3 * (x + 1) by ring,
            hcu x, hcu (x ^ 3), show (x ^ 3) ^ 3 = x ^ 9 by ring]
        linear_combination hx1_13 - hexp - hx13
      exact mul_eq_zero.mp (eq_of_sub_eq_three_mul (-x ^ 15 - x ^ 10 - x ^ 9 - x ^ 4 - x ^ 3)
        (by linear_combination (-x ^ 5 - x ^ 4 + x ^ 2 + x) * (sub_eq_zero.mpr hx13) +
          (x ^ 6 + x ^ 5 - x ^ 4 - x ^ 2 + x + 1) * hC))
  have hB0001 : ∀ b : F, b ≠ 0 → boomerangQuadCount F 24 false false false true b = 0 := by
    intro b _; by_contra hne
    have hle := boomerangQuadCount_false_false_false_true_le_one hcard4 hgcd (r := 24) b
    obtain ⟨x, y, hx, hy, h1, h2⟩ := (boomerangQuadCount_eq_one_iff_exists hle).mp (by omega)
    have hx' := (mem_quadPairSet F).mp hx; have hy' := (mem_quadPairSet F).mp hy
    simp only [quadSign_false, quadSign_true] at hx' hy'
    have hx0 := ne_zero_of_chi_eq one_ne_zero hx'.1; have hx1 := ne_zero_of_chi_eq one_ne_zero hx'.2
    have hy0 := ne_zero_of_chi_eq one_ne_zero hy'.1
    rw [unitBinomialMap_of_quadraticChar_one_char3 hx'.1,
      unitBinomialMap_of_quadraticChar_one_char3 hy'.1, h24,
      pow_inv_cube_eq_inv_sq le_rfl hcard3 hx0, pow_inv_cube_eq_inv_sq le_rfl hcard3 hy0] at h1
    rw [unitBinomialMap_of_quadraticChar_one_char3 hx'.2,
      unitBinomialMap_of_quadraticChar_neg_one hy'.2, sub_zero, h24,
      pow_inv_cube_eq_inv_sq le_rfl hcard3 hx1] at h2
    have hy_rel : y ^ 2 * (1 - x) = x ^ 2 * (x + 1) ^ 2 := by
      have heq : (y ^ 2)⁻¹ = (x ^ 2)⁻¹ - ((x + 1) ^ 2)⁻¹ := by linear_combination h1 - h2
      field_simp [hx0, hx1, hy0] at heq
      exact eq_of_sub_eq_three_mul (-(x * y ^ 2)) (by linear_combination -heq)
    have h1mx_ne : 1 - x ≠ 0 := fun h0 ↦
      mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1) (by rw [← hy_rel, h0, mul_zero])
    rcases hS00 x hx with hc1 | hc2
    · have hχ1 := congrArg (quadraticChar F) hy_rel
      rw [map_mul, quadraticChar_sq_one' hy0, one_mul, show x ^ 2 * (x + 1) ^ 2 =
        (x * (x + 1)) ^ 2 by ring, quadraticChar_sq_one' (mul_ne_zero hx0 hx1)] at hχ1
      have hχ2 := congrArg (quadraticChar F)
        (eq_of_sub_eq_three_mul (x ^ 2 - x) (show (1 - x) ^ 3 - -x = _ by linear_combination -hc1))
      rw [map_pow, hχ1, one_pow, quadraticChar_neg_of_odd_deg hn hcard3, hx'.1] at hχ2; omega
    · have hy_eq : y = x ^ 3 := eq_of_sq_eq_of_quadraticChar_eq hcard4 hy0
        (mul_right_cancel₀ h1mx_ne (hy_rel.trans (eq_of_sub_eq_three_mul (-(x ^ 2))
          (show (x ^ 3) ^ 2 * (1 - x) - x ^ 2 * (x + 1) ^ 2 = _ by
            linear_combination (-x ^ 4 + 2 * x ^ 3 - 2 * x ^ 2) * hc2)).symm))
        (by rw [hy'.1, map_pow, hx'.1, one_pow])
      have hy1_c : y + 1 = (x + 1) ^ 3 := by
        rw [hy_eq]; exact eq_of_sub_eq_three_mul (-x ^ 2 - x) (by ring)
      have hχy1 := hy'.2; rw [hy1_c, map_pow, hx'.2, one_pow] at hχy1; omega
  have hB0010 : ∀ b : F, b ≠ 0 → boomerangQuadCount F 24 false false true false b = 0 := by
    intro b _; by_contra hne
    have hle := boomerangQuadCount_false_false_true_false_le_one hcard4 hgcd (r := 24) b
    obtain ⟨x, y, hx, hy, h1, h2⟩ := (boomerangQuadCount_eq_one_iff_exists hle).mp (by omega)
    have hx' := (mem_quadPairSet F).mp hx; have hy' := (mem_quadPairSet F).mp hy
    simp only [quadSign_false, quadSign_true] at hx' hy'
    have hx0 := ne_zero_of_chi_eq one_ne_zero hx'.1; have hx1 := ne_zero_of_chi_eq one_ne_zero hx'.2
    have hy1 := ne_zero_of_chi_eq one_ne_zero hy'.2
    rw [unitBinomialMap_of_quadraticChar_one_char3 hx'.1,
      unitBinomialMap_of_quadraticChar_neg_one hy'.1, sub_zero, h24,
      pow_inv_cube_eq_inv_sq le_rfl hcard3 hx0] at h1
    rw [unitBinomialMap_of_quadraticChar_one_char3 hx'.2,
      unitBinomialMap_of_quadraticChar_one_char3 hy'.2, h24,
      pow_inv_cube_eq_inv_sq le_rfl hcard3 hx1, pow_inv_cube_eq_inv_sq le_rfl hcard3 hy1] at h2
    have hy_rel : (y + 1) ^ 2 * (x - 1) = x ^ 2 * (x + 1) ^ 2 := by
      have heq : ((y + 1) ^ 2)⁻¹ = ((x + 1) ^ 2)⁻¹ - (x ^ 2)⁻¹ := by linear_combination h2 - h1
      field_simp [hx0, hx1, hy1] at heq
      exact eq_of_sub_eq_three_mul (x * (y + 1) ^ 2) (by linear_combination -heq)
    have hxm1_ne : x - 1 ≠ 0 := fun h0 ↦
      mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1) (by rw [← hy_rel, h0, mul_zero])
    rcases hS00 x hx with hc1 | hc2
    · have hy1_eq : y + 1 = (x + 1) ^ 2 := eq_of_sq_eq_of_quadraticChar_eq hcard4 hy1
        (mul_right_cancel₀ hxm1_ne
          (hy_rel.trans (by linear_combination -(x ^ 2 + 2 * x + 1) * hc1)))
        (by rw [hy'.2, quadraticChar_sq_one' hx1])
      have hy_eq : y = x * (x - 1) := eq_of_sub_eq_three_mul x (by linear_combination hy1_eq)
      have hχxm1 : quadraticChar F (x - 1) = 1 := by
        have h := congrArg (quadraticChar F)
          (eq_of_sub_eq_three_mul (-x ^ 2 + x) (show (x - 1) ^ 3 - x = _ by linear_combination hc1))
        rw [map_pow, hx'.1] at h
        rcases quadraticChar_dichotomy hxm1_ne with h1' | hm1'
        · exact h1'
        · rw [hm1'] at h; omega
      have hχy := hy'.1; rw [hy_eq, map_mul, hx'.1, hχxm1, one_mul] at hχy; omega
    · have hχ1 := congrArg (quadraticChar F) hy_rel
      rw [map_mul, quadraticChar_sq_one' hy1, one_mul, show x ^ 2 * (x + 1) ^ 2 =
        (x * (x + 1)) ^ 2 by ring, quadraticChar_sq_one' (mul_ne_zero hx0 hx1)] at hχ1
      have hχ2 := congrArg (quadraticChar F) (eq_of_sub_eq_three_mul (-x ^ 2 + x)
        (show (x - 1) ^ 3 - -(x ^ 2) = _ by linear_combination hc2))
      rw [map_pow, hχ1, one_pow, quadraticChar_neg_of_odd_deg hn hcard3,
        quadraticChar_sq_one' hx0] at hχ2; omega
  have hnu1 : boomerangSpectrum (unitBinomialMap F 24) 1 = 0 := by
    rw [boomerangSpectrum_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro b hb; rw [mem_filter, mem_erase] at hb
    have hbc := boomerangCount_unitBinomialMap_inv_cube_eq_sum_blocks hn le_rfl hcard3 hb.1.1
    rw [← h24] at hbc
    rw [hbc, boomerangQuadCount_swap 24 false true false false b,
      boomerangQuadCount_swap 24 true false false false b, hB0001 b hb.1.1, hB0010 b hb.1.1,
      hB0001 (-b) (neg_ne_zero.mpr hb.1.1), hB0010 (-b) (neg_ne_zero.mpr hb.1.1)] at hb
    exact absurd hb.2 (by decide)
  have hsum := sum_boomerangSpectrum_eq_card_sub_one (unitBinomialMap F 24)
  have hle := boomerangUniformity_unitBinomialMap_inv_cube_le_one hn le_rfl hcard3
  rw [← h24] at hle
  have hnu0 : boomerangSpectrum (unitBinomialMap F 24) 0 = 26 := by
    rcases (show boomerangUniformity (unitBinomialMap F 24) = 0 ∨
        boomerangUniformity (unitBinomialMap F 24) = 1 by omega) with h0 | h1
    · rw [h0, sum_range_one, hcard] at hsum; exact hsum
    · rw [h1, sum_range_succ, sum_range_one, hnu1, hcard] at hsum; omega
  exact ⟨hnu0, hnu1, fun _ hi ↦ boomerangSpectrum_inv_cube_eq_zero_of_two_le hn le_rfl hcard3 hi⟩

/-- Over a finite field $F$ of characteristic $3$ with $|F| = 27$ ($n = 3$), the boomerang
uniformity of $F_{24}$ equals $0$. -/
theorem boomerangUniformity_unitBinomialMap_inv_cube_card_twenty_seven
    {F : Type*} [Field F] [Fintype F] [CharP F 3] (hcard : Fintype.card F = 27) :
    boomerangUniformity (unitBinomialMap F 24) = 0 := by
  classical
  have hnu1 := (boomerangSpectrum_inv_cube_card_twenty_seven hcard).2.1
  by_contra hne
  rw [← Nat.le_zero, boomerangUniformity_unitBinomialMap_le_iff
    (card_mod_four_eq_three_of_char3 (by decide : Odd 3) hcard)] at hne
  push Not at hne; rcases hne with ⟨b, hb0, hpos⟩
  have hle1 := boomerangCount_unitBinomialMap_inv_cube_le_one (by decide : Odd 3) le_rfl hcard hb0
  change boomerangCount (unitBinomialMap F 24) 1 b ≤ 1 at hle1
  have hpos1 : 0 < boomerangSpectrum (unitBinomialMap F 24) 1 := by
    rw [boomerangSpectrum_eq_card]
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hb0, mem_univ _⟩, by omega⟩⟩
  omega

private lemma boomerangSpectrum_inv_cube_one_pos_card_243
    {F : Type*} [Field F] [Fintype F] [CharP F 3] (hcard : Fintype.card F = 243) :
    0 < boomerangSpectrum (unitBinomialMap F 240) 1 := by
  classical
  set P : F[X] := X ^ 5 - X + 1
  have hc : ∀ {A B : F[X]}, P ∣ A - B → P ∣ A ^ 3 - B ^ 3 := fun {A B} ⟨Q, hQ⟩ ↦
    ⟨Q * (A ^ 2 + A * B + B ^ 2), by linear_combination (A ^ 2 + A * B + B ^ 2) * hQ⟩
  have h6 : P ∣ X ^ 6 - (X ^ 2 - X) := ⟨X, by dsimp [P]; ring⟩
  have h9 : P ∣ X ^ 9 - (-X ^ 4 + X - 1) := ⟨X ^ 4 + 1, by dsimp [P]; ring⟩
  have h12 : P ∣ X ^ 12 - (X ^ 4 + X ^ 3 + X ^ 2) :=
    ⟨X ^ 7 + X ^ 3 - X ^ 2, eq_of_sub_eq_three_mul (-(X ^ 3)) (by dsimp [P]; ring)⟩
  have h27 : P ∣ X ^ 27 - (-X ^ 4 - X ^ 2 - 1) := by
    have h := hc h9; rw [show (X ^ 9 : F[X]) ^ 3 = X ^ 27 by ring,
      show (-X ^ 4 + X - 1 : F[X]) ^ 3 = -X ^ 12 + X ^ 3 - 1 from eq_of_sub_eq_three_mul
        (X ^ 9 - X ^ 8 - X ^ 6 + 2 * X ^ 5 - X ^ 4 - X ^ 2 + X) (by ring)] at h
    simpa only [show X ^ 27 - (-X ^ 12 + X ^ 3 - 1) - (X ^ 12 - (X ^ 4 + X ^ 3 + X ^ 2)) =
      (X ^ 27 - (-X ^ 4 - X ^ 2 - 1) : F[X]) by ring] using dvd_sub h h12
  have h81 : P ∣ X ^ 81 - (-X ^ 4 - X ^ 3 + X ^ 2 + X - 1) := by
    have h := hc h27; rw [show (X ^ 27 : F[X]) ^ 3 = X ^ 81 by ring,
      show (-X ^ 4 - X ^ 2 - 1 : F[X]) ^ 3 = -X ^ 12 - X ^ 6 - 1 from eq_of_sub_eq_three_mul
        (-X ^ 10 - 2 * X ^ 8 - 2 * X ^ 6 - 2 * X ^ 4 - X ^ 2) (by ring)] at h
    simpa only [show X ^ 81 - (-X ^ 12 - X ^ 6 - 1) - (X ^ 12 - (X ^ 4 + X ^ 3 + X ^ 2)) -
      (X ^ 6 - (X ^ 2 - X)) = (X ^ 81 - (-X ^ 4 - X ^ 3 + X ^ 2 + X - 1) : F[X]) from
        eq_of_sub_eq_three_mul (X ^ 2) (by ring)] using dvd_sub (dvd_sub h h12) h6
  have h243 : P ∣ X ^ 243 - X := by
    have h := hc h81; rw [show (X ^ 81 : F[X]) ^ 3 = X ^ 243 by ring,
      show (-X ^ 4 - X ^ 3 + X ^ 2 + X - 1 : F[X]) ^ 3 = -X ^ 12 - X ^ 9 + X ^ 6 + X ^ 3 - 1 from
        eq_of_sub_eq_three_mul (-X ^ 11 + 3 * X ^ 9 + X ^ 8 - 4 * X ^ 7 - 2 * X ^ 6 +
          4 * X ^ 5 + X ^ 4 - 3 * X ^ 3 + X) (by ring)] at h
    simpa only [show X ^ 243 - (-X ^ 12 - X ^ 9 + X ^ 6 + X ^ 3 - 1) -
      (X ^ 12 - (X ^ 4 + X ^ 3 + X ^ 2)) - (X ^ 9 - (-X ^ 4 + X - 1)) + (X ^ 6 - (X ^ 2 - X)) =
        (X ^ 243 - X : F[X]) from eq_of_sub_eq_three_mul X (by ring)] using
      dvd_add (dvd_sub (dvd_sub h h12) h9) h6
  have hP_deg : P.degree ≠ 0 := by
    have hlt : (X - 1 : F[X]).natDegree < (X ^ 5 : F[X]).natDegree := by
      have := natDegree_sub_le (X : F[X]) 1
      rw [natDegree_X, natDegree_one] at this; rw [natDegree_X_pow]; omega
    have hnd : P.natDegree = 5 := by
      rw [show P = X ^ 5 + -(X - 1) by dsimp [P]; ring,
        natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]), natDegree_X_pow]
    rw [degree_eq_natDegree (fun h0 ↦ by rw [h0] at hnd; simp at hnd), hnd]; decide
  have hsplits : P.Splits := by
    have hs := Polynomial.splits_X_pow_nat_card_sub_X (K := F)
    rw [Nat.card_eq_fintype_card, hcard] at hs
    exact hs.of_dvd (fun h0 ↦ by simpa using congrArg (fun p : F[X] ↦ p.coeff 1) h0) h243
  obtain ⟨α, hα_eval⟩ := hsplits.exists_eval_eq_zero hP_deg
  have hα : α ^ 5 - α + 1 = 0 := by simpa [P] using hα_eval
  have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0] at hα; norm_num at hα
  set x₀ : F := α - α ^ 3; set y₀ : F := α ^ 4; set b₀ : F := α ^ 4 + α ^ 3 + α ^ 2 - α - 1
  have hs₁_sq : (-1 + α ^ 2 - α ^ 3 + α ^ 4) ^ 2 = x₀ := eq_of_sub_eq_three_mul
    (α ^ 2 - 2 * α + 1) (by dsimp [x₀]; linear_combination (α ^ 3 - 2 * α ^ 2 + 3 * α - 2) * hα)
  have hs₂_sq : (-1 + α ^ 2 + α ^ 4) ^ 2 = x₀ + 1 :=
    eq_of_sub_eq_three_mul (-α) (by dsimp [x₀]; linear_combination (α ^ 3 + 2 * α) * hα)
  have hs₄_sq : -((-1 - α - α ^ 3 - α ^ 4) ^ 2) = y₀ + 1 := eq_of_sub_eq_three_mul
    (-2 * α ^ 4 - α ^ 3 - α) (by dsimp [y₀]; linear_combination (-α ^ 3 - 2 * α ^ 2 - α - 2) * hα)
  have hb₀_x1 : b₀ * (x₀ + 1) ^ 2 = -1 := eq_of_sub_eq_three_mul (2 * α ^ 4 + α - 1)
    (by dsimp [b₀, x₀]; linear_combination (α ^ 5 + α ^ 4 - α ^ 3 - 5 * α ^ 2 - 3 * α + 3) * hα)
  have hx1_ne : x₀ + 1 ≠ 0 := fun h0 ↦ by rw [h0] at hb₀_x1; norm_num at hb₀_x1
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hb₀_x1; norm_num at hb₀_x1
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ one_ne_zero (by
    have hα2 : α ^ 2 = 1 := mul_left_cancel₀ hα0 (by dsimp [x₀] at h0; linear_combination -h0)
    linear_combination hα - α ^ 3 * hα2 - α * hα2)
  have hy₀_ne : y₀ ≠ 0 := pow_ne_zero 4 hα0
  have hy1_ne : y₀ + 1 ≠ 0 := fun h0 ↦ by
    have h1 : α = -1 :=
      eq_of_sub_eq_three_mul α (by dsimp [y₀] at h0; linear_combination hα - α * h0)
    dsimp [y₀] at h0; rw [h1] at h0
    exact one_ne_zero (eq_of_sub_eq_three_mul (1 : F) (by linear_combination -h0))
  have hχ_x₀ : quadraticChar F x₀ = 1 :=
    (quadraticChar_one_iff_isSquare hx₀_ne).mpr ⟨-1 + α ^ 2 - α ^ 3 + α ^ 4, by rw [← sq, hs₁_sq]⟩
  have hχ_x1 : quadraticChar F (x₀ + 1) = 1 :=
    (quadraticChar_one_iff_isSquare hx1_ne).mpr ⟨-1 + α ^ 2 + α ^ 4, by rw [← sq, hs₂_sq]⟩
  have hχ_y₀ : quadraticChar F y₀ = 1 :=
    (quadraticChar_one_iff_isSquare hy₀_ne).mpr ⟨α ^ 2, by dsimp [y₀]; ring⟩
  have hχ_y1 : quadraticChar F (y₀ + 1) = -1 := by
    rw [← hs₄_sq, quadraticChar_neg_of_odd_deg (by decide : Odd 5) hcard,
      quadraticChar_sq_one' (fun h0 ↦ hy1_ne (by rw [← hs₄_sq, h0]; ring))]
  have hn3 : 3 ≤ 5 := by decide
  have hrel1 : x₀ ^ 2 - y₀ ^ 2 = b₀ * (x₀ ^ 2 * y₀ ^ 2) := eq_of_sub_eq_three_mul
    (α ^ 4 + α ^ 3 - 2 * α ^ 2 + 1) (by
      dsimp [x₀, y₀, b₀]; linear_combination
        (-α ^ 13 - α ^ 12 + α ^ 11 + 3 * α ^ 10 + α ^ 9 - 3 * α ^ 8 - α ^ 7 +
          3 * α ^ 6 - α ^ 5 - 4 * α ^ 4 + α ^ 3 + 4 * α ^ 2 - 3 * α - 3) * hα)
  have heq1 : unitBinomialMap F 240 x₀ - unitBinomialMap F 240 y₀ = b₀ := by
    rw [unitBinomialMap_of_quadraticChar_one_char3 hχ_x₀,
      unitBinomialMap_of_quadraticChar_one_char3 hχ_y₀, show (240 : ℕ) = 3 ^ 5 - 3 by decide,
      pow_inv_cube_eq_inv_sq hn3 hcard hx₀_ne, pow_inv_cube_eq_inv_sq hn3 hcard hy₀_ne]
    field_simp [hx₀_ne, hy₀_ne]; linear_combination hrel1
  have heq2 : unitBinomialMap F 240 (x₀ + 1) - unitBinomialMap F 240 (y₀ + 1) = b₀ := by
    rw [unitBinomialMap_of_quadraticChar_one_char3 hχ_x1,
      unitBinomialMap_of_quadraticChar_neg_one hχ_y1, sub_zero,
      show (240 : ℕ) = 3 ^ 5 - 3 by decide, pow_inv_cube_eq_inv_sq hn3 hcard hx1_ne]
    field_simp [hx1_ne]; linear_combination -hb₀_x1
  have hpos_bc : 0 < boomerangCount (unitBinomialMap F 240) 1 b₀ :=
    (boomerangCount_eq_card _ 1 b₀).symm ▸
      card_pos.mpr ⟨(x₀, y₀), mem_filter.mpr ⟨mem_univ _, heq1, heq2⟩⟩
  have hle_bc :=
    boomerangCount_unitBinomialMap_inv_cube_le_one (by decide : Odd 5) hn3 hcard hb₀_ne
  change boomerangCount (unitBinomialMap F 240) 1 b₀ ≤ 1 at hle_bc
  rw [boomerangSpectrum_eq_card]
  exact card_pos.mpr ⟨b₀, mem_filter.mpr ⟨mem_erase.mpr ⟨hb₀_ne, mem_univ _⟩, by omega⟩⟩

private lemma not_eq_sq_of_eval_zero_of_coeff_one_ne_zero
    {F : Type*} [CommRing F] [IsDomain F] {f : F[X]}
    (hf0 : f.eval 0 = 0) (hf1 : f.coeff 1 ≠ 0) : ∀ g : F[X], f ≠ g ^ 2 := fun g hfg ↦ by
  have hg0 : g.eval 0 = 0 := eq_zero_of_pow_eq_zero (by rw [← eval_pow, ← hfg, hf0])
  rcases X_dvd_iff.mpr (show g.coeff 0 = 0 by rwa [coeff_zero_eq_eval_zero]) with ⟨q, hq⟩
  exact hf1 (by rw [hfg, hq, mul_pow, coeff_X_pow_mul']; simp)

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 5$ over $\mathbb{F}_3$,
the boomerang spectrum multiplicity $\nu_1$ of $F_{3^n - 3}$ is strictly positive. -/
theorem boomerangSpectrum_inv_cube_one_pos
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn5 : 5 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    0 < boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 1 := by
  classical
  by_cases hn_eq5 : n = 5
  · subst hn_eq5; exact boomerangSpectrum_inv_cube_one_pos_card_243 hcard
  have hn7 : 7 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
  have hF2 := ringChar_ne_two_char3 F
  have hq_mon : (X ^ 4 + X ^ 3 - 1 : F[X]).Monic ∧ (X ^ 4 + X ^ 3 - 1 : F[X]).natDegree = 4 := by
    have hlt : (X ^ 3 - 1 : F[X]).natDegree < (X ^ 4 : F[X]).natDegree := by
      have := natDegree_sub_le (X ^ 3 : F[X]) 1
      rw [natDegree_X_pow, natDegree_one] at this; rw [natDegree_X_pow]; omega
    rw [show (X ^ 4 + X ^ 3 - 1 : F[X]) = X ^ 4 + (X ^ 3 - 1) by ring]
    exact ⟨(monic_X_pow 4).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow 4)⟩
  have hp_mon : ∀ c : F, (X ^ 2 + C c : F[X]).Monic ∧ (X ^ 2 + C c : F[X]).natDegree = 2 :=
    fun c ↦ ⟨monic_X_pow_add_C c (by decide), natDegree_X_pow_add_C⟩
  set f₁ : F[X] := X * (X ^ 2 + C 1) * (X ^ 4 + X ^ 3 - 1)
  set f₂ : F[X] := X * (X ^ 2 + C (-1)) * (X ^ 4 + X ^ 3 - 1)
  have hf₁_mon : f₁.Monic := (monic_X.mul (hp_mon 1).1).mul hq_mon.1
  have hf₁_deg : f₁.natDegree = 7 := by
    dsimp [f₁]; rw [(monic_X.mul (hp_mon 1).1).natDegree_mul hq_mon.1,
      monic_X.natDegree_mul (hp_mon 1).1, natDegree_X, (hp_mon 1).2, hq_mon.2]
  have hf₂_mon : f₂.Monic := (monic_X.mul (hp_mon (-1)).1).mul hq_mon.1
  have hf₂_deg : f₂.natDegree = 7 := by
    dsimp [f₂]; rw [(monic_X.mul (hp_mon (-1)).1).natDegree_mul hq_mon.1,
      monic_X.natDegree_mul (hp_mon (-1)).1, natDegree_X, (hp_mon (-1)).2, hq_mon.2]
  have hf₁_nsq : ∀ g : F[X], f₁ ≠ g ^ 2 := not_eq_sq_of_eval_zero_of_coeff_one_ne_zero
    (by simp [f₁])
    (by rw [show f₁ = X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 - X ^ 3 - X by dsimp [f₁]; simp; ring]; simp)
  have hf₂_nsq : ∀ g : F[X], f₂ ≠ g ^ 2 := not_eq_sq_of_eval_zero_of_coeff_one_ne_zero
    (by simp [f₂])
    (by rw [show f₂ = X ^ 7 + X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X by dsimp [f₂]; simp; ring]; simp)
  have hb1 : |(boomerangCharSumOne F : ℝ)| ≤ 6 * Real.sqrt (3 ^ n : ℝ) := by
    have hw := abs_sum_quadraticChar_eval_le_natDegree hF2 hf₁_mon hf₁_nsq 1
    have heq : (∑ x : F, quadraticChar F (1 * f₁.eval x)) = boomerangCharSumOne F := by
      rw [boomerangCharSumOne_eq_sum]; exact sum_congr rfl fun u _ ↦ by simp [f₁, map_mul]
    rw [heq, hf₁_deg, hcard] at hw; norm_num at hw ⊢; exact hw
  have hb2 : |(boomerangCharSumTwo F : ℝ)| ≤ 6 * Real.sqrt (3 ^ n : ℝ) := by
    have hw := abs_sum_quadraticChar_eval_le_natDegree hF2 hf₂_mon hf₂_nsq (-1)
    have heq : (∑ x : F, quadraticChar F ((-1) * f₂.eval x)) = boomerangCharSumTwo F := by
      rw [boomerangCharSumTwo_eq_sum]; refine sum_congr rfl fun u _ ↦ ?_
      rw [show (-1 : F) * f₂.eval u = u * (1 - u ^ 2) * (u ^ 4 + u ^ 3 - 1) by
        dsimp [f₂]; simp; ring, map_mul]
    rw [heq, hf₂_deg, hcard] at hw; norm_num at hw ⊢; exact hw
  have hq2187 : (2187 : ℝ) ≤ (3 ^ n : ℝ) := by
    exact_mod_cast ((show 2187 = 3 ^ 7 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hn7)
  have hsqrt_lt : 18 * Real.sqrt (3 ^ n : ℝ) < (3 ^ n : ℝ) := by
    have hq0 : (0 : ℝ) ≤ (3 ^ n : ℝ) := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 hq0 (by rw [mul_pow, Real.sq_sqrt hq0]; nlinarith)
  have h4 := congrArg (Int.cast (R := ℝ))
    (four_mul_boomerangSpectrum_inv_cube_one hn (by omega) hcard)
  push_cast at h4; have := (abs_le.mp hb1).1; have := (abs_le.mp hb2).1
  exact_mod_cast
    (show (0 : ℝ) < (boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 1 : ℝ) by linarith)

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 5$ over $\mathbb{F}_3$,
the boomerang uniformity of $F_{3^n - 3}$ equals $1$. -/
theorem boomerangUniformity_unitBinomialMap_inv_cube_eq_one
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn5 : 5 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    boomerangUniformity (unitBinomialMap F (3 ^ n - 3)) = 1 := by
  classical
  have hle := boomerangUniformity_unitBinomialMap_inv_cube_le_one hn (by omega) hcard
  obtain ⟨b, hb⟩ := card_pos.mp
    (boomerangSpectrum_eq_card (unitBinomialMap F (3 ^ n - 3)) 1 ▸
      boomerangSpectrum_inv_cube_one_pos hn hn5 hcard)
  rw [mem_filter, mem_erase] at hb
  have hge := hb.2 ▸ boomerangCount_le_boomerangUniformity one_ne_zero hb.1.1
  omega

end BoomerangUniformityInvCube

/-! ### 3. Frobenius Composition and Exponent-Shift Equivalences for $F_r$ -/

section FrobeniusAndShiftEquivalences

/-- Over a finite field $F$, composing $F_r$ with $L_i(x) = x^{p^i}$ for an odd prime $p$ yields
$F_{r p^i}(x)$: $(F_r \circ L_i)(x) = F_{r p^i}(x)$. -/
theorem unitBinomialMap_frobenius_comp
    {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (r i : ℕ) (x : F) :
    unitBinomialMap F r (x ^ (p ^ i)) = unitBinomialMap F (r * p ^ i) x := by
  classical
  have hp_odd : Odd (p ^ i) := Odd.pow (Nat.Prime.odd_of_ne_two Fact.out hp)
  have hχ : quadraticChar F (x ^ (p ^ i)) = quadraticChar F x := by
    rw [map_pow]; by_cases hx0 : x = 0
    · subst hx0; rcases hp_odd with ⟨m, hm⟩; rw [hm, quadraticChar_zero, zero_pow (by omega)]
    · rcases quadraticChar_dichotomy hx0 with h1 | hm1 <;>
        [rw [h1, one_pow]; rw [hm1, hp_odd.neg_one_pow]]
  rw [unitBinomialMap_apply, unitBinomialMap_apply, hχ, ← pow_mul, mul_comm (p ^ i) r]

/-- Over a finite field $F$ of odd characteristic, shifting a positive exponent $r > 0$ by
$(|F| - 1) / 2$ leaves $F_r$ unchanged: $F_{r + (|F| - 1) / 2} = F_r$. -/
theorem unitBinomialMap_add_half_card_sub_one
    {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) {r : ℕ} (hr : 0 < r) :
    unitBinomialMap F (r + (Fintype.card F - 1) / 2) = unitBinomialMap F r := by
  classical
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  funext x; rw [unitBinomialMap_apply, unitBinomialMap_apply]
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_pow (by omega), zero_pow (by omega)]
  · rcases quadraticChar_dichotomy hx0 with h1 | hm1
    · rw [h1, Int.cast_one]
      rcases (quadraticChar_one_iff_isSquare hx0).mp h1 with ⟨a, rfl⟩
      have ha0 : a ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
      have hpow1 : (a * a) ^ ((Fintype.card F - 1) / 2) = 1 := by
        rw [← sq, ← pow_mul, show 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 by omega]
        exact FiniteField.pow_card_sub_one_eq_one a ha0
      rw [pow_add, hpow1, mul_one]
    · rw [hm1, Int.cast_neg, Int.cast_one, add_neg_cancel, mul_zero, mul_zero]

end FrobeniusAndShiftEquivalences

/-! ### 4. Compiling Non-Vacuity Witness for Theorem 2.8(3) -/

section Thm28Part3Witness

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over $\mathbb{F}_7$ (`ZMod 7`) with $r = 4$ and $\alpha = 1$, all hypotheses of
`boomerangCount_unitBinomialMap_two_mul_pow` and `boomerangCount_unitBinomialMap_neg_two_mul_pow`
are jointly satisfied and $\beta_{F_4}(1, \pm 2\alpha^4) = 1$. -/
theorem witness_thm28_part3_inhabited_zmod7 :
    Fintype.card (ZMod 7) % 4 = 3 ∧
      1 < 4 ∧
      Nat.gcd 4 (Fintype.card (ZMod 7) - 1) ∣ 2 ∧
      (∀ b : ZMod 7, b ≠ 0 →
        Set.Subsingleton
          {x : ZMod 7 | x ∈ quadPairSet (ZMod 7) false false ∧ (x + 1) ^ 4 - x ^ 4 = b}) ∧
      (1 : ZMod 7) ∈ quadPairSet (ZMod 7) false false ∧
      ((1 : ZMod 7) + 1) ^ 4 - (1 : ZMod 7) ^ 4 = 1 ∧
      boomerangCount (unitBinomialMap (ZMod 7) 4) 1 (2 * (1 : ZMod 7) ^ 4) = 1 ∧
      boomerangCount (unitBinomialMap (ZMod 7) 4) 1 (-2 * (1 : ZMod 7) ^ 4) = 1 := by
  have hcard4 : Fintype.card (ZMod 7) % 4 = 3 := by rw [ZMod.card]
  have hgcd : Nat.gcd 4 (Fintype.card (ZMod 7) - 1) ∣ 2 := by rw [ZMod.card]; decide
  have hS00_eq : ∀ x : ZMod 7, x ∈ quadPairSet (ZMod 7) false false → x = 1 := fun x hx ↦ by
    rw [mem_quadPairSet, quadSign_false] at hx
    fin_cases x <;> first | rfl | exact absurd hx (by decide)
  have hdiff : ∀ b : ZMod 7, b ≠ 0 → Set.Subsingleton
      {x : ZMod 7 | x ∈ quadPairSet (ZMod 7) false false ∧ (x + 1) ^ 4 - x ^ 4 = b} :=
    fun _ _ _ hx _ hy ↦ (hS00_eq _ hx.1).trans (hS00_eq _ hy.1).symm
  have hα : (1 : ZMod 7) ∈ quadPairSet (ZMod 7) false false := by
    rw [mem_quadPairSet, quadSign_false]; decide
  have hpos := boomerangCount_unitBinomialMap_two_mul_pow hcard4 (by decide) hgcd hdiff hα
    (by decide)
  have hB0001 :
      boomerangQuadCount (ZMod 7) 4 false false false true (2 * (1 : ZMod 7) ^ 4) = 0 := by
    rw [boomerangQuadCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro ⟨x, y⟩ hxy; rw [mem_filter, mem_product] at hxy
    have hx1 := hS00_eq x hxy.1.1; subst hx1
    have h2 := hxy.2.2
    have hy' := (mem_quadPairSet (ZMod 7)).mp hxy.1.2; rw [quadSign_true] at hy'
    rw [unitBinomialMap_apply, unitBinomialMap_apply, hy'.2] at h2
    exact absurd (show ((1 : ZMod 7) + 1) ^ 4 * (1 + (quadraticChar (ZMod 7) (1 + 1) : ZMod 7)) =
      2 * 1 ^ 4 by simpa using h2) (by decide)
  have hneg := boomerangCount_unitBinomialMap_neg_two_mul_pow hcard4 (by decide) hgcd hdiff hα
    (by decide)
  have hb_pos : boomerangCount (unitBinomialMap (ZMod 7) 4) 1 (2 * (1 : ZMod 7) ^ 4) = 1 := by
    rw [hpos.2.2.2.1, hB0001]
  have hb_neg : boomerangCount (unitBinomialMap (ZMod 7) 4) 1 (-2 * (1 : ZMod 7) ^ 4) = 1 :=
    hneg.2.2.2.1.trans (hpos.2.2.2.2.1.symm.trans hb_pos)
  exact ⟨hcard4, by decide, hgcd, hdiff, hα, by decide, hb_pos, hb_neg⟩

end Thm28Part3Witness

end Papers.arxiv_2605_23224
