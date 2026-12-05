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
public import Papers.arxiv_2605_23224.ZhaWangSetup

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2605_23224.BinomialFramework
import Papers.arxiv_2605_23224.Preliminaries
import Papers.arxiv_2605_23224.ZhaWangAPN
import Papers.arxiv_2605_23224.ZhaWangFamilies
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Locally-PN Zha–Wang Binomials with Boomerang Uniformity $0$

This module formalizes Section 4.1 of `arXiv:2605.23224v1` together with its specializations to
the explicit even- and odd-$u$ Zha–Wang exponent families, the Section 6 numerical instances at
$n = 9$ and $n = 11$, and the $n = 1$ ($\mathbb{F}_3$) boundary counterexamples under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_23224.diffPairCount_false_true_zw_eq_one_iff`,
  `Papers.arxiv_2605_23224.diffPairCount_true_false_zw_eq_one_iff`:
  Lemma 4.1 (`DU_lemma r=ZW10`) characterizing $D_{01}(b) = 1$ and $D_{10}(b) = 1$.
* `Papers.arxiv_2605_23224.isLocallyPN_zwBinomial`,
  `Papers.arxiv_2605_23224.differentialUniformity_zwBinomial`,
  `Papers.arxiv_2605_23224.differentialCount_zwBinomial_zero`,
  `Papers.arxiv_2605_23224.boomerangUniformity_zwBinomial`,
  `Papers.arxiv_2605_23224.differentialSpectrum_zwBinomial`,
  `Papers.arxiv_2605_23224.zwBinomial_properties`:
  Theorem 4.2 (`DU_theorem r=3^m-1`).
* `Papers.arxiv_2605_23224.zwEvenBinomial_properties`,
  `Papers.arxiv_2605_23224.zwOddBinomial_properties`: locally-PN and boomerang-uniformity-$0$
  properties for the explicit Proposition 3.3 families appearing in Tables 1 and 2.
* `Papers.arxiv_2605_23224.table_zwBinomial_n_eq_nine`,
  `Papers.arxiv_2605_23224.table_zwBinomial_n_eq_eleven`: explicit realizations of
  $r = 9185$ ($n = 9$) and $r = 74891$ ($n = 11$) via modulo-$(3^n - 1)/2$ invariance.
* `Papers.arxiv_2605_23224.counterexample_zwBinomial_n_eq_one_r_eq_zero`,
  `Papers.arxiv_2605_23224.counterexample_zwBinomial_n_eq_one_r_eq_two`: boundary
  counterexamples at $n = 1$ over $\mathbb{F}_3$.

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 4.1, Lem 4.1 (`\label{DU_lemma r=ZW10}`, `OnAPNexponentsArxiv.tex:924-953`).
* Sec 4.1, Thm 4.2 (`\label{DU_theorem r=3^m-1}`, `OnAPNexponentsArxiv.tex:959-989`).
* Sec 3 / Sec 6, Rem 3.10(iii) & Eq. at `OnAPNexponentsArxiv.tex:1575-1581`:
  `table_zwBinomial_n_eq_nine`, `table_zwBinomial_n_eq_eleven`.

## Formalization notes

Theorem 4.2 requires $n \ge 3$: at $n = 1$ ($\mathbb{F}_3$), `IsZhaWangExponent 1 1 0 (-1)` holds
while $F_0$ is not locally-PN ($\delta_{F_0}(1, 1) = 3$, $\beta_{F_0}(1, 1) \ge 1$), and
`IsZhaWangExponent 1 1 2 3` holds while $F_2$ has $\omega_1 = 3 \ne (3 \cdot 3 - 1)/4 = 2$ and
$\omega_{(3+1)/4} = 3 \ne 1$. Both boundary counterexamples are proved in this module; see also
`Papers/arxiv_2605_23224/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField

section ZhaWangBinomialInternal

private lemma three_pow_mod_two (e : ℕ) : 3 ^ e % 2 = 1 := by rw [Nat.pow_mod]; norm_num

private lemma three_pow_mod_four_of_odd {e : ℕ} (he : Odd e) : 3 ^ e % 4 = 3 := by
  rcases he with ⟨t, rfl⟩; rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

private lemma cast_three_pow_sub_one (e : ℕ) : ((3 ^ e - 1 : ℕ) : ℤ) = (3 : ℤ) ^ e - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow e 3 (by decide))]; push_cast; rfl

private lemma neg_one_pow_half_three_pow_add_one (m : ℕ) (F : Type*) [Ring F] :
    (-1 : F) ^ ((3 ^ m + 1) / 2) = -((-1 : F) ^ m) := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h3 : 3 ^ (j + j) % 4 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
    have hodd : Odd ((3 ^ (j + j) + 1) / 2) :=
      Nat.odd_iff.mpr (by have := three_pow_mod_two (j + j); omega)
    have heven : Even (j + j) := ⟨j, rfl⟩
    simp only [hodd.neg_pow, heven.neg_pow, one_pow]
  · have h3 : 3 ^ (2 * j + 1) % 4 = 3 := three_pow_mod_four_of_odd ⟨j, rfl⟩
    have heven : Even ((3 ^ (2 * j + 1) + 1) / 2) :=
      Nat.even_iff.mpr (by have := three_pow_mod_two (2 * j + 1); omega)
    have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
    simp only [heven.neg_pow, hodd.neg_pow, one_pow, neg_neg]

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

omit [Field F] [CharP F 3] in
private lemma card_mod_four_eq_three_of_odd_n {n : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) : Fintype.card F % 4 = 3 := hcard ▸ three_pow_mod_four_of_odd hn

omit [Fintype F] in
private lemma char_three_two_eq_neg_one : (2 : F) = -1 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3; linear_combination h3

omit [CharP F 3] in
private lemma zw_pow_half_three_pow_add_one_eq_self [DecidableEq F] {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hzw : IsZhaWangExponent m n r k)
    {z : F} (hχz : quadraticChar F z = 1) :
    (z ^ r) ^ ((3 ^ m + 1) / 2) = z ∧ (z ^ ((3 ^ m + 1) / 2)) ^ r = z := by
  have hz : z ≠ 0 := fun h ↦ by simp [h] at hχz
  have hodd_n := odd_of_isZhaWangExponent hzw
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard hodd_n
  have hM : 2 * (Fintype.card F / 2) = Fintype.card F - 1 := by omega
  have hM_eq : (3 : ℤ) ^ n - 1 = 2 * ((Fintype.card F / 2 : ℕ) : ℤ) := by
    have h2 : ((Fintype.card F - 1 : ℕ) : ℤ) = 2 * ((Fintype.card F / 2 : ℕ) : ℤ) := by
      exact_mod_cast hM.symm
    conv_lhs at h2 => rw [hcard, cast_three_pow_sub_one]
    exact h2
  have hm_two : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by
    have := three_pow_mod_two m; omega
  have hmZ : (3 : ℤ) ^ m + 1 = 2 * (((3 ^ m + 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast hm_two.symm
  rcases (isZhaWangExponent_iff m n r k).mp hzw with ⟨heq, _, _, _⟩
  have hexp : ((r * ((3 ^ m + 1) / 2) : ℕ) : ℤ) =
      1 + k * ((Fintype.card F / 2 : ℕ) : ℤ) := by
    have h2 : 2 * ((r * ((3 ^ m + 1) / 2) : ℕ) : ℤ) =
        2 * (1 + k * ((Fintype.card F / 2 : ℕ) : ℤ)) := by
      rw [Nat.cast_mul]; linear_combination heq - (r : ℤ) * hmZ + k * hM_eq
    omega
  have hrc : ringChar F ≠ 2 := by
    rw [ne_eq, FiniteField.even_card_iff_char_two]; omega
  have hpowM : z ^ (Fintype.card F / 2) = 1 := by
    have h := quadraticChar_eq_pow_of_char_ne_two' hrc z
    rw [hχz, Int.cast_one] at h; exact h.symm
  have hmain : z ^ (r * ((3 ^ m + 1) / 2)) = z := by
    rw [← zpow_natCast, hexp, zpow_add₀ hz, zpow_one, mul_comm k _, zpow_mul, zpow_natCast,
      hpowM, one_zpow, mul_one]
  exact ⟨by rw [← pow_mul, hmain], by rw [← pow_mul, mul_comm _ r, hmain]⟩

private lemma unitBinomialMap_sub_on_01 (r : ℕ) {x : F}
    (hx : x ∈ quadPairSet F false true) :
    unitBinomialMap F r (x + 1) - unitBinomialMap F r x = x ^ r := by
  classical
  rw [mem_quadPairSet, quadSign_false, quadSign_true] at hx
  rw [unitBinomialMap_apply, unitBinomialMap_apply, hx.1, hx.2]
  simp only [Int.cast_neg, Int.cast_one, add_neg_cancel, mul_zero, zero_sub]
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  linear_combination -(x ^ r) * h3

private lemma unitBinomialMap_sub_on_10 (r : ℕ) {x : F}
    (hx : x ∈ quadPairSet F true false) :
    unitBinomialMap F r (x + 1) - unitBinomialMap F r x = -((x + 1) ^ r) := by
  classical
  rw [mem_quadPairSet, quadSign_true, quadSign_false] at hx
  rw [unitBinomialMap_apply, unitBinomialMap_apply, hx.1, hx.2]
  simp only [Int.cast_neg, Int.cast_one, add_neg_cancel, mul_zero, sub_zero]
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  linear_combination (x + 1) ^ r * h3

omit [Fintype F] [CharP F 3] in
private lemma neg_pow_half_sub_one (m : ℕ) (b : F) :
    (-b) ^ ((3 ^ m + 1) / 2) - 1 =
      -((-1 : F) ^ m) * (b ^ ((3 ^ m + 1) / 2) + (-1 : F) ^ m) := by
  rw [show (-b : F) = (-1 : F) * b by ring, mul_pow, neg_one_pow_half_three_pow_add_one]
  have hsq : (-1 : F) ^ m * (-1 : F) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc -((-1 : F) ^ m) * b ^ ((3 ^ m + 1) / 2) - 1
      = -((-1 : F) ^ m) * b ^ ((3 ^ m + 1) / 2) - (-1 : F) ^ m * (-1 : F) ^ m := by rw [hsq]
    _ = -((-1 : F) ^ m) * (b ^ ((3 ^ m + 1) / 2) + (-1 : F) ^ m) := by ring

/-- Characterization of $D_{01}(b) = 1$ for a Zha–Wang exponent $r$ over a finite field $F$
of characteristic $3$ and cardinality $3^n$: $D_{01}(b) = 1$ holds if and only if $\chi(b) = 1$
and $\chi(b^{(3^m + 1)/2} + 1) = -1$. -/
theorem diffPairCount_false_true_zw_eq_one_iff [DecidableEq F] {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hzw : IsZhaWangExponent m n r k) (b : F) :
    diffPairCount F r false true b = 1 ↔
      quadraticChar F b = 1 ∧ quadraticChar F (b ^ ((3 ^ m + 1) / 2) + 1) = -1 := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard (odd_of_isZhaWangExponent hzw)
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, gcd_eq_two_of_isZhaWangExponent hzw]
  have hle1 : diffPairCount F r false true b ≤ 1 :=
    (Nat.le_add_right _ _).trans (diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b)
  constructor
  · intro h1; rw [diffPairCount_eq_card] at h1
    rcases card_pos.mp (h1.symm ▸ zero_lt_one) with ⟨x, hx⟩
    rw [mem_filter] at hx
    have hxr : x ^ r = b := (unitBinomialMap_sub_on_01 r hx.1).symm.trans hx.2
    obtain ⟨hχx, hχx1⟩ := (mem_quadPairSet F).mp hx.1
    rw [quadSign_false] at hχx; rw [quadSign_true] at hχx1
    have hbx : b ^ ((3 ^ m + 1) / 2) = x := by
      rw [← hxr, (zw_pow_half_three_pow_add_one_eq_self hcard hzw hχx).1]
    exact ⟨by rw [← hxr, map_pow, hχx, one_pow], by rw [hbx, hχx1]⟩
  · rintro ⟨hχb, hχb1⟩
    set x : F := b ^ ((3 ^ m + 1) / 2)
    have hxr : x ^ r = b := (zw_pow_half_three_pow_add_one_eq_self hcard hzw hχb).2
    have hχx : quadraticChar F x = 1 := by dsimp [x]; rw [map_pow, hχb, one_pow]
    have hx01 : x ∈ quadPairSet F false true :=
      (mem_quadPairSet F).mpr (by rw [quadSign_false, quadSign_true]; exact ⟨hχx, hχb1⟩)
    have hpos : 1 ≤ diffPairCount F r false true b := by
      rw [diffPairCount_eq_card]
      exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨x, mem_filter.mpr
        ⟨hx01, (unitBinomialMap_sub_on_01 r hx01).trans hxr⟩⟩)
    exact le_antisymm hle1 hpos

/-- Characterization of $D_{10}(b) = 1$ for a Zha–Wang exponent $r$ over a finite field $F$
of characteristic $3$ and cardinality $3^n$: $D_{10}(b) = 1$ holds if and only if $\chi(b) = -1$
and $\chi(b^{(3^m + 1)/2} + (-1)^m) = (-1)^m$. -/
theorem diffPairCount_true_false_zw_eq_one_iff [DecidableEq F] {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hzw : IsZhaWangExponent m n r k) (b : F) :
    diffPairCount F r true false b = 1 ↔
      quadraticChar F b = -1 ∧
        quadraticChar F (b ^ ((3 ^ m + 1) / 2) + (-1 : F) ^ m) = (-1 : ℤ) ^ m := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard (odd_of_isZhaWangExponent hzw)
  have hneg1 : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, gcd_eq_two_of_isZhaWangExponent hzw]
  have hle1 : diffPairCount F r true false b ≤ 1 :=
    (Nat.le_add_left _ _).trans (diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b)
  have hchi_rel : ∀ c : F, quadraticChar F ((-c) ^ ((3 ^ m + 1) / 2) - 1) =
      (-1 : ℤ) * (-1 : ℤ) ^ m * quadraticChar F (c ^ ((3 ^ m + 1) / 2) + (-1 : F) ^ m) :=
    fun c ↦ by
    rw [neg_pow_half_sub_one, show -((-1 : F) ^ m) = (-1 : F) * (-1 : F) ^ m by ring,
      map_mul, map_mul, map_pow, hneg1, mul_assoc]
  constructor
  · intro h1; rw [diffPairCount_eq_card] at h1
    rcases card_pos.mp (h1.symm ▸ zero_lt_one) with ⟨x, hx⟩
    rw [mem_filter] at hx
    have hxr : (x + 1) ^ r = -b := by
      have h := (unitBinomialMap_sub_on_10 r hx.1).symm.trans hx.2
      linear_combination -h
    obtain ⟨hχx, hχx1⟩ := (mem_quadPairSet F).mp hx.1
    rw [quadSign_true] at hχx; rw [quadSign_false] at hχx1
    have hχnb : quadraticChar F (-b) = 1 := by rw [← hxr, map_pow, hχx1, one_pow]
    have hχb : quadraticChar F b = -1 := by
      have h := hχnb
      rw [show -b = (-1 : F) * b by ring, map_mul, hneg1] at h; linear_combination -h
    have hbx : (-b) ^ ((3 ^ m + 1) / 2) - 1 = x := by
      rw [← hxr, (zw_pow_half_three_pow_add_one_eq_self hcard hzw hχx1).1]; ring
    have hrel := hchi_rel b
    rw [hbx, hχx] at hrel
    refine ⟨hχb, ?_⟩
    rcases Nat.even_or_odd m with hm | hm
    · simp only [hm.neg_one_pow] at hrel ⊢; omega
    · simp only [hm.neg_one_pow] at hrel ⊢; omega
  · rintro ⟨hχb, hχb1⟩
    set x : F := (-b) ^ ((3 ^ m + 1) / 2) - 1
    have hχnb : quadraticChar F (-b) = 1 := by
      rw [show -b = (-1 : F) * b by ring, map_mul, hneg1, hχb]; ring
    have hxr : -((x + 1) ^ r) = b := by
      rw [show x + 1 = (-b) ^ ((3 ^ m + 1) / 2) by dsimp [x]; ring,
        (zw_pow_half_three_pow_add_one_eq_self hcard hzw hχnb).2, neg_neg]
    have hχx1 : quadraticChar F (x + 1) = 1 := by
      rw [show x + 1 = (-b) ^ ((3 ^ m + 1) / 2) by dsimp [x]; ring, map_pow, hχnb, one_pow]
    have hχx : quadraticChar F x = -1 := by
      dsimp [x]; rw [hchi_rel b, hχb1]
      rcases Nat.even_or_odd m with hm | hm <;> rw [hm.neg_one_pow] <;> norm_num
    have hx10 : x ∈ quadPairSet F true false :=
      (mem_quadPairSet F).mpr (by rw [quadSign_true, quadSign_false]; exact ⟨hχx, hχx1⟩)
    have hpos : 1 ≤ diffPairCount F r true false b := by
      rw [diffPairCount_eq_card]
      exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨x, mem_filter.mpr
        ⟨hx10, (unitBinomialMap_sub_on_10 r hx10).trans hxr⟩⟩)
    exact le_antisymm hle1 hpos

omit [Fintype F] in
private lemma pow_three_pow_add_one_sub_diff {m : ℕ} (x y : F) :
    (x - y) ^ (3 ^ m + 1) - (x + y) ^ (3 ^ m + 1) = x ^ (3 ^ m) * y + x * y ^ (3 ^ m) := by
  rw [pow_succ, pow_succ, sub_pow_char_pow, add_pow_char_pow,
    show (x ^ 3 ^ m - y ^ 3 ^ m) * (x - y) - (x ^ 3 ^ m + y ^ 3 ^ m) * (x + y) =
      -(2 : F) * (x ^ 3 ^ m * y + x * y ^ 3 ^ m) by ring, char_three_two_eq_neg_one, neg_neg,
    one_mul]

private lemma zw_opp_counts_zero_of_diffPairCount_false_false_eq_one
    {m n r : ℕ} {k : ℤ} (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n)
    (hzw : IsZhaWangExponent m n r k) {b : F} (hb : b ≠ 0)
    (h00 : diffPairCount F r false false b = 1) :
    diffPairCount F r false true b = 0 ∧ diffPairCount F r true false b = 0 := by
  classical
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard (odd_of_isZhaWangExponent hzw)
  have hneg1 : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, gcd_eq_two_of_isZhaWangExponent hzw]
  have hrpos := pos_of_isZhaWangExponent_of_three_le hn3 hzw
  obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s := by
    rcases (isZhaWangExponent_iff m n r k).mp hzw with ⟨_, ⟨s, hs⟩, _, _⟩
    exact ⟨s, by omega⟩
  have hspos : 0 < s := by omega
  rw [diffPairCount_eq_card] at h00
  rcases card_pos.mp (h00.symm ▸ zero_lt_one) with ⟨x₀, hx₀⟩
  rw [mem_filter] at hx₀
  obtain ⟨hχx₀, hχx₀1⟩ := (mem_quadPairSet F).mp hx₀.1
  rw [quadSign_false] at hχx₀ hχx₀1
  have hdiff_nb : (x₀ + 1) ^ (2 * s) - x₀ ^ (2 * s) = -b := by
    have hx := hx₀.2
    rw [unitBinomialMap_apply, unitBinomialMap_apply, hχx₀, hχx₀1, Int.cast_one] at hx
    have h2eq : (x₀ + 1) ^ (2 * s) * (1 + (1 : F)) - x₀ ^ (2 * s) * (1 + (1 : F)) =
        (2 : F) * ((x₀ + 1) ^ (2 * s) - x₀ ^ (2 * s)) := by ring
    rw [h2eq, char_three_two_eq_neg_one, neg_one_mul] at hx
    linear_combination -hx
  set t : F := (x₀ + 1) ^ s - x₀ ^ s
  have hfac : t * ((x₀ + 1) ^ s + x₀ ^ s) = -b := by
    dsimp only [t]; rw [← hdiff_nb, two_mul, pow_add, pow_add]; ring
  have ht0 : t ≠ 0 := fun ht ↦ hb (by rw [ht, zero_mul] at hfac; linear_combination hfac)
  have hsum : (x₀ + 1) ^ s + x₀ ^ s = -(b / t) := by
    apply mul_left_cancel₀ ht0; rw [hfac]; field_simp
  have hA : (x₀ + 1) ^ s = b / t - t := by
    have h2 : (2 : F) * (x₀ + 1) ^ s = -(b / t) + t := by
      rw [← hsum]; dsimp only [t]; ring
    rw [char_three_two_eq_neg_one] at h2; linear_combination -h2
  have hC : x₀ ^ s = b / t + t := by
    have h2 : (2 : F) * x₀ ^ s = -(b / t) - t := by
      rw [← hsum]; dsimp only [t]; ring
    rw [char_three_two_eq_neg_one] at h2; linear_combination -h2
  have hx1_eq : (b / t - t) ^ (3 ^ m + 1) = x₀ + 1 := by
    rw [← hA, pow_half_mul_three_pow_add_one hcard hspos hzw (x₀ + 1), hχx₀1, Int.cast_one,
      mul_one]
  have hx0_eq : (b / t + t) ^ (3 ^ m + 1) = x₀ := by
    rw [← hC, pow_half_mul_three_pow_add_one hcard hspos hzw x₀, hχx₀, Int.cast_one, mul_one]
  have h1_alg : (1 : F) = (b / t) ^ (3 ^ m) * t + (b / t) * t ^ (3 ^ m) := by
    calc (1 : F) = (x₀ + 1) - x₀ := by ring
      _ = (b / t - t) ^ (3 ^ m + 1) - (b / t + t) ^ (3 ^ m + 1) := by rw [hx1_eq, hx0_eq]
      _ = (b / t) ^ (3 ^ m) * t + (b / t) * t ^ (3 ^ m) := pow_three_pow_add_one_sub_diff _ _
  have h3m_sub : 3 ^ m - 1 + 1 = 3 ^ m := by have := Nat.one_le_pow m 3 (by decide); omega
  have he_even : 2 * ((3 ^ m - 1) / 2) = 3 ^ m - 1 := by
    have := three_pow_mod_two m; omega
  have he_half : (3 ^ m - 1) / 2 + 1 = (3 ^ m + 1) / 2 := by
    have := three_pow_mod_two m; omega
  set z : F := t ^ ((3 ^ m - 1) / 2)
  have hz0 : z ≠ 0 := pow_ne_zero _ ht0
  set w : F := b ^ ((3 ^ m - 1) / 2) / z
  have hz2 : z ^ 2 = t ^ (3 ^ m - 1) := by dsimp only [z]; rw [← pow_mul, mul_comm, he_even]
  have hw2 : w ^ 2 = b ^ (3 ^ m - 1) / t ^ (3 ^ m - 1) := by
    dsimp only [w]; rw [div_pow, hz2, ← pow_mul, mul_comm _ 2, he_even]
  have hzw_prod : b * (z * w) = b ^ ((3 ^ m + 1) / 2) := by
    dsimp only [w]; rw [mul_div_cancel₀ _ hz0, ← pow_succ', he_half]
  have h1_zw : (1 : F) = b * (z ^ 2 + w ^ 2) := by
    rw [hz2, hw2]
    have htpow : t ^ (3 ^ m - 1) ≠ 0 := pow_ne_zero _ ht0
    have hterm1 : (b / t) ^ (3 ^ m) * t = b * (b ^ (3 ^ m - 1) / t ^ (3 ^ m - 1)) := by
      rw [div_pow]; conv_lhs => rw [← h3m_sub, pow_succ', pow_succ']
      field_simp
    have hterm2 : (b / t) * t ^ (3 ^ m) = b * t ^ (3 ^ m - 1) := by
      conv_lhs => rw [← h3m_sub, pow_succ']; field_simp
    rw [h1_alg, hterm1, hterm2]; ring
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hsq_pos : b ^ ((3 ^ m + 1) / 2) + 1 = b * (z - w) ^ 2 := by
    calc b ^ ((3 ^ m + 1) / 2) + 1
        = b * (z * w) + b * (z ^ 2 + w ^ 2) := by rw [hzw_prod, ← h1_zw]
      _ = b * (z - w) ^ 2 + (3 : F) * b * z * w := by ring
      _ = b * (z - w) ^ 2 := by rw [h3, zero_mul, zero_mul, zero_mul, add_zero]
  have hsq_neg : 1 - b ^ ((3 ^ m + 1) / 2) = b * (z + w) ^ 2 := by
    calc 1 - b ^ ((3 ^ m + 1) / 2)
        = b * (z ^ 2 + w ^ 2) - b * (z * w) := by rw [← h1_zw, hzw_prod]
      _ = b * (z + w) ^ 2 - (3 : F) * b * z * w := by ring
      _ = b * (z + w) ^ 2 := by rw [h3, zero_mul, zero_mul, zero_mul, sub_zero]
  have hle01 : diffPairCount F (2 * s) false true b ≤ 1 :=
    (Nat.le_add_right _ _).trans (diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b)
  have hle10 : diffPairCount F (2 * s) true false b ≤ 1 :=
    (Nat.le_add_left _ _).trans (diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b)
  have h01 : diffPairCount F (2 * s) false true b = 0 := by
    by_contra hne
    have h1 : diffPairCount F (2 * s) false true b = 1 := by omega
    obtain ⟨hχb, hχb1⟩ := (diffPairCount_false_true_zw_eq_one_iff hcard hzw b).mp h1
    rw [hsq_pos, map_mul, hχb, one_mul] at hχb1
    by_cases hzmw : z - w = 0
    · rw [hzmw, zero_pow (by decide), quadraticChar_zero] at hχb1; simp at hχb1
    · rw [quadraticChar_sq_one' hzmw] at hχb1; simp at hχb1
  have h10 : diffPairCount F (2 * s) true false b = 0 := by
    by_contra hne
    have h1 : diffPairCount F (2 * s) true false b = 1 := by omega
    obtain ⟨hχb, hχbm⟩ := (diffPairCount_true_false_zw_eq_one_iff hcard hzw b).mp h1
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_pow, hm.neg_one_pow, one_pow] at hχbm
      rw [hsq_pos, map_mul, hχb] at hχbm
      by_cases hzmw : z - w = 0
      · rw [hzmw, zero_pow (by decide), quadraticChar_zero, mul_zero] at hχbm; simp at hχbm
      · rw [quadraticChar_sq_one' hzmw, mul_one] at hχbm; simp at hχbm
    · rw [hm.neg_pow, hm.neg_one_pow, one_pow] at hχbm
      have hneg_chi : quadraticChar F (1 - b ^ ((3 ^ m + 1) / 2)) = 1 := by
        rw [show 1 - b ^ ((3 ^ m + 1) / 2) = (-1 : F) * (b ^ ((3 ^ m + 1) / 2) + -1) by ring,
          map_mul, hneg1, hχbm]; ring
      rw [hsq_neg, map_mul, hχb] at hneg_chi
      by_cases hzpw : z + w = 0
      · rw [hzpw, zero_pow (by decide), quadraticChar_zero, mul_zero] at hneg_chi; simp at hneg_chi
      · rw [quadraticChar_sq_one' hzpw, mul_one] at hneg_chi; simp at hneg_chi
  exact ⟨h01, h10⟩

private lemma one_lt_of_isZhaWangExponent_of_three_le {m n r : ℕ} {k : ℤ} (hn3 : 3 ≤ n)
    (hzw : IsZhaWangExponent m n r k) : 1 < r := by
  have hrpos := pos_of_isZhaWangExponent_of_three_le hn3 hzw
  rcases (isZhaWangExponent_iff m n r k).mp hzw with ⟨_, ⟨s, hs⟩, _, _⟩
  omega

private lemma zw_locallyPN_core {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    let f := unitBinomialMap F r
    IsLocallyPN f ∧
      (∀ b : F, b ≠ 0 → differentialCount f 1 b ≤ 1) ∧
      differentialUniformity f = (3 ^ n + 1) / 4 ∧
      differentialSpectrum f 0 = (3 ^ n - 3) / 4 := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard (odd_of_isZhaWangExponent hzw)
  have hrpos := pos_of_isZhaWangExponent_of_three_le hn3 hzw
  have hr1 := one_lt_of_isZhaWangExponent_of_three_le hn3 hzw
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, gcd_eq_two_of_isZhaWangExponent hzw]
  have hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b} :=
    fun b hb ↦ subsingleton_diff_pow_quadPairSet_of_isZhaWangExponent hcard hrpos hzw hb
  have hD00_two := diffPairCount_false_false_two_eq_zero_of_isZhaWangExponent hcard hrpos hzw
  have hdisj : ∀ b : F, b ≠ 0 →
      ¬ (diffPairCount F r false false b = 1 ∧
        diffPairCount F r false true b + diffPairCount F r true false b = 1) := by
    classical
    rintro b hb ⟨h00, h0110⟩
    obtain ⟨h01, h10⟩ :=
      zw_opp_counts_zero_of_diffPairCount_false_false_eq_one hcard hn3 hzw hb h00
    omega
  have hmain := isLocallyPN_of_diffPairCount hcard4 hr1 hgcd hdiff hD00_two hdisj
  rwa [hcard] at hmain

/-- For $n \ge 3$ and any Zha–Wang exponent $r$ satisfying `IsZhaWangExponent m n r k`, the unit
binomial $F_r(x) = x^r(1 + \chi(x))$ is locally-PN over any finite field $F$ of characteristic $3$
with $|F| = 3^n$. -/
theorem isLocallyPN_zwBinomial {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    IsLocallyPN (unitBinomialMap F r) :=
  (zw_locallyPN_core hcard hn3 hzw).1

/-- For $n \ge 3$ and any Zha–Wang exponent $r$ satisfying `IsZhaWangExponent m n r k`, the
differential uniformity of $F_r$ on $\mathbb{F}_{3^n}$ equals $(3^n + 1)/4$. -/
theorem differentialUniformity_zwBinomial {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    differentialUniformity (unitBinomialMap F r) = (3 ^ n + 1) / 4 :=
  (zw_locallyPN_core hcard hn3 hzw).2.2.1

omit [CharP F 3] in
/-- For $n \ge 3$ and any Zha–Wang exponent $r$ satisfying `IsZhaWangExponent m n r k`, the
differential count $\delta_{F_r}(1, 0)$ over $\mathbb{F}_{3^n}$ equals $(3^n + 1)/4$. -/
theorem differentialCount_zwBinomial_zero {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    differentialCount (unitBinomialMap F r) 1 0 = (3 ^ n + 1) / 4 := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard (odd_of_isZhaWangExponent hzw)
  have hr1 := one_lt_of_isZhaWangExponent_of_three_le hn3 hzw
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, gcd_eq_two_of_isZhaWangExponent hzw]
  have h := differentialCount_unitBinomialMap_zero hcard4 hr1 hgcd
  rwa [hcard] at h

/-- For $n \ge 3$ and any Zha–Wang exponent $r$ satisfying `IsZhaWangExponent m n r k`, the
boomerang uniformity of $F_r$ on $\mathbb{F}_{3^n}$ is $0$. -/
theorem boomerangUniformity_zwBinomial {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    boomerangUniformity (unitBinomialMap F r) = 0 := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard (odd_of_isZhaWangExponent hzw)
  have hgcd_mem : Nat.gcd r (Fintype.card F - 1) ∈ ({1, 2} : Set ℕ) := by
    simp [hcard, gcd_eq_two_of_isZhaWangExponent hzw]
  exact (boomerangUniformity_eq_zero_iff hcard4 hgcd_mem).mpr
    (zw_locallyPN_core hcard hn3 hzw).2.1

/-- For $n \ge 3$ and any Zha–Wang exponent $r$ satisfying `IsZhaWangExponent m n r k`, $F_r$
has the three-valued differential spectrum $\omega_0 = (3^n - 3)/4$,
$\omega_1 = (3 \cdot 3^n - 1)/4$, $\omega_{(3^n + 1)/4} = 1$, and $\omega_i = 0$ otherwise. -/
theorem differentialSpectrum_zwBinomial {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    let f := unitBinomialMap F r
    differentialSpectrum f 0 = (3 ^ n - 3) / 4 ∧
      differentialSpectrum f 1 = (3 * 3 ^ n - 1) / 4 ∧
      differentialSpectrum f ((3 ^ n + 1) / 4) = 1 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (3 ^ n + 1) / 4 → differentialSpectrum f i = 0 := by
  classical
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard (odd_of_isZhaWangExponent hzw)
  have hcard3 : 3 < Fintype.card F := by
    have h27 : 27 ≤ 3 ^ n :=
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn3
    omega
  have hrpos := pos_of_isZhaWangExponent_of_three_le hn3 hzw
  have hr1 := one_lt_of_isZhaWangExponent_of_three_le hn3 hzw
  have hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    rw [hcard, gcd_eq_two_of_isZhaWangExponent hzw]
  have hspec := differentialSpectrum_of_locallyPN hcard4 hcard3 hr1 hgcd
    (fun b hb ↦ subsingleton_diff_pow_quadPairSet_of_isZhaWangExponent hcard hrpos hzw hb)
    (diffPairCount_false_false_two_eq_zero_of_isZhaWangExponent hcard hrpos hzw)
    (by
      rintro b hb ⟨h00, h0110⟩
      obtain ⟨h01, h10⟩ :=
        zw_opp_counts_zero_of_diffPairCount_false_false_eq_one hcard hn3 hzw hb h00
      omega)
  rwa [hcard] at hspec

/-- Combined locally-PN characterization for a Zha–Wang exponent $r$ with $n \ge 3$: $F_r$ is
locally-PN with $\delta_{F_r} = \delta_{F_r}(1, 0) = (3^n + 1)/4$, boomerang uniformity $0$, and
the three-valued differential spectrum on $\mathbb{F}_{3^n}$. -/
theorem zwBinomial_properties {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    let f := unitBinomialMap F r
    IsLocallyPN f ∧
      differentialUniformity f = (3 ^ n + 1) / 4 ∧
      differentialCount f 1 0 = (3 ^ n + 1) / 4 ∧
      boomerangUniformity f = 0 ∧
      differentialSpectrum f 0 = (3 ^ n - 3) / 4 ∧
      differentialSpectrum f 1 = (3 * 3 ^ n - 1) / 4 ∧
      differentialSpectrum f ((3 ^ n + 1) / 4) = 1 ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (3 ^ n + 1) / 4 → differentialSpectrum f i = 0) :=
  ⟨isLocallyPN_zwBinomial hcard hn3 hzw,
   differentialUniformity_zwBinomial hcard hn3 hzw,
   differentialCount_zwBinomial_zero hcard hn3 hzw,
   boomerangUniformity_zwBinomial hcard hn3 hzw,
   differentialSpectrum_zwBinomial hcard hn3 hzw⟩

end ZhaWangBinomialInternal

/-- Three-valued differential spectrum matching $\omega_0 = (|F| - 3)/4$,
$\omega_1 = (3|F| - 1)/4$, $\omega_{(|F| + 1)/4} = 1$, and $\omega_i = 0$ otherwise. -/
def HasLocallyPNDiffSpectrum {F : Type*} [Field F] [Fintype F] (f : F → F) : Prop :=
  differentialSpectrum f 0 = (Fintype.card F - 3) / 4 ∧
    differentialSpectrum f 1 = (3 * Fintype.card F - 1) / 4 ∧
    differentialSpectrum f ((Fintype.card F + 1) / 4) = 1 ∧
    ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (Fintype.card F + 1) / 4 → differentialSpectrum f i = 0

/-- Definitional unfolding of `HasLocallyPNDiffSpectrum`. -/
theorem hasLocallyPNDiffSpectrum_def {F : Type*} [Field F] [Fintype F] (f : F → F) :
    HasLocallyPNDiffSpectrum f =
      (differentialSpectrum f 0 = (Fintype.card F - 3) / 4 ∧
        differentialSpectrum f 1 = (3 * Fintype.card F - 1) / 4 ∧
        differentialSpectrum f ((Fintype.card F + 1) / 4) = 1 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (Fintype.card F + 1) / 4 → differentialSpectrum f i = 0) := by
  rfl

@[simp, grind =]
theorem hasLocallyPNDiffSpectrum_iff {F : Type*} [Field F] [Fintype F] (f : F → F) :
    HasLocallyPNDiffSpectrum f ↔
      differentialSpectrum f 0 = (Fintype.card F - 3) / 4 ∧
        differentialSpectrum f 1 = (3 * Fintype.card F - 1) / 4 ∧
        differentialSpectrum f ((Fintype.card F + 1) / 4) = 1 ∧
        ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (Fintype.card F + 1) / 4 → differentialSpectrum f i = 0 := by
  exact Iff.rfl

section ExplicitFamiliesAndInvariance

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

private lemma frobenius_bij {K : Type*} [Field K] [Finite K] [CharP K 3] :
    Function.Bijective (fun x : K ↦ x ^ 3) := by
  have hinj : Function.Injective (fun x : K ↦ x ^ 3) := fun x y (h : x ^ 3 = y ^ 3) ↦
    sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [sub_pow_char, h, sub_self]))
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

omit [CharP F 3] in
private lemma unitBinomialMap_three_mul (r : ℕ) (x : F) :
    unitBinomialMap F (3 * r) x = unitBinomialMap F r (x ^ 3) := by
  classical
  have hχ : quadraticChar F (x ^ 3) = quadraticChar F x := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [show x ^ 3 = x * x ^ 2 by ring, map_mul, quadraticChar_sq_one' hx0, mul_one]
  rw [unitBinomialMap_apply, unitBinomialMap_apply, hχ, ← pow_mul, mul_comm 3 r]

private lemma differentialCount_comp_frobenius (f : F → F) (a b : F) :
    differentialCount (fun x : F ↦ f (x ^ 3)) a b = differentialCount f (a ^ 3) b := by
  classical
  rw [differentialCount_eq_card, differentialCount_eq_card]
  refine Finset.card_bij (fun x _ ↦ x ^ 3) ?_
    (fun x₁ _ x₂ _ h ↦ frobenius_bij.1 h) ?_
  · intro x hx; rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, by simpa only [add_pow_char] using hx.2⟩
  · intro y hy; rw [mem_filter] at hy
    obtain ⟨x, rfl⟩ := frobenius_bij.2 y
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, by simpa only [add_pow_char] using hy.2⟩, rfl⟩

private lemma boomerangCount_comp_frobenius (f : F → F) (a b : F) :
    boomerangCount (fun x : F ↦ f (x ^ 3)) a b = boomerangCount f (a ^ 3) b := by
  classical
  rw [boomerangCount_eq_card, boomerangCount_eq_card]
  refine Finset.card_bij (fun xy _ ↦ (xy.1 ^ 3, xy.2 ^ 3)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy; rw [mem_filter] at hxy ⊢
    exact ⟨mem_univ _, by simpa only [add_pow_char] using hxy.2⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    have h' := Prod.ext_iff.mp h
    exact Prod.ext (frobenius_bij.1 h'.1) (frobenius_bij.1 h'.2)
  · intro ⟨u, v⟩ huv; rw [mem_filter] at huv
    obtain ⟨x, rfl⟩ := frobenius_bij.2 u
    obtain ⟨y, rfl⟩ := frobenius_bij.2 v
    exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _, by simpa only [add_pow_char] using huv.2⟩, rfl⟩

private lemma differentialUniformity_comp_frobenius (f : F → F) :
    differentialUniformity (fun x : F ↦ f (x ^ 3)) = differentialUniformity f := by
  have heq : {n : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, differentialCount (fun x ↦ f (x ^ 3)) a b = n} =
      {n : ℕ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, differentialCount f a b = n} := by
    ext n; constructor
    · rintro ⟨a, ha, b, rfl⟩
      exact ⟨a ^ 3, pow_ne_zero 3 ha, b, (differentialCount_comp_frobenius f a b).symm⟩
    · rintro ⟨a', ha', b, rfl⟩
      obtain ⟨a, rfl⟩ := frobenius_bij.2 a'
      exact ⟨a, fun h ↦ ha' (by simp [h]), b, differentialCount_comp_frobenius f a b⟩
  rw [differentialUniformity_def, differentialUniformity_def, heq]

private lemma boomerangUniformity_comp_frobenius (f : F → F) :
    boomerangUniformity (fun x : F ↦ f (x ^ 3)) = boomerangUniformity f := by
  have heq : {n : ℕ | ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧
        boomerangCount (fun x ↦ f (x ^ 3)) a b = n} =
      {n : ℕ | ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ boomerangCount f a b = n} := by
    ext n; constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a ^ 3, b, pow_ne_zero 3 ha, hb, (boomerangCount_comp_frobenius f a b).symm⟩
    · rintro ⟨a', b, ha', hb, rfl⟩
      obtain ⟨a, rfl⟩ := frobenius_bij.2 a'
      exact ⟨a, b, fun h ↦ ha' (by simp [h]), hb, boomerangCount_comp_frobenius f a b⟩
  rw [boomerangUniformity_def, boomerangUniformity_def, heq]

/-- Even-$u$ Zha–Wang binomial family over $\mathbb{F}_{3^n}$: for odd $n$, $1 \le u \le n - 1$
even, $u m \equiv 1 \pmod n$, and $\gcd(m, n) = 1$, $F_r$ with $r = (3^{um} - 1)/(3^m + 1)$ is
locally-PN with $\delta_{F_r} = \delta_{F_r}(1, 0) = (3^n + 1)/4$, $\beta_{F_r} = 0$, and the
three-valued differential spectrum `HasLocallyPNDiffSpectrum`. -/
theorem zwEvenBinomial_properties {m n u : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) (hu1 : 1 ≤ u) (hun : u ≤ n - 1) (hum : u * m ≡ 1 [MOD n])
    (hcop : Nat.Coprime m n) (hueven : Even u) :
    let f := unitBinomialMap F ((3 ^ (u * m) - 1) / (3 ^ m + 1))
    IsLocallyPN f ∧
      differentialUniformity f = (3 ^ n + 1) / 4 ∧
      differentialCount f 1 0 = (3 ^ n + 1) / 4 ∧
      boomerangUniformity f = 0 ∧
      HasLocallyPNDiffSpectrum f := by
  have hn3 : 3 ≤ n := by rcases hueven with ⟨a, rfl⟩; omega
  have h := zwBinomial_properties hcard hn3
    (isZhaWangExponent_zwEven hn hu1 hun hum hcop hueven).2.choose_spec
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [hasLocallyPNDiffSpectrum_iff, hcard]
  exact h.2.2.2.2

/-- Odd-$u$ Zha–Wang binomial family over $\mathbb{F}_{3^n}$: for odd $n \ge 3$,
$1 \le u \le n - 1$ odd, $u m \equiv 1 \pmod n$, and $\gcd(m, n) = 1$, $F_r$ with
$r = \mathrm{zwOddExponent}(m, n, u)$ is locally-PN with
$\delta_{F_r} = \delta_{F_r}(1, 0) = (3^n + 1)/4$, $\beta_{F_r} = 0$, and the three-valued
differential spectrum `HasLocallyPNDiffSpectrum`. -/
theorem zwOddBinomial_properties {m n u : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) (hn3 : 3 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n - 1) (hum : u * m ≡ 1 [MOD n])
    (hcop : Nat.Coprime m n) (huodd : Odd u) :
    let f := unitBinomialMap F (zwOddExponent m n u)
    IsLocallyPN f ∧
      differentialUniformity f = (3 ^ n + 1) / 4 ∧
      differentialCount f 1 0 = (3 ^ n + 1) / 4 ∧
      boomerangUniformity f = 0 ∧
      HasLocallyPNDiffSpectrum f := by
  set r := zwOddExponent m n u
  have hzw := (isZhaWangExponent_three_mul_zwOdd hn hu1 hun hum hcop huodd).2.2.choose_spec
  have h3 := zwBinomial_properties hcard hn3 hzw
  have hfun : unitBinomialMap F (3 * r) = fun x : F ↦ unitBinomialMap F r (x ^ 3) :=
    funext (unitBinomialMap_three_mul r)
  have hdiff1 : ∀ b : F, differentialCount (unitBinomialMap F (3 * r)) 1 b =
      differentialCount (unitBinomialMap F r) 1 b := fun b ↦ by
    rw [hfun, differentialCount_comp_frobenius, one_pow]
  have hspec : ∀ i : ℕ, differentialSpectrum (unitBinomialMap F (3 * r)) i =
      differentialSpectrum (unitBinomialMap F r) i := fun i ↦ by
    rw [differentialSpectrum_eq_card, differentialSpectrum_eq_card]
    simp_rw [hdiff1]
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard hn
  have hloc : IsLocallyPN (unitBinomialMap F r) := by
    rw [isLocallyPN_iff]
    refine ⟨hasDiffEquivOne_unitBinomialMap hcard4 r, fun b hb ↦ ?_⟩
    rw [← hdiff1 b]
    exact (isLocallyPN_iff _).mp h3.1 |>.2 b hb
  have hdu : differentialUniformity (unitBinomialMap F r) = (3 ^ n + 1) / 4 := by
    have hdu3 := h3.2.1; rw [hfun, differentialUniformity_comp_frobenius] at hdu3; exact hdu3
  have hbu : boomerangUniformity (unitBinomialMap F r) = 0 := by
    have hbu3 := h3.2.2.2.1; rw [hfun, boomerangUniformity_comp_frobenius] at hbu3; exact hbu3
  refine ⟨hloc, hdu, ?_, hbu, ?_⟩
  · rw [← hdiff1 0]; exact h3.2.2.1
  · rw [hasLocallyPNDiffSpectrum_iff, hcard]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hspec 0]; exact h3.2.2.2.2.1
    · rw [← hspec 1]; exact h3.2.2.2.2.2.1
    · rw [← hspec ((3 ^ n + 1) / 4)]; exact h3.2.2.2.2.2.2.1
    · intro i hi0 hi1 him; rw [← hspec i]; exact h3.2.2.2.2.2.2.2 i hi0 hi1 him

omit [CharP F 3] in
private lemma unitBinomialMap_add_half_card_sub_one_eq
    (hcard4 : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r) (x : F) :
    unitBinomialMap F (r + (Fintype.card F - 1) / 2) x = unitBinomialMap F r x := by
  classical
  have hrc : ringChar F ≠ 2 := by
    rw [ne_eq, FiniteField.even_card_iff_char_two]; omega
  rw [unitBinomialMap_apply, unitBinomialMap_apply]
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_pow hr.ne', zero_pow (by positivity)]
  rcases quadraticChar_dichotomy hx0 with hχ | hχ
  · have hhalf : x ^ ((Fintype.card F - 1) / 2) = 1 := by
      have hdiv : (Fintype.card F - 1) / 2 = Fintype.card F / 2 := by omega
      have hpow := quadraticChar_eq_pow_of_char_ne_two' hrc x
      rw [hχ, Int.cast_one] at hpow; rw [hdiv, ← hpow]
    rw [pow_add, hhalf, mul_one]
  · rw [hχ, Int.cast_neg, Int.cast_one, add_neg_cancel, mul_zero, mul_zero]

/-- Explicit witness at $n = 9$ over $\mathbb{F}_{3^9}$:
$r = 9185$ satisfies $9185 + (3^9 - 1)/2 = \mathrm{zwOddExponent}(2, 9, 5) = 19026$, so
$x \mapsto x^{19026}$ is APN and $F_{9185}$ is locally-PN with $\delta_{F_{9185}} = (3^9 + 1)/4$,
$\beta_{F_{9185}} = 0$, and the three-valued differential spectrum. -/
theorem table_zwBinomial_n_eq_nine (hcard : Fintype.card F = 3 ^ 9) :
    zwOddExponent 2 9 5 = 9185 + (3 ^ 9 - 1) / 2 ∧
      IsAPN (fun x : F ↦ x ^ 19026) ∧
      let f := unitBinomialMap F 9185
      IsLocallyPN f ∧
        differentialUniformity f = (3 ^ 9 + 1) / 4 ∧
        differentialCount f 1 0 = (3 ^ 9 + 1) / 4 ∧
        boomerangUniformity f = 0 ∧
        differentialSpectrum f 0 = (3 ^ 9 - 3) / 4 ∧
        differentialSpectrum f 1 = (3 * 3 ^ 9 - 1) / 4 ∧
        differentialSpectrum f ((3 ^ 9 + 1) / 4) = 1 ∧
        (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (3 ^ 9 + 1) / 4 → differentialSpectrum f i = 0) := by
  have hexp : zwOddExponent 2 9 5 = 9185 + (3 ^ 9 - 1) / 2 := by
    rw [zwOddExponent_apply]; norm_num
  have hval : zwOddExponent 2 9 5 = 19026 := by
    rw [zwOddExponent_apply]; norm_num
  have hapn : IsAPN (fun x : F ↦ x ^ 19026) := by
    rw [← hval]
    exact isAPN_zwOdd_of_mul_modEq_one (m := 2) (n := 9) (u := 5)
      hcard ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide) ⟨2, rfl⟩
  have hprop := zwOddBinomial_properties (F := F) (m := 2) (n := 9) (u := 5)
    hcard ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) ⟨2, rfl⟩
  have hcard4 : Fintype.card F % 4 = 3 := by rw [hcard]; decide
  have hfeq : unitBinomialMap F 9185 = unitBinomialMap F (zwOddExponent 2 9 5) := funext fun x ↦ by
    rw [hexp, ← hcard]
    exact (unitBinomialMap_add_half_card_sub_one_eq hcard4 (by decide) x).symm
  rw [← hfeq] at hprop
  have hspec := (hasLocallyPNDiffSpectrum_iff _).mp hprop.2.2.2.2
  rw [hcard] at hspec
  exact ⟨hexp, hapn, hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1, hspec⟩

/-- Explicit witness at $n = 11$ over $\mathbb{F}_{3^{11}}$: with $(m, u, n) = (4, 3, 11)$,
$r = 74891$ satisfies $74891 + (3^{11} - 1)/2 = \mathrm{zwOddExponent}(4, 11, 3) = 163464$, so
$x \mapsto x^{163464}$ is APN and $F_{74891}$ is locally-PN with
$\delta_{F_{74891}} = (3^{11} + 1)/4$, $\beta_{F_{74891}} = 0$, and the three-valued differential
spectrum. -/
theorem table_zwBinomial_n_eq_eleven (hcard : Fintype.card F = 3 ^ 11) :
    zwOddExponent 4 11 3 = 74891 + (3 ^ 11 - 1) / 2 ∧
      IsAPN (fun x : F ↦ x ^ 163464) ∧
      let f := unitBinomialMap F 74891
      IsLocallyPN f ∧
        differentialUniformity f = (3 ^ 11 + 1) / 4 ∧
        differentialCount f 1 0 = (3 ^ 11 + 1) / 4 ∧
        boomerangUniformity f = 0 ∧
        differentialSpectrum f 0 = (3 ^ 11 - 3) / 4 ∧
        differentialSpectrum f 1 = (3 * 3 ^ 11 - 1) / 4 ∧
        differentialSpectrum f ((3 ^ 11 + 1) / 4) = 1 ∧
        (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (3 ^ 11 + 1) / 4 → differentialSpectrum f i = 0) := by
  have hexp : zwOddExponent 4 11 3 = 74891 + (3 ^ 11 - 1) / 2 := by
    rw [zwOddExponent_apply]; norm_num
  have hval : zwOddExponent 4 11 3 = 163464 := by
    rw [zwOddExponent_apply]; norm_num
  have hapn : IsAPN (fun x : F ↦ x ^ 163464) := by
    rw [← hval]
    exact isAPN_zwOdd_of_mul_modEq_one (m := 4) (n := 11) (u := 3)
      hcard ⟨5, rfl⟩ (by decide) (by decide) (by decide) (by decide) ⟨1, rfl⟩
  have hprop := zwOddBinomial_properties (F := F) (m := 4) (n := 11) (u := 3)
    hcard ⟨5, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) ⟨1, rfl⟩
  have hcard4 : Fintype.card F % 4 = 3 := by rw [hcard]; decide
  have hfeq :
      unitBinomialMap F 74891 = unitBinomialMap F (zwOddExponent 4 11 3) := funext fun x ↦ by
    rw [hexp, ← hcard]
    exact (unitBinomialMap_add_half_card_sub_one_eq hcard4 (by decide) x).symm
  rw [← hfeq] at hprop
  have hspec := (hasLocallyPNDiffSpectrum_iff _).mp hprop.2.2.2.2
  rw [hcard] at hspec
  exact ⟨hexp, hapn, hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1, hspec⟩

end ExplicitFamiliesAndInvariance

section BoundaryCounterexamples

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Boundary counterexample at $n = 1, r = 0$ over $\mathbb{F}_3 = \mathrm{ZMod}\; 3$:
`IsZhaWangExponent 1 1 0 (-1)` holds, yet $F_0(x) = 1 + \chi(x)$ has $\delta_{F_0}(1, 1) = 3$,
differential uniformity $3 \ne (3^1 + 1)/4$, and $\beta_{F_0} \ge \beta_{F_0}(1, 1) > 0$. -/
theorem counterexample_zwBinomial_n_eq_one_r_eq_zero :
    IsZhaWangExponent 1 1 0 (-1) ∧
      differentialCount (unitBinomialMap (ZMod 3) 0) 1 1 = 3 ∧
      differentialUniformity (unitBinomialMap (ZMod 3) 0) ≠ (3 ^ 1 + 1) / 4 ∧
      boomerangUniformity (unitBinomialMap (ZMod 3) 0) ≠ 0 := by
  refine ⟨(isZhaWangExponent_iff _ _ _ _).mpr
      ⟨by norm_num, Even.zero, ⟨-1, by norm_num⟩, Nat.coprime_one_right 1⟩,
    by simp only [differentialCount_eq_card, unitBinomialMap_apply]; decide, ?_, ?_⟩
  · intro heq
    have hle : 3 ≤ differentialUniformity (unitBinomialMap (ZMod 3) 0) := by
      calc 3 = differentialCount (unitBinomialMap (ZMod 3) 0) 1 1 := by
            simp only [differentialCount_eq_card, unitBinomialMap_apply]; decide
        _ ≤ differentialUniformity (unitBinomialMap (ZMod 3) 0) :=
            differentialCount_le_differentialUniformity one_ne_zero
    omega
  · intro heq
    have hge : 1 ≤ boomerangUniformity (unitBinomialMap (ZMod 3) 0) := by
      calc 1 ≤ boomerangCount (unitBinomialMap (ZMod 3) 0) 1 1 := by
            simp only [boomerangCount_eq_card, unitBinomialMap_apply]; decide
        _ ≤ boomerangUniformity (unitBinomialMap (ZMod 3) 0) :=
            boomerangCount_le_boomerangUniformity one_ne_zero one_ne_zero
    omega

/-- Boundary counterexample at $n = 1, r = 2$ over $\mathbb{F}_3 = \mathrm{ZMod}\; 3$:
`IsZhaWangExponent 1 1 2 3` holds, yet $F_2$ has $\omega_1 = 3 \ne (3 \cdot 3^1 - 1)/4 = 2$ and
$\omega_{(3^1 + 1)/4} = \omega_1 = 3 \ne 1$. -/
theorem counterexample_zwBinomial_n_eq_one_r_eq_two :
    IsZhaWangExponent 1 1 2 3 ∧
      differentialSpectrum (unitBinomialMap (ZMod 3) 2) 1 = 3 ∧
      differentialSpectrum (unitBinomialMap (ZMod 3) 2) 1 ≠ (3 * 3 ^ 1 - 1) / 4 ∧
      differentialSpectrum (unitBinomialMap (ZMod 3) 2) ((3 ^ 1 + 1) / 4) ≠ 1 := by
  have h1 : differentialSpectrum (unitBinomialMap (ZMod 3) 2) 1 = 3 := by
    simp only [differentialSpectrum_eq_card, differentialCount_eq_card, unitBinomialMap_apply]
    decide
  refine ⟨(isZhaWangExponent_iff _ _ _ _).mpr
      ⟨by norm_num, ⟨1, rfl⟩, ⟨1, by norm_num⟩, Nat.coprime_one_right 1⟩,
    h1, by omega, ?_⟩
  rw [show (3 ^ 1 + 1) / 4 = 1 by norm_num, h1]; decide

end BoundaryCounterexamples

end Papers.arxiv_2605_23224
