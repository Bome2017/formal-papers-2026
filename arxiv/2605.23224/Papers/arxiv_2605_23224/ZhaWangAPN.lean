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

public import Papers.arxiv_2605_23224.Defs
public import Papers.arxiv_2605_23224.ZhaWangSetup

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2605_23224.BinomialFramework
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# APN Power Functions from Zha–Wang Exponents and Their Differential Spectra

This module formalizes Theorems 3.1 and 3.2 of `arXiv:2605.23224v1`, together with the Section 4.1
differential helpers on $S_{00}$ and $D_{00}(2)$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_23224.differentialCount_pow_scale`: scaling identity for power maps.
* `Papers.arxiv_2605_23224.differentialCount_pow_primeSubfield_of_isZhaWangExponent`,
  `Papers.arxiv_2605_23224.differentialCount_pow_eq_zero_of_isZhaWangExponent`,
  `Papers.arxiv_2605_23224.differentialCount_pow_eq_two_of_isZhaWangExponent`,
  `Papers.arxiv_2605_23224.isAPN_of_isZhaWangExponent`: Theorem 3.1 (`ZW10_theorem`).
* `Papers.arxiv_2605_23224.differentialSpectrum_of_isZhaWangExponent`:
  Theorem 3.2 (`DS_theorem x^(3^m-1)`).
* `Papers.arxiv_2605_23224.subsingleton_diff_pow_quadPairSet_of_isZhaWangExponent`,
  `Papers.arxiv_2605_23224.card_diff_pow_quadPairSet_le_one`,
  `Papers.arxiv_2605_23224.diffPairCount_false_false_two_eq_zero_of_isZhaWangExponent`:
  differential helpers used for locally-PN binomials in Section 4.1.

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 3, Thm 3.1 (`\label{ZW10_theorem}`, `OnAPNexponentsArxiv.tex:648-662`).
* Sec 3, Thm 3.2 (`\label{DS_theorem x^(3^m-1)}`, `OnAPNexponentsArxiv.tex:670-688`).

## Formalization notes

For $n = 1$ ($\mathbb{F}_3$), `IsZhaWangExponent 1 1 0 (-1)` holds while $x^0 = 1$ has
differential uniformity $3$, and `IsZhaWangExponent 1 1 2 3` holds while $x^2$ is planar
($\delta = 1 \ne 2$); see `Papers/arxiv_2605_23224/ZhaWangFamilies.lean` for those explicit
counterexamples. Thus Theorems 3.1–3.2 require $3 \le n$ (and $0 < r$ in the individual solution
counts of Theorem 3.1).
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField

section ZhaWangAPNInternal

private lemma three_pow_mod_two (e : ℕ) : 3 ^ e % 2 = 1 := by rw [Nat.pow_mod]; norm_num
private lemma even_three_pow_add_one (m : ℕ) : Even (3 ^ m + 1) :=
  Nat.even_iff.mpr (by have := three_pow_mod_two m; omega)
private lemma even_three_pow_sub_one (m : ℕ) : Even (3 ^ m - 1) :=
  Nat.even_iff.mpr (by have := three_pow_mod_two m; omega)
private lemma gcd_three_pow_sub_one_eq_two {m n : ℕ} (hcop : Nat.Coprime m n) :
    Nat.gcd (3 ^ m - 1) (3 ^ n - 1) = 2 := by
  rw [Nat.pow_sub_one_gcd_pow_sub_one, hcop.gcd_eq_one]; norm_num

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

omit [Field F] [CharP F 3] in
private lemma card_mod_four_eq_three_of_odd_n {n : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) : Fintype.card F % 4 = 3 := by
  rcases hn with ⟨t, rfl⟩
  rw [hcard, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

omit [Fintype F] in
private lemma char_three_two_eq_neg_one : (2 : F) = -1 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3; linear_combination h3

omit [Fintype F] in
private lemma two_ne_zero_char3 : (2 : F) ≠ 0 := by
  rw [char_three_two_eq_neg_one]; exact neg_ne_zero.mpr one_ne_zero

omit [Fintype F] [CharP F 3] in
private lemma neg_pow_three_pow_add_one (m : ℕ) (y : F) :
    (-y) ^ (3 ^ m + 1) = y ^ (3 ^ m + 1) := by
  rcases even_three_pow_add_one m with ⟨d, hd⟩
  rw [hd, ← two_mul, pow_mul, neg_sq, ← pow_mul, two_mul, ← hd]

omit [CharP F 3] in
private lemma quadraticChar_pow_of_even [DecidableEq F] {e : ℕ} (he : Even e)
    {z : F} (hz : z ≠ 0) : quadraticChar F (z ^ e) = 1 := by
  rcases he with ⟨d, rfl⟩
  rw [quadraticChar_one_iff_isSquare (pow_ne_zero _ hz)]; exact ⟨z ^ d, by rw [← pow_add]⟩

private lemma diff_pow_eq_zero_iff {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k) (x : F) :
    (x + 1) ^ r - x ^ r = 0 ↔ x = 1 := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s := by
    rcases ((isZhaWangExponent_iff m n r k).mp hzw).2.1 with ⟨s, hs⟩; exact ⟨s, by omega⟩
  have hs : 0 < s := by omega
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by
    subst h1; have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    rw [show (1 : F) + 1 = -1 by linear_combination h3, pow_mul, neg_one_sq, one_pow, one_pow,
      sub_self]⟩
  have hpow_eq : (x + 1) ^ (2 * s) = x ^ (2 * s) := sub_eq_zero.mp h0
  have hsq_eq : ((x + 1) ^ s) ^ 2 = (x ^ s) ^ 2 := by simpa only [pow_mul', sq] using hpow_eq
  have hpow3m : ((x + 1) ^ s) ^ (3 ^ m + 1) = (x ^ s) ^ (3 ^ m + 1) := by
    rcases even_three_pow_add_one m with ⟨t, ht⟩; rw [ht, ← two_mul, pow_mul, pow_mul, hsq_eq]
  rw [pow_half_mul_three_pow_add_one hcard hs hzw (x + 1),
    pow_half_mul_three_pow_add_one hcard hs hzw x] at hpow3m
  by_cases hx0 : x = 0
  · subst hx0; simp [zero_pow (by omega : 2 * s ≠ 0)] at hpow_eq
  by_cases hx1 : x + 1 = 0
  · rw [hx1, zero_pow (by omega : 2 * s ≠ 0)] at hpow_eq
    exact absurd (eq_zero_of_pow_eq_zero hpow_eq.symm) hx0
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  rcases quadraticChar_dichotomy hx1 with hχ1 | hχ1 <;>
    rcases quadraticChar_dichotomy hx0 with hχ0 | hχ0 <;>
    simp only [hχ1, hχ0, Int.cast_one, Int.cast_neg, mul_one, mul_neg] at hpow3m
  · exact absurd (by linear_combination hpow3m : (1 : F) = 0) one_ne_zero
  · linear_combination -hpow3m + x * h3
  · linear_combination hpow3m + x * h3
  · exact absurd (by linear_combination -hpow3m : (1 : F) = 0) one_ne_zero

private lemma diff_pow_eq_one_iff {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k) (x : F) :
    (x + 1) ^ r - x ^ r = 1 ↔ x = 0 := by
  classical
  have hodd_n := odd_of_isZhaWangExponent hzw
  have hcop := ((isZhaWangExponent_iff m n r k).mp hzw).2.2.2
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard hodd_n
  obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s := by
    rcases ((isZhaWangExponent_iff m n r k).mp hzw).2.1 with ⟨s, hs⟩; exact ⟨s, by omega⟩
  have hs : 0 < s := by omega
  refine ⟨fun h1 ↦ by_contra fun hx0 ↦ ?_, by rintro rfl; simp [zero_pow (by omega : 2 * s ≠ 0)]⟩
  have hx1 : x + 1 ≠ 0 := fun h0 ↦ by
    have hxn1 : x = -1 := eq_neg_of_add_eq_zero_left h0
    rw [h0, hxn1, zero_pow (by omega : 2 * s ≠ 0), pow_mul, neg_one_sq, one_pow, zero_sub] at h1
    exact two_ne_zero_char3 (by linear_combination -h1)
  obtain ⟨hu0, hx_eq, hsame_q, hopp_q⟩ := zw_sol_analysis hcard hs hzw one_ne_zero hx0 h1
  set u : F := (x + 1) ^ s - x ^ s
  have hcontra : u ^ 2 = 1 → False := fun hu2 ↦ by
    rw [show (1 : F) / u - u = u⁻¹ * (1 - u ^ 2) by field_simp, hu2, sub_self, mul_zero,
      zero_pow (by positivity : 3 ^ m + 1 ≠ 0), mul_zero] at hx_eq; exact hx0 hx_eq
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hneg1_sq : ∀ {e : ℕ}, Even e → u ^ e + 1 = 0 → False := fun he h ↦ by
    have hχ := quadraticChar_pow_of_even he hu0
    rw [eq_neg_of_add_eq_zero_left h,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4] at hχ
    omega
  rcases quadraticChar_dichotomy hx0 with hχ0 | hχ0 <;>
    rcases quadraticChar_dichotomy hx1 with hχ1 | hχ1
  · have hq := hsame_q (hχ0.trans hχ1.symm)
    rw [hχ0, Int.cast_one, one_mul, one_mul, one_pow] at hq
    have hw1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (u ^ (3 ^ m - 1) - 1) ^ 2 = 0 by
      linear_combination hq - u ^ (3 ^ m - 1) * h3))
    apply hcontra; rcases Nat.eq_zero_or_pos m with rfl | _
    · have hn1 : n = 1 := by simpa using hcop
      subst hn1; simpa [hcard] using FiniteField.pow_card_sub_one_eq_one u hu0
    · exact (pow_eq_one_iff_sq_eq_one_of_gcd_eq_two
        (hcard ▸ gcd_three_pow_sub_one_eq_two hcop) (even_three_pow_sub_one m) hu0).mp hw1
  · have hq := hopp_q (by rw [hχ1, hχ0]); rw [hχ0, Int.cast_one, one_mul, one_pow] at hq
    exact hneg1_sq (even_three_pow_add_one m) (eq_zero_of_pow_eq_zero (show
      (u ^ (3 ^ m + 1) + 1) ^ 2 = 0 by linear_combination hq + u ^ (3 ^ m + 1) * h3))
  · have hq := hopp_q (by rw [hχ1, hχ0]; rfl)
    rw [hχ0, Int.cast_neg, Int.cast_one, one_pow] at hq
    have hv1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (u ^ (3 ^ m + 1) - 1) ^ 2 = 0 by
      linear_combination hq - u ^ (3 ^ m + 1) * h3))
    exact hcontra ((pow_eq_one_iff_sq_eq_one_of_gcd_eq_two (hcard ▸
      gcd_three_pow_add_one_eq_two hodd_n hcop) (even_three_pow_add_one m) hu0).mp hv1)
  · have hq := hsame_q (hχ0.trans hχ1.symm)
    rw [hχ0, Int.cast_neg, Int.cast_one, one_mul, one_pow] at hq
    exact hneg1_sq (even_three_pow_sub_one m) (eq_zero_of_pow_eq_zero (show
      (u ^ (3 ^ m - 1) + 1) ^ 2 = 0 by linear_combination hq + u ^ (3 ^ m - 1) * h3))

private lemma diff_pow_eq_neg_one_iff {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k) (x : F) :
    (x + 1) ^ r - x ^ r = -1 ↔ x = -1 := by
  have hneg : ∀ y : F, (-y) ^ r = y ^ r := fun y ↦ by
    rcases ((isZhaWangExponent_iff m n r k).mp hzw).2.1 with ⟨s, rfl⟩
    rw [← two_mul, pow_mul, neg_sq, ← pow_mul, two_mul]
  have hsub : (x + 1) ^ r - x ^ r = -(((-x - 1) + 1) ^ r - (-x - 1) ^ r) := by
    rw [show (-x - 1) + 1 = -x by ring, show -x - 1 = -(x + 1) by ring, hneg x, hneg (x + 1)]
    ring
  rw [hsub, neg_inj, diff_pow_eq_one_iff hcard hr hzw (-x - 1)]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

private lemma pow_three_pow_add_one_ne_one_of_notMem_bot {m n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hcop : Nat.Coprime m n)
    {b : F} (hb : b ∉ (⊥ : Subfield F)) : b ^ (3 ^ m + 1) - 1 ≠ 0 := fun h0 ↦ by
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ (⊥ : Subfield F).zero_mem)
  have hb2 : b ^ 2 = 1 := (pow_eq_one_iff_sq_eq_one_of_gcd_eq_two
    (hcard ▸ gcd_three_pow_add_one_eq_two hn hcop) (even_three_pow_add_one m) hb0).mp
    (sub_eq_zero.mp h0)
  exact (sq_eq_one_iff.mp hb2).elim
    (fun h ↦ hb (mem_bot_iff_eq_zero_or_one_or_neg_one.mpr (Or.inr (Or.inl h))))
    fun h ↦ hb (mem_bot_iff_eq_zero_or_one_or_neg_one.mpr (Or.inr (Or.inr h)))

private lemma no_sol_of_quadraticChar_eq_one [DecidableEq F] {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k)
    {b : F} (hb : b ∉ (⊥ : Subfield F))
    (hχb : quadraticChar F (b ^ (3 ^ m + 1) - 1) = 1) (x : F) : (x + 1) ^ r - x ^ r ≠ b := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard (odd_of_isZhaWangExponent hzw)
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ (⊥ : Subfield F).zero_mem)
  obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s := by
    rcases ((isZhaWangExponent_iff m n r k).mp hzw).2.1 with ⟨s, hs⟩; exact ⟨s, by omega⟩
  have hs : 0 < s := by omega
  intro heq
  have hx0 : x ≠ 0 := fun h ↦ by
    subst h; rw [zero_add, one_pow, zero_pow (by omega : 2 * s ≠ 0), sub_zero] at heq
    exact hb (mem_bot_iff_eq_zero_or_one_or_neg_one.mpr (Or.inr (Or.inl heq.symm)))
  have hx1 : x + 1 ≠ 0 := fun h0 ↦ by
    have hxn1 : x = -1 := eq_neg_of_add_eq_zero_left h0
    rw [h0, hxn1, zero_pow (by omega : 2 * s ≠ 0), pow_mul, neg_one_sq, one_pow, zero_sub] at heq
    exact hb (mem_bot_iff_eq_zero_or_one_or_neg_one.mpr (Or.inr (Or.inr heq.symm)))
  have hdisc : ¬ IsSquare (1 - b ^ (3 ^ m + 1)) := quadraticChar_neg_one_iff_not_isSquare.mp (by
    rw [show 1 - b ^ (3 ^ m + 1) = (-1) * (b ^ (3 ^ m + 1) - 1) by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hχb]; ring)
  obtain ⟨_, _, hsame_q, hopp_q⟩ := zw_sol_analysis hcard hs hzw hb0 hx0 heq
  have hχx_sq : ((quadraticChar F x : ℤ) : F) ^ 2 = 1 := by
    rcases quadraticChar_dichotomy hx0 with h | h <;> simp [h]
  by_cases hs : quadraticChar F x = quadraticChar F (x + 1)
  · exact hdisc ⟨_, by rw [← sq, (same_sign_quad_iff hχx_sq).mp (by rw [hsame_q hs, mul_zero])]⟩
  · have ho : quadraticChar F (x + 1) = -quadraticChar F x := by
      rcases quadraticChar_dichotomy hx0 with h0 | h0 <;>
        rcases quadraticChar_dichotomy hx1 with h1 | h1 <;> simp [h0, h1] at hs ⊢
    exact hdisc ⟨_, by rw [← sq, (opp_sign_quad_iff _ hχx_sq).mp (hopp_q ho)]⟩

omit [Fintype F] in
private lemma bu_sub_and_add_ne_zero {m : ℕ} {b u σ₁ σ₂ : F}
    (hb3m : b ^ (3 ^ m + 1) - 1 ≠ 0) (hu0 : u ≠ 0) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (heq : σ₂ * (b / u + u) ^ (3 ^ m + 1) = σ₁ * (b / u - u) ^ (3 ^ m + 1) + 1) :
    b / u - u ≠ 0 ∧ b / u + u ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hbu : b = u ^ 2 := by
      have := sub_eq_zero.mp h0; rw [div_eq_iff hu0] at this; linear_combination this
    rw [h0, zero_pow (by positivity : 3 ^ m + 1 ≠ 0), mul_zero, zero_add,
      show b / u + u = (2 : F) * u by linear_combination h0,
      char_three_two_eq_neg_one, neg_one_mul, neg_pow_three_pow_add_one] at heq
    have hpow : u ^ (3 ^ m + 1) = σ₂ := by
      have hm := congrArg (σ₂ * ·) heq; rwa [← mul_assoc, ← sq, hσ₂, one_mul, mul_one] at hm
    exact hb3m (sub_eq_zero.mpr (by rw [hbu, ← pow_mul, mul_comm 2 _, pow_mul, hpow, hσ₂]))
  · have hbu : b = -u ^ 2 := by
      have := eq_neg_of_add_eq_zero_left h0; rw [div_eq_iff hu0] at this; linear_combination this
    rw [h0, zero_pow (by positivity : 3 ^ m + 1 ≠ 0), mul_zero,
      show b / u - u = -(2 : F) * u by linear_combination h0,
      char_three_two_eq_neg_one, show -(-1 : F) * u = u by ring] at heq
    have hpow : u ^ (3 ^ m + 1) = -σ₁ := by
      have hm := congrArg (σ₁ * ·) heq
      rw [mul_zero, mul_add, ← mul_assoc, ← sq, hσ₁, one_mul, mul_one] at hm
      linear_combination -hm
    exact hb3m (sub_eq_zero.mpr (by
      rw [hbu, neg_pow_three_pow_add_one, ← pow_mul, mul_comm 2 _, pow_mul, hpow, neg_sq, hσ₁]))

omit [Fintype F] [CharP F 3] in
private lemma bu_sub_pow_eq_of_symm {m : ℕ} {b u u₀ : F} (hb0 : b ≠ 0) (hu₀ : u₀ ≠ 0)
    (h : u = u₀ ∨ u = -u₀ ∨ u = b / u₀ ∨ u = -(b / u₀)) :
    (b / u - u) ^ (3 ^ m + 1) = (b / u₀ - u₀) ^ (3 ^ m + 1) := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · rw [← neg_pow_three_pow_add_one m (b / -u₀ - -u₀)]; congr 1; field_simp; ring
  · rw [← neg_pow_three_pow_add_one m (b / (b / u₀) - b / u₀)]; congr 1; field_simp; ring
  · congr 1; field_simp; ring

omit [CharP F 3] in
private lemma exists_sign_mul_quadraticChar_eq_one [DecidableEq F] {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hodd : Odd n) {z : F} (hz : z ≠ 0) :
    ∃ (i₀ : Bool) (z₀ : F), z₀ = (quadSign i₀ : F) * z ∧ quadraticChar F z₀ = 1 := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard hodd
  rcases quadraticChar_dichotomy hz with h1 | h1
  · exact ⟨false, z, by simp, h1⟩
  · refine ⟨true, -z, by simp, ?_⟩
    rw [show -z = (-1) * z by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, h1]; ring

private lemma disc_isSquare_of_quadraticChar_eq_neg_one [DecidableEq F] {m n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hodd : Odd n) (hcop : Nat.Coprime m n)
    {b : F} (hb : b ∉ (⊥ : Subfield F)) (hχb : quadraticChar F (b ^ (3 ^ m + 1) - 1) = -1) :
    ∃ δ : F, δ ^ 2 = 1 - b ^ (3 ^ m + 1) := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard hodd
  have h1b : 1 - b ^ (3 ^ m + 1) ≠ 0 := fun h ↦
    pow_three_pow_add_one_ne_one_of_notMem_bot hcard hodd hcop hb (by linear_combination -h)
  have hχ : quadraticChar F (1 - b ^ (3 ^ m + 1)) = 1 := by
    rw [show 1 - b ^ (3 ^ m + 1) = (-1) * (b ^ (3 ^ m + 1) - 1) by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hχb]; ring
  rcases (quadraticChar_one_iff_isSquare h1b).mp hχ with ⟨δ, hδ⟩; exact ⟨δ, by rw [sq, ← hδ]⟩

omit [CharP F 3] in
private lemma quadSign_props [DecidableEq F] {n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hodd : Odd n) (i : Bool) :
    ((quadSign i : F) ^ 2 = 1) ∧ quadraticChar F (quadSign i : F) = quadSign i := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard hodd
  cases i <;> simp [quadraticChar_neg_one_of_card_mod_four_eq_three hcard4]

private lemma quad_sol_exists_witness [DecidableEq F] {m n s : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hzw : IsZhaWangExponent m n (2 * s) k)
    {b u₀ σ₁ σ₂ : F} (x₀ : F) (hb3m : b ^ (3 ^ m + 1) - 1 ≠ 0) (hu₀ : u₀ ≠ 0)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (χ₁ χ₂ : ℤ)
    (hχσ₁ : quadraticChar F σ₁ = χ₁) (hχσ₂ : quadraticChar F σ₂ = χ₂)
    (hx₀ : x₀ = σ₁ * (b / u₀ - u₀) ^ (3 ^ m + 1))
    (hadd : x₀ + 1 = σ₂ * (b / u₀ + u₀) ^ (3 ^ m + 1)) :
    quadraticChar F x₀ = χ₁ ∧ quadraticChar F (x₀ + 1) = χ₂ ∧
      (x₀ + 1) ^ (2 * s) - x₀ ^ (2 * s) = b := by
  obtain ⟨hsub_nz, hadd_nz⟩ := bu_sub_and_add_ne_zero hb3m hu₀ hσ₁ hσ₂ (hx₀ ▸ hadd).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hx₀, map_mul, hχσ₁, quadraticChar_pow_of_even (even_three_pow_add_one m) hsub_nz, mul_one]
  · rw [hadd, map_mul, hχσ₂,
      quadraticChar_pow_of_even (even_three_pow_add_one m) hadd_nz, mul_one]
  · rw [hadd, hx₀, zw_pow_recover hcard hzw hσ₂ hadd_nz, zw_pow_recover hcard hzw hσ₁ hsub_nz]
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have hid : (b / u₀ + u₀) ^ 2 - (b / u₀ - u₀) ^ 2 - b = (3 : F) * b := by field_simp; ring
    rw [h3, zero_mul] at hid; exact sub_eq_zero.mp hid

omit [CharP F 3] in
private lemma quad_root_uniqueness_core [DecidableEq F] {m n e : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hodd_n : Odd n)
    (hgcd : Nat.gcd e (Fintype.card F - 1) = 2) (he : Even e)
    {a b c v₀ u₀ u : F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hv₀_nz : v₀ ≠ 0) (hu₀_nz : u₀ ≠ 0)
    (hu_nz : u ≠ 0) (hχv₀ : quadraticChar F v₀ = 1) (hu₀_pow : u₀ ^ e = v₀)
    (hc_eq : c = a * b ^ e) (i₁ i₀ : Bool)
    (hq₁ : a * (u ^ e) ^ 2 + (quadSign i₁ : F) * (u ^ e) + c = 0)
    (hq₀ : a * v₀ ^ 2 + (quadSign i₀ : F) * v₀ + c = 0) :
    i₁ = i₀ ∧ (b / u - u) ^ (3 ^ m + 1) = (b / u₀ - u₀) ^ (3 ^ m + 1) := by
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard hodd_n; set v : F := u ^ e
  have hi_eq : i₁ = i₀ := by
    by_contra hne
    have hsgn : (quadSign i₁ : F) = -(quadSign i₀ : F) := by
      cases i₁ <;> cases i₀ <;> simp at hne ⊢
    have hnv_quad : a * (-v) ^ 2 + (quadSign i₀ : F) * (-v) + c = 0 := by
      rw [hsgn] at hq₁; linear_combination hq₁
    have hχnv : quadraticChar F (-v) = -1 := by
      rw [show -v = (-1) * v by ring, map_mul,
        quadraticChar_neg_one_of_card_mod_four_eq_three hcard4,
        quadraticChar_pow_of_even he hu_nz]; ring
    rcases vieta_quad_factor ha0 hv₀_nz hnv_quad hq₀ with hnv1 | hnv2
    · rw [hnv1, hχv₀] at hχnv; omega
    · rw [hnv2, hc_eq, mul_div_mul_left _ _ ha0, quadraticChar_div,
        quadraticChar_pow_of_even he hb0, hχv₀, mul_one] at hχnv; omega
  refine ⟨hi_eq, bu_sub_pow_eq_of_symm hb0 hu₀_nz ?_⟩
  subst hi_eq; rcases vieta_quad_factor ha0 hv₀_nz hq₁ hq₀ with hv1 | hv2
  · exact (eq_or_eq_neg_of_pow_eq hgcd he hu_nz hu₀_nz (hv1.trans hu₀_pow.symm)).elim
      Or.inl (Or.inr ∘ Or.inl)
  · have hv_eq : u ^ e = (b / u₀) ^ e := by
      rw [div_pow, hu₀_pow]; change v = _; rw [hv2, hc_eq, mul_div_mul_left _ _ ha0]
    exact (eq_or_eq_neg_of_pow_eq hgcd he hu_nz (div_ne_zero hb0 hu₀_nz) hv_eq).elim
      (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)

private lemma zw_neg_one_disc_setup [DecidableEq F] {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k)
    {b : F} (hb : b ∉ (⊥ : Subfield F)) (hχb : quadraticChar F (b ^ (3 ^ m + 1) - 1) = -1) :
    ∃ s : ℕ, r = 2 * s ∧ 0 < s ∧ Odd n ∧ b ≠ 0 ∧ b ^ (3 ^ m + 1) - 1 ≠ 0 ∧
      ∃ δ : F, δ ^ 2 = 1 - b ^ (3 ^ m + 1) := by
  have hodd_n := odd_of_isZhaWangExponent hzw
  have hzw_p := (isZhaWangExponent_iff m n r k).mp hzw
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ (⊥ : Subfield F).zero_mem)
  have hb3m_ne := pow_three_pow_add_one_ne_one_of_notMem_bot hcard hodd_n hzw_p.2.2.2 hb
  obtain ⟨δ, hδ2⟩ := disc_isSquare_of_quadraticChar_eq_neg_one hcard hodd_n hzw_p.2.2.2 hb hχb
  obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s := by rcases hzw_p.2.1 with ⟨s, hs⟩; exact ⟨s, by omega⟩
  exact ⟨s, rfl, by omega, hodd_n, hb0, hb3m_ne, δ, hδ2⟩

private lemma existsUnique_same_sign_of_quadraticChar_eq_neg_one [DecidableEq F] {m n r : ℕ}
    {k : ℤ} (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r)
    (hzw : IsZhaWangExponent m n r k) {b : F} (hb : b ∉ (⊥ : Subfield F))
    (hχb : quadraticChar F (b ^ (3 ^ m + 1) - 1) = -1) :
    ∃! x : F, (x ∈ quadPairSet F false false ∨ x ∈ quadPairSet F true true) ∧
      (x + 1) ^ r - x ^ r = b := by
  obtain ⟨s, rfl, hs, hodd_n, hb0, hb3m_ne, δ, hδ2⟩ :=
    zw_neg_one_disc_setup hcard hr hzw hb hχb
  have hcop := ((isZhaWangExponent_iff m n (2 * s) k).mp hzw).2.2.2
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso; have hn1 : n = 1 := by simpa using hcop
      exact hb3m_ne (sub_eq_zero.mpr (by
        simpa [hcard, hn1] using FiniteField.pow_card_sub_one_eq_one b hb0))
    · exact hm
  have hgcd_sub : Nat.gcd (3 ^ m - 1) (Fintype.card F - 1) = 2 := by
    rw [hcard]; exact gcd_three_pow_sub_one_eq_two hcop
  set wplus : F := (1 + δ) / b
  have hwplus_quad : b * wplus ^ 2 + (1 : F) * wplus + b ^ (3 ^ m) = 0 :=
    (mul_eq_zero.mp ((same_sign_quad_iff (one_pow 2)).mpr
      (by rw [show b * wplus - 1 = δ by dsimp [wplus]; field_simp; ring, hδ2]))).resolve_left hb0
  have hwplus_nz : wplus ≠ 0 := fun hw0 ↦ by
    rw [hw0] at hwplus_quad; simp [pow_ne_zero _ hb0] at hwplus_quad
  obtain ⟨i₀, w₀, hw₀_def, hχw₀⟩ := exists_sign_mul_quadraticChar_eq_one hcard hodd_n hwplus_nz
  have hw₀_nz : w₀ ≠ 0 := fun h ↦ by simp [h] at hχw₀
  set σ₀ : F := (quadSign i₀ : F)
  obtain ⟨hσ₀_sq, hχσ₀⟩ := quadSign_props (F := F) hcard hodd_n i₀
  have hw₀_quad : b * w₀ ^ 2 + σ₀ * w₀ + b ^ (3 ^ m) = 0 := by
    rw [hw₀_def]; linear_combination σ₀ ^ 2 * hwplus_quad - b ^ (3 ^ m) * hσ₀_sq
  obtain ⟨u₀, hu₀_pow⟩ :=
    (exists_pow_eq_iff_quadraticChar_eq_one hgcd_sub (even_three_pow_sub_one m) hw₀_nz).mpr hχw₀
  have hu₀_nz : u₀ ≠ 0 := fun h ↦ by
    subst h; have : 3 ≤ 3 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm_pos
    rw [zero_pow (by omega : 3 ^ m - 1 ≠ 0)] at hu₀_pow; exact hw₀_nz hu₀_pow.symm
  set x₀ : F := σ₀ * (b / u₀ - u₀) ^ (3 ^ m + 1)
  have hdiff_u₀ : (b / u₀ + u₀) ^ (3 ^ m + 1) - (b / u₀ - u₀) ^ (3 ^ m + 1) = σ₀ := by
    have hsub_m : 3 ^ m - 1 + 1 = 3 ^ m := by have := Nat.one_le_pow m 3 (by decide); omega
    have hpow_sub : ((b / u₀ + u₀) ^ (3 ^ m + 1) - (b / u₀ - u₀) ^ (3 ^ m + 1)) =
        -((b / u₀) ^ (3 ^ m) * u₀ + (b / u₀) * u₀ ^ (3 ^ m)) := by
      rw [pow_succ, pow_succ, add_pow_char_pow, sub_pow_char_pow,
        show ((b / u₀) ^ 3 ^ m + u₀ ^ 3 ^ m) * (b / u₀ + u₀) -
          ((b / u₀) ^ 3 ^ m - u₀ ^ 3 ^ m) * (b / u₀ - u₀) =
          (2 : F) * ((b / u₀) ^ 3 ^ m * u₀ + b / u₀ * u₀ ^ 3 ^ m) by ring,
        char_three_two_eq_neg_one, neg_one_mul]
    have hdiv1 : (b / u₀) ^ (3 ^ m) * u₀ = b ^ (3 ^ m) * w₀⁻¹ := by
      rw [div_pow, div_eq_mul_inv, mul_assoc, ← hu₀_pow]; congr 1
      conv_lhs => rw [← hsub_m, pow_succ, mul_inv_rev, mul_comm u₀⁻¹ _, mul_assoc,
        inv_mul_cancel₀ hu₀_nz, mul_one]
    have hdiv2 : (b / u₀) * u₀ ^ (3 ^ m) = b * w₀ := by
      rw [div_eq_mul_inv, mul_assoc, ← hu₀_pow]; congr 1
      conv_lhs => rw [← hsub_m, pow_succ, mul_comm _ u₀, inv_mul_cancel_left₀ hu₀_nz]
    rw [hpow_sub, hdiv1, hdiv2]
    have hw1 : w₀ * (b ^ (3 ^ m) * w₀⁻¹) = b ^ (3 ^ m) := by
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hw₀_nz, mul_one]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show w₀ * (-(b ^ (3 ^ m) * w₀⁻¹ + b * w₀) - σ₀) = 0 by
      linear_combination -hw₀_quad - hw1)).resolve_left hw₀_nz)
  obtain ⟨h1, h2, hx₀_eq⟩ := quad_sol_exists_witness hcard hzw x₀ hb3m_ne hu₀_nz hσ₀_sq hσ₀_sq
    (quadSign i₀) (quadSign i₀) hχσ₀ hχσ₀ rfl (by
      dsimp only [x₀]; linear_combination -σ₀ * hdiff_u₀ - hσ₀_sq)
  refine ⟨x₀, ⟨by cases i₀ <;> simp [mem_quadPairSet, h1, h2], hx₀_eq⟩, ?_⟩
  rintro x ⟨hx_mem, hx_eq⟩
  obtain ⟨i₁, hχx, hχx1⟩ :
      ∃ i₁ : Bool, quadraticChar F x = quadSign i₁ ∧ quadraticChar F (x + 1) = quadSign i₁ := by
    rcases hx_mem with h | h <;> simp only [mem_quadPairSet] at h
    exacts [⟨false, h.1, h.2⟩, ⟨true, h.1, h.2⟩]
  have hx_nz : x ≠ 0 := fun h ↦ by subst h; cases i₁ <;> simp at hχx
  obtain ⟨hu_nz, hx_formula, hsame_q, _⟩ := zw_sol_analysis hcard hs hzw hb0 hx_nz hx_eq
  have h3m_split : b ^ (3 ^ m) = b * b ^ (3 ^ m - 1) := by
    have : 3 ^ m = 1 + (3 ^ m - 1) := by have := Nat.one_le_pow m 3 (by decide); omega
    conv_lhs => rw [this, pow_add, pow_one]
  obtain ⟨hi_eq, hpow_eq⟩ := quad_root_uniqueness_core (m := m) hcard hodd_n hgcd_sub
    (even_three_pow_sub_one m) hb0 hb0 hw₀_nz hu₀_nz hu_nz hχw₀ hu₀_pow h3m_split i₁ i₀
    (by simpa only [hχx] using hsame_q (hχx.trans hχx1.symm)) hw₀_quad
  subst hi_eq; rw [hχx] at hx_formula; rw [hx_formula, hpow_eq]

private lemma existsUnique_opp_sign_of_quadraticChar_eq_neg_one [DecidableEq F] {m n r : ℕ}
    {k : ℤ} (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r)
    (hzw : IsZhaWangExponent m n r k) {b : F} (hb : b ∉ (⊥ : Subfield F))
    (hχb : quadraticChar F (b ^ (3 ^ m + 1) - 1) = -1) :
    ∃! x : F, (x ∈ quadPairSet F false true ∨ x ∈ quadPairSet F true false) ∧
      (x + 1) ^ r - x ^ r = b := by
  obtain ⟨s, rfl, hs, hodd_n, hb0, hb3m_ne, δ, hδ2⟩ :=
    zw_neg_one_disc_setup hcard hr hzw hb hχb
  have hcop := ((isZhaWangExponent_iff m n (2 * s) k).mp hzw).2.2.2
  have hcard4 := card_mod_four_eq_three_of_odd_n hcard hodd_n
  have hgcd_add : Nat.gcd (3 ^ m + 1) (Fintype.card F - 1) = 2 := by
    rw [hcard]; exact gcd_three_pow_add_one_eq_two hodd_n hcop
  set vplus : F := δ - 1
  have hvplus_quad : vplus ^ 2 - (1 : F) * vplus + b ^ (3 ^ m + 1) = 0 := by
    rw [opp_sign_quad_iff 1 (one_pow 2), show vplus + 1 = δ by dsimp [vplus]; ring, hδ2]
  have hvplus_nz : vplus ≠ 0 := fun hv0 ↦ by
    rw [hv0] at hvplus_quad; simp [pow_ne_zero _ hb0] at hvplus_quad
  obtain ⟨i₀, v₀, hv₀_def, hχv₀⟩ := exists_sign_mul_quadraticChar_eq_one hcard hodd_n hvplus_nz
  have hv₀_nz : v₀ ≠ 0 := fun h ↦ by simp [h] at hχv₀
  set τ₀ : F := (quadSign i₀ : F)
  obtain ⟨hτ₀_sq, hχτ₀⟩ := quadSign_props (F := F) hcard hodd_n i₀
  have hχnτ₀ : quadraticChar F (-τ₀) = quadSign (!i₀) := by
    rw [show -τ₀ = (-1) * τ₀ by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hχτ₀]; cases i₀ <;> simp
  have hv₀_quad : v₀ ^ 2 - τ₀ * v₀ + b ^ (3 ^ m + 1) = 0 := by
    rw [hv₀_def]; linear_combination τ₀ ^ 2 * hvplus_quad - b ^ (3 ^ m + 1) * hτ₀_sq
  obtain ⟨u₀, hu₀_pow⟩ :=
    (exists_pow_eq_iff_quadraticChar_eq_one hgcd_add (even_three_pow_add_one m) hv₀_nz).mpr hχv₀
  have hu₀_nz : u₀ ≠ 0 := fun h ↦ by
    subst h; rw [zero_pow (by positivity : 3 ^ m + 1 ≠ 0)] at hu₀_pow; exact hv₀_nz hu₀_pow.symm
  set x₀ : F := τ₀ * (b / u₀ - u₀) ^ (3 ^ m + 1)
  have hsum_u₀ : (b / u₀ + u₀) ^ (3 ^ m + 1) + (b / u₀ - u₀) ^ (3 ^ m + 1) = -τ₀ := by
    have hpow_add : (b / u₀ + u₀) ^ (3 ^ m + 1) + (b / u₀ - u₀) ^ (3 ^ m + 1) =
        -((b / u₀) ^ (3 ^ m + 1) + u₀ ^ (3 ^ m + 1)) := by
      rw [pow_succ, pow_succ, add_pow_char_pow, sub_pow_char_pow,
        show ((b / u₀) ^ 3 ^ m + u₀ ^ 3 ^ m) * (b / u₀ + u₀) +
          ((b / u₀) ^ 3 ^ m - u₀ ^ 3 ^ m) * (b / u₀ - u₀) =
          (2 : F) * ((b / u₀) ^ (3 ^ m + 1) + u₀ ^ (3 ^ m + 1)) by rw [pow_succ, pow_succ]; ring,
        char_three_two_eq_neg_one, neg_one_mul]
    rw [hpow_add, div_pow, hu₀_pow]
    have hv1 : v₀ * (b ^ (3 ^ m + 1) / v₀) = b ^ (3 ^ m + 1) := mul_div_cancel₀ _ hv₀_nz
    linear_combination (mul_eq_zero.mp (show v₀ * (-(b ^ (3 ^ m + 1) / v₀ + v₀) + τ₀) = 0 by
      linear_combination -hv₀_quad - hv1)).resolve_left hv₀_nz
  obtain ⟨h1, h2, hx₀_eq⟩ := quad_sol_exists_witness hcard hzw x₀ hb3m_ne hu₀_nz hτ₀_sq
    (by rw [neg_sq, hτ₀_sq]) (quadSign i₀) (quadSign (!i₀)) hχτ₀ hχnτ₀ rfl (by
      dsimp only [x₀]; linear_combination τ₀ * hsum_u₀ - hτ₀_sq)
  refine ⟨x₀, ⟨by cases i₀ <;> simp [mem_quadPairSet, h1, h2], hx₀_eq⟩, ?_⟩
  rintro x ⟨hx_mem, hx_eq⟩
  obtain ⟨i₁, hχx, hχx1⟩ : ∃ i₁ : Bool,
      quadraticChar F x = quadSign i₁ ∧ quadraticChar F (x + 1) = quadSign (!i₁) := by
    rcases hx_mem with h | h <;> simp only [mem_quadPairSet] at h
    exacts [⟨false, h.1, h.2⟩, ⟨true, h.1, h.2⟩]
  have hx_nz : x ≠ 0 := fun h ↦ by subst h; cases i₁ <;> simp at hχx
  obtain ⟨hu_nz, hx_formula, _, hopp_q⟩ := zw_sol_analysis hcard hs hzw hb0 hx_nz hx_eq
  set u : F := (x + 1) ^ s - x ^ s
  have hq₁ : 1 * (u ^ (3 ^ m + 1)) ^ 2 + (quadSign (!i₁) : F) * (u ^ (3 ^ m + 1)) +
      b ^ (3 ^ m + 1) = 0 := by
    have hq := hopp_q (by rw [hχx, hχx1]; cases i₁ <;> rfl)
    have hsgn : (quadSign (!i₁) : F) = -(quadSign i₁ : F) := by cases i₁ <;> simp
    rw [hχx] at hq; rw [hsgn]; linear_combination hq
  have hq₀ : 1 * v₀ ^ 2 + (quadSign (!i₀) : F) * v₀ + b ^ (3 ^ m + 1) = 0 := by
    have hsgn : (quadSign (!i₀) : F) = -τ₀ := by cases i₀ <;> simp [τ₀]
    rw [hsgn]; linear_combination hv₀_quad
  obtain ⟨hi_eq', hpow_eq⟩ := quad_root_uniqueness_core (m := m) hcard hodd_n hgcd_add
    (even_three_pow_add_one m) one_ne_zero hb0 hv₀_nz hu₀_nz hu_nz hχv₀ hu₀_pow
    (one_mul _).symm (!i₁) (!i₀) hq₁ hq₀
  have hi_eq : i₁ = i₀ := by
    cases i₁ <;> cases i₀ <;> first | rfl | exact absurd hi_eq' (by decide)
  subst hi_eq; rw [hχx] at hx_formula; rw [hx_formula, hpow_eq]

omit [CharP F 3] in
/-- Power-function differential scaling identity: for any $r \in \mathbb{N}$,
$a \in F^\times$, and $b \in F$, $\delta_{x^r}(a, b) = \delta_{x^r}(1, b / a^r)$. -/
theorem differentialCount_pow_scale (r : ℕ) {a : F} (ha : a ≠ 0) (b : F) :
    differentialCount (fun x : F ↦ x ^ r) a b =
      differentialCount (fun x : F ↦ x ^ r) 1 (b / a ^ r) := by
  classical
  rw [differentialCount_eq_card, differentialCount_eq_card]
  refine Finset.card_bij (fun x _ ↦ x / a) ?_ (fun _ _ _ _ h ↦ (div_left_inj₀ ha).mp h) ?_
  · intro x hx; rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, by
      rw [show x / a + 1 = (x + a) / a by field_simp, div_pow, div_pow, ← sub_div, hx.2]⟩
  · intro y hy; rw [mem_filter] at hy
    refine ⟨y * a, mem_filter.mpr ⟨mem_univ _, ?_⟩, mul_div_cancel_right₀ y ha⟩
    rw [show (y * a + a) ^ r - (y * a) ^ r = ((y + 1) ^ r - y ^ r) * a ^ r by
      rw [show y * a + a = (y + 1) * a by ring, mul_pow, mul_pow, ← sub_mul],
      hy.2, div_mul_cancel₀ b (pow_ne_zero r ha)]

/-- Prime-subfield differential behavior for a Zha–Wang exponent $r > 0$: for $b \in \{0, 1, -1\}$,
the equation $(x + 1)^r - x^r = b$ has the unique solution $x = 1, 0, -1$ respectively, and
$\delta_{x^r}(1, b) = 1$. -/
theorem differentialCount_pow_primeSubfield_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k) :
    (∀ x : F, (x + 1) ^ r - x ^ r = 0 ↔ x = 1) ∧
    (∀ x : F, (x + 1) ^ r - x ^ r = 1 ↔ x = 0) ∧
    (∀ x : F, (x + 1) ^ r - x ^ r = -1 ↔ x = -1) ∧
    differentialCount (fun x : F ↦ x ^ r) 1 0 = 1 ∧
    differentialCount (fun x : F ↦ x ^ r) 1 1 = 1 ∧
    differentialCount (fun x : F ↦ x ^ r) 1 (-1) = 1 := by
  classical
  have h0 := diff_pow_eq_zero_iff (F := F) hcard hr hzw
  have h1 := diff_pow_eq_one_iff (F := F) hcard hr hzw
  have hn1 := diff_pow_eq_neg_one_iff (F := F) hcard hr hzw
  have hcard1 : ∀ c : F, (univ.filter fun x : F ↦ x = c).card = 1 := fun c ↦ by
    rw [show (univ.filter fun x : F ↦ x = c) = {c} from by ext; simp, card_singleton]
  refine ⟨h0, h1, hn1, ?_, ?_, ?_⟩ <;>
    simp only [differentialCount_eq_card, h0, h1, hn1] <;> apply hcard1

/-- Non-prime-subfield case $\chi(b^{3^m+1} - 1) = 1$ for a Zha–Wang exponent $r > 0$:
$(x + 1)^r - x^r = b$ has no solution in $F$ (and hence $\delta_{x^r}(1, b) = 0$). -/
theorem differentialCount_pow_eq_zero_of_isZhaWangExponent [DecidableEq F] {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k)
    {b : F} (hb : b ∉ (⊥ : Subfield F)) (hχb : quadraticChar F (b ^ (3 ^ m + 1) - 1) = 1) :
    (∀ x : F, (x + 1) ^ r - x ^ r ≠ b) ∧ differentialCount (fun x : F ↦ x ^ r) 1 b = 0 := by
  have hno := no_sol_of_quadraticChar_eq_one hcard hr hzw hb hχb
  refine ⟨hno, ?_⟩
  rw [differentialCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun x hx ↦ hno x (mem_filter.mp hx).2

/-- Non-prime-subfield case $\chi(b^{3^m+1} - 1) = -1$ for a Zha–Wang exponent $r > 0$:
$(x + 1)^r - x^r = b$ has exactly two solutions, one in $S_{00} \cup S_{11}$ and the other in
$S_{01} \cup S_{10}$, so $\delta_{x^r}(1, b) = 2$. -/
theorem differentialCount_pow_eq_two_of_isZhaWangExponent [DecidableEq F] {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k)
    {b : F} (hb : b ∉ (⊥ : Subfield F)) (hχb : quadraticChar F (b ^ (3 ^ m + 1) - 1) = -1) :
    (∃! x : F, (x ∈ quadPairSet F false false ∨ x ∈ quadPairSet F true true) ∧
      (x + 1) ^ r - x ^ r = b) ∧
    (∃! x : F, (x ∈ quadPairSet F false true ∨ x ∈ quadPairSet F true false) ∧
      (x + 1) ^ r - x ^ r = b) ∧
    differentialCount (fun x : F ↦ x ^ r) 1 b = 2 := by
  have hsame := existsUnique_same_sign_of_quadraticChar_eq_neg_one hcard hr hzw hb hχb
  have hopp := existsUnique_opp_sign_of_quadraticChar_eq_neg_one hcard hr hzw hb hχb
  refine ⟨hsame, hopp, ?_⟩
  rcases hsame with ⟨x₁, ⟨hx₁_mem, hx₁_eq⟩, hx₁_uniq⟩
  rcases hopp with ⟨x₂, ⟨hx₂_mem, hx₂_eq⟩, hx₂_uniq⟩
  have hne : x₁ ≠ x₂ := by
    rintro rfl
    have hs : quadraticChar F x₁ = quadraticChar F (x₁ + 1) := by
      rcases hx₁_mem with h | h <;> rw [mem_quadPairSet] at h <;> rw [h.1, h.2]
    have ho : quadraticChar F x₁ ≠ quadraticChar F (x₁ + 1) := by
      rcases hx₂_mem with h | h <;> rw [mem_quadPairSet] at h <;> rw [h.1, h.2] <;> decide
    exact ho hs
  rw [differentialCount_eq_card]
  have hset : (univ.filter fun x : F ↦ (x + 1) ^ r - x ^ r = b) = {x₁, x₂} := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun heq ↦ ?_, by rintro (rfl | rfl); exacts [hx₁_eq, hx₂_eq]⟩
    have hx0 : x ≠ 0 := fun h ↦ by
      subst h; have h1 : (1 : F) = b := by simpa [zero_pow hr.ne'] using heq
      exact hb (mem_bot_iff_eq_zero_or_one_or_neg_one.mpr (Or.inr (Or.inl h1.symm)))
    have hx1 : x + 1 ≠ 0 := fun h0 ↦ by
      have hxn1 : x = -1 := eq_neg_of_add_eq_zero_left h0
      rcases ((isZhaWangExponent_iff m n r k).mp hzw).2.1 with ⟨s, hs⟩
      have hn1 : (-1 : F) = b := by
        rwa [h0, hxn1, hs, ← two_mul, zero_pow (by omega), pow_mul, neg_one_sq, one_pow,
          zero_sub] at heq
      exact hb (mem_bot_iff_eq_zero_or_one_or_neg_one.mpr (Or.inr (Or.inr hn1.symm)))
    rcases quadraticChar_dichotomy hx0 with hχ0 | hχ0 <;>
      rcases quadraticChar_dichotomy hx1 with hχ1 | hχ1
    · exact Or.inl (hx₁_uniq x ⟨Or.inl ((mem_quadPairSet F).mpr ⟨hχ0, hχ1⟩), heq⟩)
    · exact Or.inr (hx₂_uniq x ⟨Or.inl ((mem_quadPairSet F).mpr ⟨hχ0, hχ1⟩), heq⟩)
    · exact Or.inr (hx₂_uniq x ⟨Or.inr ((mem_quadPairSet F).mpr ⟨hχ0, hχ1⟩), heq⟩)
    · exact Or.inl (hx₁_uniq x ⟨Or.inr ((mem_quadPairSet F).mpr ⟨hχ0, hχ1⟩), heq⟩)
  rw [hset, card_insert_of_notMem (by simp [hne]), card_singleton]

/-- For any Zha–Wang exponent $r > 0$ and nonzero $b \in F$, the equation $(x + 1)^r - x^r = b$
has at most one solution in $S_{00}$. -/
theorem subsingleton_diff_pow_quadPairSet_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k)
    {b : F} (hb : b ≠ 0) :
    Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b} := by
  classical
  intro x₁ hx₁ x₂ hx₂
  by_cases hbot : b ∈ (⊥ : Subfield F)
  · rcases mem_bot_iff_eq_zero_or_one_or_neg_one.mp hbot with rfl | rfl | rfl
    · exact absurd rfl hb
    · have h0 := (diff_pow_eq_one_iff hcard hr hzw x₁).mp hx₁.2
      have hχ := ((mem_quadPairSet F).mp hx₁.1).1; rw [h0, quadraticChar_zero] at hχ; simp at hχ
    · have hn1 := (diff_pow_eq_neg_one_iff hcard hr hzw x₁).mp hx₁.2
      have hχ := ((mem_quadPairSet F).mp hx₁.1).2
      rw [hn1, neg_add_cancel, quadraticChar_zero] at hχ; simp at hχ
  · have hodd_n := odd_of_isZhaWangExponent hzw
    have hcop := ((isZhaWangExponent_iff m n r k).mp hzw).2.2.2
    rcases quadraticChar_dichotomy
      (pow_three_pow_add_one_ne_one_of_notMem_bot hcard hodd_n hcop hbot) with hχ1 | hχn1
    · exact absurd hx₁.2 (no_sol_of_quadraticChar_eq_one hcard hr hzw hbot hχ1 x₁)
    · rcases existsUnique_same_sign_of_quadraticChar_eq_neg_one hcard hr hzw hbot hχn1 with
        ⟨_, _, huniq⟩
      exact (huniq x₁ ⟨Or.inl hx₁.1, hx₁.2⟩).trans (huniq x₂ ⟨Or.inl hx₂.1, hx₂.2⟩).symm

/-- Finset cardinality form of `subsingleton_diff_pow_quadPairSet_of_isZhaWangExponent`. -/
theorem card_diff_pow_quadPairSet_le_one [DecidableEq F] {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k)
    (b : F) (hb : b ≠ 0) :
    ((quadPairSet F false false).filter fun x : F ↦ (x + 1) ^ r - x ^ r = b).card ≤ 1 := by
  rw [Finset.card_le_one]; intro x₁ hx₁ x₂ hx₂; rw [mem_filter] at hx₁ hx₂
  exact subsingleton_diff_pow_quadPairSet_of_isZhaWangExponent hcard hr hzw hb hx₁ hx₂

/-- For any Zha–Wang exponent $r > 0$, $D_{00}(2) = 0$ for the unit binomial
$F_r(x) = x^r(1 + \chi(x))$. -/
theorem diffPairCount_false_false_two_eq_zero_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k) :
    diffPairCount F r false false 2 = 0 := by
  classical
  rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx; rw [mem_filter] at hx
  have hχx := ((mem_quadPairSet F).mp hx.1).1; have hχx1 := ((mem_quadPairSet F).mp hx.1).2
  have heq := hx.2; rw [unitBinomialMap_apply, unitBinomialMap_apply, hχx, hχx1] at heq
  simp only [quadSign_false, Int.cast_one] at heq
  have hx0 : x = 0 := (diff_pow_eq_one_iff hcard hr hzw x).mp
    (mul_left_cancel₀ two_ne_zero_char3 (by linear_combination heq : (2 : F) * _ = (2 : F) * 1))
  rw [hx0, quadraticChar_zero] at hχx; simp at hχx

private lemma differentialSpectrum_one_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hr : 0 < r) (hzw : IsZhaWangExponent m n r k) :
    differentialSpectrum (fun x : F ↦ x ^ r) 1 = 3 := by
  classical
  have hodd_n := odd_of_isZhaWangExponent hzw
  have hcop := ((isZhaWangExponent_iff m n r k).mp hzw).2.2.2
  have hbot := differentialCount_pow_primeSubfield_of_isZhaWangExponent hcard hr hzw
  rw [differentialSpectrum_eq_card]
  have hfilt : (univ.filter fun b : F ↦
      differentialCount (fun x : F ↦ x ^ r) 1 b = 1) = {0, 1, -1} := by
    ext b; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hb1 ↦ by_contra fun hnot ↦ ?_, by rintro (rfl | rfl | rfl); exacts
      [hbot.2.2.2.1, hbot.2.2.2.2.1, hbot.2.2.2.2.2]⟩
    have hnbot : b ∉ (⊥ : Subfield F) := by rw [mem_bot_iff_eq_zero_or_one_or_neg_one]; exact hnot
    rcases quadraticChar_dichotomy
      (pow_three_pow_add_one_ne_one_of_notMem_bot hcard hodd_n hcop hnbot) with hχ1 | hχn1
    · have := (differentialCount_pow_eq_zero_of_isZhaWangExponent hcard hr hzw hnbot hχ1).2; omega
    · have := (differentialCount_pow_eq_two_of_isZhaWangExponent hcard hr hzw hnbot hχn1).2.2
      omega
  have h1nen1 : (1 : F) ≠ -1 := fun h ↦ two_ne_zero_char3 (by linear_combination h)
  rw [hfilt, card_insert_of_notMem (by simp [zero_ne_one, (neg_ne_zero.mpr one_ne_zero).symm]),
    card_insert_of_notMem (by simp [h1nen1]), card_singleton]

/-- For $n \ge 3$ and any Zha–Wang exponent $r$ satisfying `IsZhaWangExponent m n r k`, the power
function $x \mapsto x^r$ on $\mathbb{F}_{3^n}$ is APN ($\delta_{x^r} = 2$). -/
theorem isAPN_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    IsAPN (fun x : F ↦ x ^ r) := by
  classical
  have hr := pos_of_isZhaWangExponent_of_three_le hn hzw
  have hodd_n : Odd n := odd_of_isZhaWangExponent hzw
  have hcop := ((isZhaWangExponent_iff m n r k).mp hzw).2.2.2
  have hbot := differentialCount_pow_primeSubfield_of_isZhaWangExponent hcard hr hzw
  have hle2 : differentialUniformity (fun x : F ↦ x ^ r) ≤ 2 := by
    rw [differentialUniformity_le_iff]; intro a ha b; rw [differentialCount_pow_scale r ha b]
    generalize b / a ^ r = c
    by_cases hc : c ∈ (⊥ : Subfield F)
    · rcases mem_bot_iff_eq_zero_or_one_or_neg_one.mp hc with rfl | rfl | rfl <;> omega
    · rcases quadraticChar_dichotomy
        (pow_three_pow_add_one_ne_one_of_notMem_bot hcard hodd_n hcop hc) with hχ1 | hχn1
      · rw [(differentialCount_pow_eq_zero_of_isZhaWangExponent hcard hr hzw hc hχ1).2]; omega
      · rw [(differentialCount_pow_eq_two_of_isZhaWangExponent hcard hr hzw hc hχn1).2.2]
  have hw1 := differentialSpectrum_one_of_isZhaWangExponent hcard hr hzw
  have hge2 : 2 ≤ differentialUniformity (fun x : F ↦ x ^ r) := by
    by_contra hlt
    have hsum := sum_mul_differentialSpectrum_eq_card (fun x : F ↦ x ^ r)
    have hcard_ge : 27 ≤ Fintype.card F := hcard ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn
    rcases show differentialUniformity (fun x : F ↦ x ^ r) = 0 ∨
        differentialUniformity (fun x : F ↦ x ^ r) = 1 by omega with h0 | h1
    · rw [h0, sum_range_one] at hsum; omega
    · rw [h1, sum_range_succ, sum_range_one, hw1] at hsum; omega
  rw [isAPN_iff]; omega

/-- For $n \ge 3$ and any Zha–Wang exponent $r$ satisfying `IsZhaWangExponent m n r k`, the
differential spectrum of $F(x) = x^r$ on $\mathbb{F}_{3^n}$ is
$\omega_0 = \omega_2 = (3^n - 3)/2$, $\omega_1 = 3$, and $\omega_i = 0$ for all $i > 2$. -/
theorem differentialSpectrum_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hn : 3 ≤ n) (hzw : IsZhaWangExponent m n r k) :
    differentialSpectrum (fun x : F ↦ x ^ r) 0 = (3 ^ n - 3) / 2 ∧
    differentialSpectrum (fun x : F ↦ x ^ r) 1 = 3 ∧
    differentialSpectrum (fun x : F ↦ x ^ r) 2 = (3 ^ n - 3) / 2 ∧
    ∀ i : ℕ, 2 < i → differentialSpectrum (fun x : F ↦ x ^ r) i = 0 := by
  have hr := pos_of_isZhaWangExponent_of_three_le hn hzw
  have hdu : differentialUniformity (fun x : F ↦ x ^ r) = 2 :=
    (isAPN_iff _).mp (isAPN_of_isZhaWangExponent hcard hn hzw)
  have hw1 := differentialSpectrum_one_of_isZhaWangExponent hcard hr hzw
  have hsum1 := sum_differentialSpectrum_eq_card (fun x : F ↦ x ^ r)
  have hsum2 := sum_mul_differentialSpectrum_eq_card (fun x : F ↦ x ^ r)
  rw [hdu, hcard, sum_range_succ, sum_range_succ, sum_range_one, hw1] at hsum1 hsum2
  exact ⟨by omega, hw1, by omega,
    fun _ hi ↦ differentialSpectrum_eq_zero_of_lt (fun x : F ↦ x ^ r) (hdu ▸ hi)⟩

end ZhaWangAPNInternal

end Papers.arxiv_2605_23224
