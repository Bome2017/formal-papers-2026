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
public import Papers.arxiv_2605_23224.InverseCubeBoomerangBlocks

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2605_23224.BinomialFramework
import Papers.arxiv_2605_23224.InverseCubeDifferential
import Papers.arxiv_2605_23224.Preliminaries
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Exact Boomerang Spectrum Formulas for $F_{3^n - 3}$ in Characteristic $3$

This module formalizes the exact character-sum formulas for the boomerang spectrum multiplicities
$\nu_1$ and $\nu_0$ of $F_{3^n - 3}(x) = x^{3^n - 3}(1 + \chi(x))$ from Theorem 5.5 of
`arXiv:2605.23224v1` over finite fields $F$ of characteristic $3$ and odd degree $n \ge 3$ over
$\mathbb{F}_3$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23224.four_mul_boomerangSpectrum_inv_cube_one`
* `Papers.arxiv_2605_23224.four_mul_boomerangSpectrum_inv_cube_zero`

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 5, Thm 5.5 (`\label{BS_theorem}`, `OnAPNexponentsArxiv.tex:1350-1410`, $\nu_0, \nu_1$).
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField

/-! ### 1. Local Arithmetic and Quadratic-Character Helpers -/

section LocalHelpers

private lemma three_pow_mod_eight_of_odd {n : ℕ} (hn : Odd n) : 3 ^ n % 8 = 3 := by
  rcases hn with ⟨m, rfl⟩; rw [pow_add, pow_one, pow_mul]; norm_num
  induction m with | zero => norm_num | succ _ ih => omega

private lemma odd_quarter_three_pow_add_one {n : ℕ} (hn : Odd n) : Odd ((3 ^ n + 1) / 4) :=
  ⟨(3 ^ n + 1) / 8, by have := three_pow_mod_eight_of_odd hn; omega⟩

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

private lemma gcd_three_pow_sub_three_dvd_two {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    Nat.gcd (3 ^ n - 3) (3 ^ n - 1) ∣ 2 := by
  have := three_pow_mod_eight_of_odd hn; have := one_lt_three_pow_sub_three hn3
  rw [show (2 : ℕ) = (3 ^ n - 1) - (3 ^ n - 3) by omega]
  exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

private lemma gcd_three_pow_sub_one_five {n : ℕ} (hn : Odd n) :
    Nat.gcd (3 ^ n - 1) 5 = 1 := by
  rw [Nat.gcd_comm]; rcases hn with ⟨m, rfl⟩
  have hmod : 3 ^ (2 * m + 1) % 5 = 3 ∨ 3 ^ (2 * m + 1) % 5 = 2 := by
    induction m with | zero => norm_num | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
      rcases ih with h | h <;> [right; left] <;> omega
  have := Nat.one_le_pow (2 * m + 1) 3 (by norm_num); rw [Nat.gcd_rec]
  rcases hmod with h | h
  · rw [show (3 ^ (2 * m + 1) - 1) % 5 = 2 by omega]; decide
  · rw [show (3 ^ (2 * m + 1) - 1) % 5 = 1 by omega]; decide

private lemma ne_zero_of_chi_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} {c : ℤ} (hc : c ≠ 0) (h : quadraticChar F x = c) : x ≠ 0 :=
  fun hx ↦ hc (by rw [hx, quadraticChar_zero] at h; exact h.symm)

private lemma quadraticChar_neg_of_odd_deg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (x : F) :
    quadraticChar F (-x) = -quadraticChar F x := by
  rw [show (-x : F) = (-1 : F) * x by ring, map_mul,
    quadraticChar_neg_one_of_card_mod_four_eq_three (card_mod_four_eq_three_of_char3 hn hcard),
    neg_one_mul]

private lemma sq_pow_quarter_eq_mul_quadraticChar {F : Type*} [Field F] [Fintype F] [CharP F 3]
    [DecidableEq F] {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (a : F) :
    (a ^ ((3 ^ n + 1) / 4)) ^ 2 = a * (quadraticChar F a : F) := by
  have := three_pow_mod_eight_of_odd hn; by_cases ha : a = 0
  · subst ha; simp [show (3 ^ n + 1) / 4 ≠ 0 by omega]
  · rw [← pow_mul, show (3 ^ n + 1) / 4 * 2 = 1 + Fintype.card F / 2 by omega, pow_add, pow_one,
      ← quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne_two_char3 F) a]

private lemma pow_quarter_sq_of_neg {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F]
    {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) {a : F} (ha : quadraticChar F a = -1) :
    (a ^ ((3 ^ n + 1) / 4)) ^ 2 = -a := by
  rw [sq_pow_quarter_eq_mul_quadraticChar hn hcard, ha]; simp

private lemma pow_quarter_sq_of_pos {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F]
    {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) {a : F} (ha : quadraticChar F a = 1) :
    (a ^ ((3 ^ n + 1) / 4)) ^ 2 = a := by
  rw [sq_pow_quarter_eq_mul_quadraticChar hn hcard, ha]; simp

private lemma quadraticChar_pow_quarter {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : Odd n) (a : F) :
    quadraticChar F (a ^ ((3 ^ n + 1) / 4)) = quadraticChar F a := by
  have hodd := odd_quarter_three_pow_add_one hn; rw [map_pow]; by_cases ha : a = 0
  · subst ha; rcases hodd with ⟨m, hm⟩; rw [hm, quadraticChar_zero, zero_pow (by omega)]
  · rcases quadraticChar_dichotomy ha with h1 | hm1 <;>
      [rw [h1, one_pow]; rw [hm1, hodd.neg_one_pow]]

private lemma neg_pow_quarter {F : Type*} [Ring F] {n : ℕ} (hn : Odd n) (a : F) :
    (-a) ^ ((3 ^ n + 1) / 4) = -(a ^ ((3 ^ n + 1) / 4)) :=
  (odd_quarter_three_pow_add_one hn).neg_pow a

private lemma eq_of_sq_eq_of_quadraticChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard4 : Fintype.card F % 4 = 3) {x y : F} (hx0 : x ≠ 0) (hsq : x ^ 2 = y ^ 2)
    (hχ : quadraticChar F x = quadraticChar F y) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | rfl
  · exact h
  · exfalso; have hy0 : y ≠ 0 := fun hy ↦ hx0 (by simp [hy])
    rw [show (-y : F) = (-1 : F) * y by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, neg_one_mul] at hχ
    rcases quadraticChar_dichotomy hy0 with h1 | hm1 <;> omega

private lemma cyclotomic_five_ne_zero {F : Type*} [Field F] [Fintype F] [CharP F 3]
    {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (t : F) :
    t ^ 4 + t ^ 3 + t ^ 2 + t + 1 ≠ 0 := by
  intro h; have ht0 : t ≠ 0 := fun ht ↦ by subst ht; norm_num at h
  have ht1 : t = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (gcd_three_pow_sub_one_five hn ▸
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr
      (hcard ▸ FiniteField.pow_card_sub_one_eq_one t ht0))
      (orderOf_dvd_iff_pow_eq_one.mpr (by linear_combination (t - 1) * h))))
  subst ht1; exact one_ne_zero (eq_of_sub_eq_three_mul (2 : F) (by linear_combination -h))

private lemma one_add_sq_ne_zero_of_odd_deg {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (u : F) : 1 + u ^ 2 ≠ 0 := by
  classical
  intro h
  have hχ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    ⟨u, by linear_combination -h⟩
  rw [quadraticChar_neg_one_of_card_mod_four_eq_three (card_mod_four_eq_three_of_char3 hn hcard)]
    at hχ; exact absurd hχ (by decide)

end LocalHelpers

/-! ### 2. Character-Sum Reduction and Exact Boomerang Spectrum Formulas -/

section SpectrumFormulas

private lemma last_arg_ne_zero_of_quadraticChar_one
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) {y : F}
    (hy_quad : quadraticChar F (y - y ^ 2) = 1) :
    y * (y - y ^ 2) ^ ((3 ^ n + 1) / 4) - (y + 1) ≠ 0 := by
  intro hz
  have hsq : y ^ 2 * (y - y ^ 2) = (y + 1) ^ 2 := by
    rw [← pow_quarter_sq_of_pos hn hcard hy_quad, ← mul_pow, sub_eq_zero.mp hz]
  exact cyclotomic_five_ne_zero hn hcard (-y)
    (eq_of_sub_eq_three_mul (-y) (by linear_combination -hsq))

private lemma sum_filter_chi_eq_neg_one_bij
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (σ : ℤ) (hσ : σ = -1 ∨ σ = 1) (g : F → ℤ) :
    (∑ b ∈ univ.filter (fun b : F ↦ quadraticChar F b = -1), g b) =
      ∑ y ∈ univ.filter (fun y : F ↦ quadraticChar F y = σ), g (-(y ^ 2)) := by
  have hcard4 := card_mod_four_eq_three_of_char3 hn hcard
  set k : ℕ := (3 ^ n + 1) / 4
  refine (Finset.sum_bij (fun y _ ↦ -(y ^ 2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro y hy; rw [mem_filter] at hy ⊢
    exact ⟨mem_univ _, by rw [quadraticChar_neg_of_odd_deg hn hcard,
      quadraticChar_sq_one' (fun h ↦ by rw [h, quadraticChar_zero] at hy; omega)]⟩
  · intro y₁ hy₁ y₂ hy₂ heq; rw [mem_filter] at hy₁ hy₂
    exact eq_of_sq_eq_of_quadraticChar_eq hcard4
      (fun h ↦ by rw [h, quadraticChar_zero] at hy₁; omega)
      (neg_inj.mp heq) (hy₁.2.trans hy₂.2.symm)
  · intro b hb; rw [mem_filter] at hb
    refine ⟨(-(σ : F)) * b ^ k, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rcases hσ with rfl | rfl
      · rw [Int.cast_neg, Int.cast_one, neg_neg, one_mul, quadraticChar_pow_quarter hn, hb.2]
      · rw [Int.cast_one, neg_mul, one_mul, quadraticChar_neg_of_odd_deg hn hcard,
          quadraticChar_pow_quarter hn, hb.2, neg_neg]
    · rcases hσ with rfl | rfl
      · rw [Int.cast_neg, Int.cast_one, neg_neg, one_mul,
          pow_quarter_sq_of_neg hn hcard hb.2, neg_neg]
      · rw [Int.cast_one, neg_mul, one_mul, neg_sq,
          pow_quarter_sq_of_neg hn hcard hb.2, neg_neg]

private lemma eight_mul_indicator_eq_prod_one_add {n : ℕ} (hn1 : n ≤ 1)
    {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hiff : n = 1 ↔ a = 1 ∧ b = 1 ∧ c = 1) :
    8 * (n : ℤ) = (1 + a) * (1 + b) * (1 + c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega

private lemma sum_rational_sub_eq_hyperelliptic
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) :
    (∑ t : F, (1 + quadraticChar F t) * (1 + quadraticChar F (1 - t ^ 2)) *
        quadraticChar F ((t - 1) * (1 - t ^ 2) ^ ((3 ^ n + 1) / 4) - t)) =
      ∑ u : F, (1 + quadraticChar F (1 - u ^ 4)) *
        (1 + quadraticChar F (u * (u ^ 2 + 1))) * quadraticChar F (u ^ 4 + u ^ 3 - 1) := by
  have hcard4 := card_mod_four_eq_three_of_char3 hn hcard
  have hneg1 := quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  set k : ℕ := (3 ^ n + 1) / 4
  let g : F → ℤ := fun t ↦ (1 + quadraticChar F t) * (1 + quadraticChar F (1 - t ^ 2)) *
    quadraticChar F ((t - 1) * (1 - t ^ 2) ^ k - t)
  let h : F → ℤ := fun u ↦ (1 + quadraticChar F (1 - u ^ 4)) *
    (1 + quadraticChar F (u * (u ^ 2 + 1))) * quadraticChar F (u ^ 4 + u ^ 3 - 1)
  change (∑ t : F, g t) = ∑ u : F, h u
  set U : Finset F := ((univ.erase (0 : F)).erase 1).erase (-1)
  have hmem_U : ∀ {z : F}, z ∈ U ↔ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := fun {z} ↦ by
    simp only [U, mem_erase, mem_univ, and_true]; tauto
  have hU_sq_ne : ∀ {z : F}, z ∈ U → 1 - z ^ 2 ≠ 0 := fun {z} hz h0 ↦ by
    rcases hmem_U.mp hz with ⟨_, hz1, hzm1⟩
    rcases sq_eq_one_iff.mp (by linear_combination -h0) with rfl | rfl <;>
      [exact hz1 rfl; exact hzm1 rfl]
  have hU_inv : ∀ {z : F}, z ∈ U → z⁻¹ ∈ U := fun {z} hz ↦ by
    rcases hmem_U.mp hz with ⟨hz0, hz1, hzm1⟩
    exact hmem_U.mpr ⟨inv_ne_zero hz0, fun h1 ↦ hz1 (inv_eq_one.mp h1),
      fun hm1 ↦ hzm1 (by simpa using congrArg Inv.inv hm1)⟩
  have hm11_ne : (-1 : F) ≠ 1 :=
    fun heq ↦ one_ne_zero (eq_of_sub_eq_three_mul (1 : F) (by linear_combination heq))
  have hsum_F3 : ∀ p : F → ℤ, (∑ z : F, p z) = p 0 + p 1 + p (-1) + ∑ z ∈ U, p z := fun p ↦ by
    have := (add_sum_erase univ p (mem_univ (0 : F))).symm
    have := (add_sum_erase (univ.erase (0 : F)) p (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩)).symm
    have := (add_sum_erase ((univ.erase (0 : F)).erase 1) p
      (mem_erase.mpr ⟨hm11_ne, mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩⟩)).symm
    dsimp [U]; omega
  let φ : F → F := fun u ↦ u / (1 + u ^ 2)
  have hφ_mem : ∀ {u : F}, u ∈ U → φ u ∈ U := fun {u} hu ↦ by
    rcases hmem_U.mp hu with ⟨hu0, hu1, hum1⟩
    have hden := one_add_sq_ne_zero_of_odd_deg hn hcard u
    refine hmem_U.mpr ⟨div_ne_zero hu0 hden, fun h1 ↦ hum1 ?_, fun hm1 ↦ hu1 ?_⟩
    · exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero (n := 2)
        (eq_of_sub_eq_three_mul u (by linear_combination -((div_eq_iff hden).mp h1))))
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
        (eq_of_sub_eq_three_mul (-u) (by linear_combination (div_eq_iff hden).mp hm1)))
  have h1_sub_φ_sq : ∀ u : F, 1 - (φ u) ^ 2 = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 := fun u ↦ by
    have hden := one_add_sq_ne_zero_of_odd_deg hn hcard u
    dsimp [φ]; rw [div_pow, div_pow, sub_div' (pow_ne_zero 2 hden), one_mul,
      div_left_inj₀ (pow_ne_zero 2 hden)]
    exact eq_of_sub_eq_three_mul (u ^ 2) (by ring)
  have h2to1 : 2 * (∑ t ∈ U, g t) = ∑ u ∈ U, g (φ u) := by
    have hg_out : ∀ t ∈ U, t ∉ U.image φ → g t = 0 := fun t ht hnot ↦ by
      have ht' := hmem_U.mp ht
      have hχ_neg : quadraticChar F (1 - t ^ 2) = -1 := by
        rcases quadraticChar_dichotomy (hU_sq_ne ht) with h1 | hm1
        · exfalso; apply hnot; rw [mem_image]
          set u₀ : F := ((1 - t ^ 2) ^ k - 1) / t
          have hsq' : (t * u₀ + 1) ^ 2 = 1 - t ^ 2 := by
            rw [show t * u₀ + 1 = (1 - t ^ 2) ^ k by
              dsimp [u₀]; rw [mul_div_cancel₀ _ ht'.1]; ring, pow_quarter_sq_of_pos hn hcard h1]
          have hquad : t * u₀ ^ 2 - u₀ + t = 0 := mul_left_cancel₀ ht'.1
            (eq_of_sub_eq_three_mul (-(t * u₀)) (by linear_combination hsq'))
          refine ⟨u₀, hmem_U.mpr ⟨fun h0 ↦ ht'.1 (by rw [h0] at hquad; simpa using hquad),
            fun h1' ↦ ht'.2.2 (eq_neg_of_add_eq_zero_left
              (eq_of_sub_eq_three_mul t (by rw [h1'] at hquad; linear_combination -hquad))),
            fun hm1' ↦ ht'.2.1 (sub_eq_zero.mp
              (eq_of_sub_eq_three_mul t (by rw [hm1'] at hquad; linear_combination -hquad)))⟩, ?_⟩
          dsimp [φ]; rw [div_eq_iff (one_add_sq_ne_zero_of_odd_deg hn hcard u₀)]
          linear_combination -hquad
        · exact hm1
      dsimp [g]; rw [hχ_neg]; ring
    rw [← sum_subset (image_subset_iff.mpr fun _ hu ↦ hφ_mem hu) hg_out, mul_sum,
      ← sum_fiberwise_of_maps_to (s := U) (t := U.image φ) (g := φ)
        (fun _ hu ↦ mem_image_of_mem φ hu) (fun u ↦ g (φ u))]
    refine sum_congr rfl fun t ht ↦ ?_; rcases mem_image.mp ht with ⟨u, hu, rfl⟩
    have hu' := hmem_U.mp hu; have hden_u := one_add_sq_ne_zero_of_odd_deg hn hcard u
    have hfib : U.filter (fun v ↦ φ v = φ u) = {u, u⁻¹} := by
      ext v; simp only [mem_filter, mem_insert, mem_singleton]; refine ⟨fun ⟨_, heq⟩ ↦ ?_, ?_⟩
      · dsimp [φ] at heq
        rw [div_eq_div_iff (one_add_sq_ne_zero_of_odd_deg hn hcard v) hden_u] at heq
        rcases mul_eq_zero.mp (show (v - u) * (1 - u * v) = 0 by linear_combination heq)
          with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h2).symm)
      · rintro (rfl | rfl)
        · exact ⟨hu, rfl⟩
        · refine ⟨hU_inv hu, ?_⟩; dsimp [φ]
          rw [div_eq_div_iff (one_add_sq_ne_zero_of_odd_deg hn hcard u⁻¹) hden_u]
          field_simp [hu'.1]; ring
    have hne_inv : u ≠ u⁻¹ := fun heq ↦ hU_sq_ne hu (by
      have hsq : u ^ 2 = 1 := by rw [sq, ← inv_mul_cancel₀ hu'.1]; nth_rw 1 [heq]
      linear_combination -hsq)
    rw [show (∑ v ∈ U.filter (fun v ↦ φ v = φ u), g (φ v)) =
        ∑ _v ∈ ({u, u⁻¹} : Finset F), g (φ u) from
      hfib ▸ sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2], sum_pair hne_inv]; ring
  have hu4_ne : ∀ {u : F}, u ∈ U → 1 - u ^ 4 ≠ 0 := fun {u} hu ↦ by
    rw [show 1 - u ^ 4 = (1 - u ^ 2) * (1 + u ^ 2) by ring]
    exact mul_ne_zero (hU_sq_ne hu) (one_add_sq_ne_zero_of_odd_deg hn hcard u)
  have hgφ_sum : (∑ u ∈ U, g (φ u)) = 2 * ∑ u ∈ U, h u := by
    let p : F → ℤ := fun u ↦ (1 + quadraticChar F (u * (u ^ 2 + 1))) *
      (if quadraticChar F (1 - u ^ 4) = 1 then quadraticChar F (u ^ 4 + u ^ 3 - 1)
       else -quadraticChar F (u ^ 4 - u - 1))
    have hterm : ∀ u ∈ U, g (φ u) = 2 * p u := fun u hu ↦ by
      have hden := one_add_sq_ne_zero_of_odd_deg hn hcard u
      set w : F := (1 - u ^ 2) / (1 + u ^ 2)
      have hw_ne : w ≠ 0 := div_ne_zero (hU_sq_ne hu) hden
      have hχw : quadraticChar F w = quadraticChar F (1 - u ^ 4) := by
        dsimp [w]
        rw [quadraticChar_div, ← map_mul, show (1 - u ^ 2) * (1 + u ^ 2) = 1 - u ^ 4 by ring]
      have h1sq : quadraticChar F (1 - (φ u) ^ 2) = 1 := by
        rw [h1_sub_φ_sq, quadraticChar_sq_one' hw_ne]
      have hpow_k : (1 - (φ u) ^ 2) ^ k = w * (quadraticChar F (1 - u ^ 4) : F) := by
        refine eq_of_sq_eq_of_quadraticChar_eq hcard4
          (pow_ne_zero k (h1_sub_φ_sq u ▸ pow_ne_zero 2 hw_ne)) ?_ ?_
        · rw [pow_quarter_sq_of_pos hn hcard h1sq, h1_sub_φ_sq, mul_pow]
          rcases quadraticChar_dichotomy (hu4_ne hu) with hc | hc <;> simp [hc, w]
        · rw [quadraticChar_pow_quarter hn, h1sq]
          rcases quadraticChar_dichotomy (hu4_ne hu) with hc | hc <;>
            simp [hc, quadraticChar_neg_of_odd_deg hn hcard, hχw]
      have hχφ : quadraticChar F (φ u) = quadraticChar F (u * (u ^ 2 + 1)) := by
        dsimp [φ]; rw [quadraticChar_div, ← map_mul, add_comm (1 : F) (u ^ 2)]
      have hφ_m1 : φ u - 1 = -(u + 1) ^ 2 / (1 + u ^ 2) := by
        dsimp [φ]; rw [div_sub_one hden, div_left_inj₀ hden]
        exact eq_of_sub_eq_three_mul u (by ring)
      dsimp [g, p]; rw [hχφ, h1sq, hpow_k, hφ_m1]
      rcases quadraticChar_dichotomy (hu4_ne hu) with hc | hc
      · rw [hc, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), Int.cast_one, mul_one,
          show -(u + 1) ^ 2 / (1 + u ^ 2) * w - φ u = (u ^ 4 + u ^ 3 - 1) / (1 + u ^ 2) ^ 2 by
            dsimp [w, φ]; field_simp [hden]; exact eq_of_sub_eq_three_mul (-u) (by ring),
          quadraticChar_div, quadraticChar_sq_one' hden, mul_one]; ring
      · rw [hc, ite_eq_right_iff.mpr (fun h0 ↦ by omega), Int.cast_neg, Int.cast_one,
          mul_neg, mul_one, show -(u + 1) ^ 2 / (1 + u ^ 2) * -w - φ u =
            -(u ^ 4 - u - 1) / (1 + u ^ 2) ^ 2 by
            dsimp [w, φ]; field_simp [hden]; exact eq_of_sub_eq_three_mul (-u ^ 3) (by ring),
          quadraticChar_div, quadraticChar_neg_of_odd_deg hn hcard,
          quadraticChar_sq_one' hden, mul_one]; ring
    rw [sum_congr rfl hterm, ← mul_sum]; congr 1
    rw [← sum_filter_add_sum_filter_not U (fun u : F ↦ quadraticChar F (1 - u ^ 4) = 1)]
    have hinv_u4 : ∀ {z : F}, z ∈ U →
        quadraticChar F (1 - (z⁻¹) ^ 4) = -quadraticChar F (1 - z ^ 4) := fun {z} hz ↦ by
      have hz0 := (hmem_U.mp hz).1
      rw [show 1 - (z⁻¹) ^ 4 = -(1 - z ^ 4) * ((z ^ 2)⁻¹) ^ 2 by field_simp [hz0]; ring,
        map_mul, quadraticChar_neg_of_odd_deg hn hcard,
        quadraticChar_sq_one' (inv_ne_zero (pow_ne_zero 2 hz0)), mul_one]
    have hpos_part : (∑ u ∈ U.filter (fun u : F ↦ quadraticChar F (1 - u ^ 4) = 1), p u) =
        ∑ u ∈ U.filter (fun u : F ↦ quadraticChar F (1 - u ^ 4) = 1),
          (1 + quadraticChar F (u * (u ^ 2 + 1))) * quadraticChar F (u ^ 4 + u ^ 3 - 1) :=
      sum_congr rfl fun u hu ↦ by
        dsimp [p]; rw [ite_eq_left_iff.mpr (fun h0 ↦ (h0 (mem_filter.mp hu).2).elim)]
    have hneg_part : (∑ u ∈ U.filter (fun u : F ↦ ¬quadraticChar F (1 - u ^ 4) = 1), p u) =
        ∑ s ∈ U.filter (fun s : F ↦ quadraticChar F (1 - s ^ 4) = 1),
          (1 + quadraticChar F (s * (s ^ 2 + 1))) * quadraticChar F (s ^ 4 + s ^ 3 - 1) := by
      refine Finset.sum_bij (fun u _ ↦ u⁻¹) ?_ (fun _ _ _ _ heq ↦ inv_injective heq) ?_ ?_
      · intro u hu; rw [mem_filter] at hu ⊢; refine ⟨hU_inv hu.1, ?_⟩
        rw [hinv_u4 hu.1]; rcases quadraticChar_dichotomy (hu4_ne hu.1) with h1 | hm1 <;> omega
      · intro s hs; rw [mem_filter] at hs
        refine ⟨s⁻¹, mem_filter.mpr ⟨hU_inv hs.1, by rw [hinv_u4 hs.1, hs.2]; decide⟩, inv_inv s⟩
      · intro u hu; rw [mem_filter] at hu; have hu0 := (hmem_U.mp hu.1).1
        dsimp [p]; rw [ite_eq_right_iff.mpr (fun h0 ↦ (hu.2 h0).elim)]
        have hsq := quadraticChar_sq_one' (inv_ne_zero (pow_ne_zero 2 hu0))
        rw [show quadraticChar F (u * (u ^ 2 + 1)) = quadraticChar F (u⁻¹ * ((u⁻¹) ^ 2 + 1)) by
            rw [show u⁻¹ * ((u⁻¹) ^ 2 + 1) = (u * (u ^ 2 + 1)) * ((u ^ 2)⁻¹) ^ 2 by
              field_simp [hu0]; ring, map_mul (quadraticChar F) (u * (u ^ 2 + 1)), hsq, mul_one],
          show quadraticChar F (u ^ 4 - u - 1) = -quadraticChar F ((u⁻¹) ^ 4 + (u⁻¹) ^ 3 - 1) by
            rw [show (u⁻¹) ^ 4 + (u⁻¹) ^ 3 - 1 = -(u ^ 4 - u - 1) * ((u ^ 2)⁻¹) ^ 2 by
              field_simp [hu0]; ring, map_mul, quadraticChar_neg_of_odd_deg hn hcard, hsq,
              mul_one, neg_neg]]; ring
    rw [hpos_part, hneg_part, ← sum_filter_add_sum_filter_not U
      (fun u : F ↦ quadraticChar F (1 - u ^ 4) = 1)]
    have hzero_other :
        (∑ u ∈ U.filter (fun u : F ↦ ¬quadraticChar F (1 - u ^ 4) = 1), h u) = 0 :=
      sum_eq_zero fun u hu ↦ by
        rw [mem_filter] at hu
        rcases quadraticChar_dichotomy (hu4_ne hu.1) with h1 | hm1
        · exact absurd h1 hu.2
        · dsimp [h]; rw [hm1]; ring
    rw [hzero_other, add_zero, show
      (∑ u ∈ U.filter (fun u : F ↦ quadraticChar F (1 - u ^ 4) = 1), h u) =
      2 * ∑ u ∈ U.filter (fun u : F ↦ quadraticChar F (1 - u ^ 4) = 1),
        (1 + quadraticChar F (u * (u ^ 2 + 1))) * quadraticChar F (u ^ 4 + u ^ 3 - 1) by
        rw [mul_sum]; refine sum_congr rfl fun u hu ↦ ?_; dsimp [h]
        rw [(mem_filter.mp hu).2]; ring]; ring
  have hg_F3 : g 0 + g 1 + g (-1) = -4 := by
    have hg0 : g 0 = -2 := by dsimp [g]; simp [hneg1]
    have hg1 : g 1 = -2 := by dsimp [g]; simp [hneg1]
    have hgm1 : g (-1) = 0 := by dsimp [g]; simp [hneg1]
    omega
  have hh_F3 : h 0 + h 1 + h (-1) = -4 := by
    have hh0 : h 0 = -2 := by dsimp [h]; simp [hneg1]
    have hh1 : h 1 = 0 := by
      dsimp [h]; rw [show (1 : F) * (1 ^ 2 + 1) = -1 from eq_of_sub_eq_three_mul 1 (by ring), hneg1]
      ring
    have hhm1 : h (-1) = -2 := by
      dsimp [h]; rw [show (1 : F) - (-1) ^ 4 = 0 by ring,
        show (-1 : F) * ((-1) ^ 2 + 1) = 1 from eq_of_sub_eq_three_mul (-1) (by ring),
        show (-1 : F) ^ 4 + (-1) ^ 3 - 1 = -1 by ring, quadraticChar_zero, map_one, hneg1]; norm_num
    omega
  rw [hsum_F3 g, hsum_F3 h, hg_F3, hh_F3]; omega

private lemma eight_mul_sum_block_neg_one
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hcard : Fintype.card F = 3 ^ n)
    (k0 l0 : Bool) (σ : ℤ) (hσ : σ = -1 ∨ σ = 1)
    (hle : ∀ b : F, boomerangQuadCount F (3 ^ n - 3) false false k0 l0 b ≤ 1)
    (hiff_fn : ∀ {b : F}, b ≠ 0 →
      (boomerangQuadCount F (3 ^ n - 3) false false k0 l0 b = 1 ↔
        quadraticChar F b = -1 ∧
        quadraticChar F ((σ : F) * b ^ ((3 ^ n + 1) / 4) + 1) = 1 ∧
        quadraticChar F ((σ : F) * b ^ ((3 ^ n + 1) / 4) + b) = 1 ∧
        quadraticChar F ((σ : F) * b ^ ((3 ^ n + 1) / 4) *
          ((σ : F) * b ^ ((3 ^ n + 1) / 4) + b) ^ ((3 ^ n + 1) / 4) -
          ((σ : F) * b ^ ((3 ^ n + 1) / 4) + 1)) = 1)) :
    8 * (∑ b ∈ univ.erase (0 : F),
        (boomerangQuadCount F (3 ^ n - 3) false false k0 l0 b : ℤ)) =
      ∑ y ∈ univ.filter (fun y : F ↦ quadraticChar F y = -σ),
        (1 + quadraticChar F (y + 1)) * (1 + quadraticChar F (y - y ^ 2)) *
          (1 + quadraticChar F (y * (y - y ^ 2) ^ ((3 ^ n + 1) / 4) - (y + 1))) := by
  have hcard4 := card_mod_four_eq_three_of_char3 hn hcard
  have hneg1 := quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  set k : ℕ := (3 ^ n + 1) / 4
  have hfilt : (∑ b ∈ univ.erase (0 : F),
        (boomerangQuadCount F (3 ^ n - 3) false false k0 l0 b : ℤ)) =
      ∑ b ∈ univ.filter (fun b : F ↦ quadraticChar F b = -1),
        (boomerangQuadCount F (3 ^ n - 3) false false k0 l0 b : ℤ) :=
    (sum_subset (fun b hb ↦ mem_erase.mpr ⟨fun h0 ↦ by
        rw [mem_filter] at hb; rw [h0, quadraticChar_zero] at hb; omega, mem_univ _⟩)
      fun b hb hnot ↦ by
        have := hle b; simp only [mem_filter, mem_univ, true_and] at hnot
        by_contra hne; exact hnot ((hiff_fn (mem_erase.mp hb).1).mp (by omega)).1).symm
  rw [hfilt, sum_filter_chi_eq_neg_one_bij hn hcard (-σ) (by rcases hσ with rfl | rfl <;> simp),
    mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_; rw [mem_filter] at hy
  have hy0 := ne_zero_of_chi_eq (by rcases hσ with rfl | rfl <;> decide) hy.2
  set b : F := -(y ^ 2); have hb0 : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hy0)
  have hle_b := hle b
  have hχb : quadraticChar F b = -1 := by
    dsimp [b]; rw [quadraticChar_neg_of_odd_deg hn hcard, quadraticChar_sq_one' hy0]
  have hbk : b ^ k = (σ : F) * y := eq_of_sq_eq_of_quadraticChar_eq hcard4 (pow_ne_zero k hb0)
    (by dsimp [k]; rw [pow_quarter_sq_of_neg hn hcard hχb, mul_pow, show (σ : F) ^ 2 = 1 by
          rcases hσ with rfl | rfl <;> norm_num]; dsimp [b]; ring)
    (by rw [quadraticChar_pow_quarter hn, hχb, map_mul, hy.2]
        rcases hσ with rfl | rfl
        · rw [Int.cast_neg, Int.cast_one, hneg1]; ring
        · rw [Int.cast_one, map_one]; ring)
  have hiff := hiff_fn hb0
  have hsig : (σ : F) * (σ : F) = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hbk' : (σ : F) * b ^ k = y := by rw [hbk, ← mul_assoc, hsig, one_mul]
  change _ ↔ _ ∧ _ ∧ _ ∧
    quadraticChar F ((σ : F) * b ^ k * ((σ : F) * b ^ k + b) ^ k -
      ((σ : F) * b ^ k + 1)) = 1 at hiff
  rw [hbk', show y + b = y - y ^ 2 by dsimp [b]; ring] at hiff
  by_cases hy1 : y + 1 = 0
  · have hy_eq : y = -1 := eq_neg_of_add_eq_zero_left hy1
    have hcnt : boomerangQuadCount F (3 ^ n - 3) false false k0 l0 b = 0 := by
      by_contra hne; have := hiff.mp (by omega); rw [hy1, quadraticChar_zero] at this; omega
    rw [hcnt, hy_eq, show (-1 : F) - (-1) ^ 2 = 1 from eq_of_sub_eq_three_mul (-1 : F) (by ring),
      one_pow, mul_one, neg_add_cancel, sub_zero, hneg1]; norm_num
  · by_cases hyy2 : y - y ^ 2 = 0
    · have hy_eq : y = 1 := mul_left_cancel₀ hy0 (by linear_combination -hyy2)
      have hcnt : boomerangQuadCount F (3 ^ n - 3) false false k0 l0 b = 0 := by
        by_contra hne; have := hiff.mp (by omega); rw [hyy2, quadraticChar_zero] at this; omega
      rw [hcnt, hy_eq, show (1 : F) + 1 = -1 from eq_of_sub_eq_three_mul 1 (by ring), hneg1]
      norm_num
    · by_cases hlast : y * (y - y ^ 2) ^ k - (y + 1) = 0
      · have hyy2_neg : quadraticChar F (y - y ^ 2) = -1 :=
          (quadraticChar_dichotomy hyy2).resolve_left
            (fun h1 ↦ last_arg_ne_zero_of_quadraticChar_one hn hcard h1 hlast)
        have hcnt : boomerangQuadCount F (3 ^ n - 3) false false k0 l0 b = 0 := by
          by_contra hne; have := hiff.mp (by omega); omega
        rw [hcnt, hyy2_neg]; ring
      · exact eight_mul_indicator_eq_prod_one_add hle_b (quadraticChar_dichotomy hy1)
          (quadraticChar_dichotomy hyy2) (quadraticChar_dichotomy hlast)
          (hiff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hχb, h⟩⟩)

/-- Exact formula for $\nu_1$ in the boomerang spectrum of $F_{3^n - 3}$ for odd $n \ge 3$:
$4 \nu_1 = 3^n + 1 + 2\Gamma_1 + \Gamma_2$. -/
theorem four_mul_boomerangSpectrum_inv_cube_one
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    4 * (boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 1 : ℤ) =
      3 ^ n + 1 + 2 * boomerangCharSumOne F + boomerangCharSumTwo F := by
  classical
  have hcard4 := card_mod_four_eq_three_of_char3 hn hcard
  have hF2 := ringChar_ne_two_char3 F
  have hgcd : Nat.gcd (3 ^ n - 3) (Fintype.card F - 1) ∣ 2 :=
    hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3
  have hneg1 := quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  set k : ℕ := (3 ^ n + 1) / 4
  let f : F → ℤ := fun y ↦ (1 + quadraticChar F (y + 1)) * (1 + quadraticChar F (y - y ^ 2)) *
    (1 + quadraticChar F (y * (y - y ^ 2) ^ k - (y + 1)))
  have hnu1_sum : (boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 1 : ℤ) =
      2 * ((∑ b ∈ univ.erase (0 : F),
            (boomerangQuadCount F (3 ^ n - 3) false false false true b : ℤ)) +
        ∑ b ∈ univ.erase (0 : F),
          (boomerangQuadCount F (3 ^ n - 3) false false true false b : ℤ)) := by
    rw [boomerangSpectrum_eq_card, card_filter, Nat.cast_sum]
    have hpt : ∀ b ∈ univ.erase (0 : F),
        ((if boomerangCount (unitBinomialMap F (3 ^ n - 3)) 1 b = 1 then 1 else 0 : ℕ) : ℤ) =
          (boomerangQuadCount F (3 ^ n - 3) false false false true b : ℤ) +
            (boomerangQuadCount F (3 ^ n - 3) false false true false b : ℤ) +
            (boomerangQuadCount F (3 ^ n - 3) false true false false b : ℤ) +
            (boomerangQuadCount F (3 ^ n - 3) true false false false b : ℤ) := fun b hb ↦ by
      have hle := boomerangCount_unitBinomialMap_inv_cube_le_one hn hn3 hcard (mem_erase.mp hb).1
      rw [show ((if boomerangCount (unitBinomialMap F (3 ^ n - 3)) 1 b = 1
          then 1 else 0 : ℕ) : ℤ) = (boomerangCount (unitBinomialMap F (3 ^ n - 3)) 1 b : ℤ) by
          split_ifs <;> omega,
        boomerangCount_unitBinomialMap_inv_cube_eq_sum_blocks hn hn3 hcard (mem_erase.mp hb).1]
      push_cast; ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    have hswap_sum : ∀ i j : Bool,
        (∑ b ∈ univ.erase (0 : F), (boomerangQuadCount F (3 ^ n - 3) i j false false b : ℤ)) =
          ∑ b ∈ univ.erase (0 : F), (boomerangQuadCount F (3 ^ n - 3) false false i j b : ℤ) :=
      fun i j ↦ Finset.sum_bij (fun b _ ↦ -b)
        (fun _ hb ↦ mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hb).1, mem_univ _⟩)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun b hb ↦ ⟨-b, mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hb).1, mem_univ _⟩,
          neg_neg b⟩) (fun b _ ↦ by rw [boomerangQuadCount_swap])
    rw [hswap_sum false true, hswap_sum true false]; ring
  have hsum1 := eight_mul_sum_block_neg_one hn hcard false true 1 (Or.inr rfl)
    (boomerangQuadCount_false_false_false_true_le_one hcard4 hgcd) (fun {b} hb ↦ by
      rw [boomerangQuadCount_inv_cube_false_false_false_true_eq_one_iff hn hn3 hcard hb]
      simp only [Int.cast_one, one_mul])
  have hsum2 := eight_mul_sum_block_neg_one hn hcard true false (-1) (Or.inl rfl)
    (boomerangQuadCount_false_false_true_false_le_one hcard4 hgcd) (fun {b} hb ↦ by
      simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [boomerangQuadCount_inv_cube_false_false_true_false_eq_one_iff hn hn3 hcard hb]
      change _ ↔ quadraticChar F b = -1 ∧ quadraticChar F (-(b ^ k) + 1) = 1 ∧
        quadraticChar F (-(b ^ k) + b) = 1 ∧
        quadraticChar F (-(b ^ k) * (-(b ^ k) + b) ^ k - (-(b ^ k) + 1)) = 1
      rw [show -(b ^ k) + 1 = -(b ^ k - 1) by ring, show -(b ^ k) + b = -(b ^ k - b) by ring,
        neg_pow_quarter hn, quadraticChar_neg_of_odd_deg hn hcard (b ^ k - 1),
        quadraticChar_neg_of_odd_deg hn hcard (b ^ k - b),
        show -(b ^ k) * -(b ^ k - b) ^ k - -(b ^ k - 1) = b ^ k * (b ^ k - b) ^ k + (b ^ k - 1)
          by ring]
      simp only [neg_eq_iff_eq_neg]; rfl)
  rw [neg_neg] at hsum2
  have hfilt_neg : univ.filter (fun y : F ↦ quadraticChar F y = -1) =
      (univ.erase (0 : F)).filter (fun y : F ↦ quadraticChar F y = -1) := Finset.ext fun y ↦ by
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨fun h ↦ ⟨ne_zero_of_chi_eq (by decide) h, h⟩, fun h ↦ h.2⟩
  have hfilt_pos : univ.filter (fun y : F ↦ quadraticChar F y = 1) =
      (univ.erase (0 : F)).filter (fun y : F ↦ ¬quadraticChar F y = -1) := Finset.ext fun y ↦ by
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    refine ⟨fun h ↦ ⟨ne_zero_of_chi_eq one_ne_zero h, by omega⟩, fun ⟨hy0, hnot⟩ ↦ ?_⟩
    rcases quadraticChar_dichotomy hy0 with h1 | hm1 <;> [exact h1; exact absurd hm1 hnot]
  have hblocks_sum : 4 * (boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 1 : ℤ) =
      ∑ y : F, f y := by
    have hf0 : f 0 = 0 := by dsimp [f]; simp [hneg1]
    have hfull : (∑ x ∈ univ.erase (0 : F), f x) = ∑ x : F, f x := by
      rw [← add_sum_erase univ f (mem_univ (0 : F)), hf0, zero_add]
    have hs := congrArg₂ (· + ·) hsum1 hsum2
    change _ = (∑ y ∈ univ.filter (fun y : F ↦ quadraticChar F y = -1), f y) +
      (∑ y ∈ univ.filter (fun y : F ↦ quadraticChar F y = 1), f y) at hs
    rw [← mul_add, hfilt_neg, hfilt_pos,
      sum_filter_add_sum_filter_not (univ.erase (0 : F)) (fun y : F ↦ quadraticChar F y = -1),
      hfull] at hs
    rw [hnu1_sum]; linarith
  rw [hblocks_sum]
  have hbase : (∑ y : F, (1 + quadraticChar F (y + 1)) * (1 + quadraticChar F (y - y ^ 2))) =
      (3 ^ n : ℤ) + 1 := by
    have hexp : ∀ y : F, (1 + quadraticChar F (y + 1)) * (1 + quadraticChar F (y - y ^ 2)) =
        1 + quadraticChar F (y + 1) + quadraticChar F ((-1 : F) * y ^ 2 + 1 * y + 0) +
          quadraticChar F (y - y ^ 3) := fun y ↦ by
      rw [show (-1 : F) * y ^ 2 + 1 * y + 0 = y - y ^ 2 by ring,
        show y - y ^ 3 = (y + 1) * (y - y ^ 2) by ring, map_mul]; ring
    have hs1 : (∑ y : F, quadraticChar F (y + 1)) = 0 :=
      (Equiv.sum_comp (Equiv.addRight (1 : F)) (fun y ↦ quadraticChar F y)).trans
        (quadraticChar_sum_zero hF2)
    simp_rw [hexp, sum_add_distrib, sum_const, card_univ, hcard, nsmul_eq_mul, mul_one]
    rw [hs1, sum_quadraticChar_quadratic hF2 (neg_ne_zero.mpr one_ne_zero), hneg1,
      sum_quadraticChar_odd_eq_zero hcard4 (fun y ↦ by ring)]
    simp only [one_pow, mul_zero, zero_mul, sub_zero, one_ne_zero, ↓reduceIte]; push_cast; ring
  have hf_split : (∑ y : F, f y) = (3 ^ n : ℤ) + 1 +
      ∑ t : F, (1 + quadraticChar F t) * (1 + quadraticChar F (1 - t ^ 2)) *
        quadraticChar F ((t - 1) * (1 - t ^ 2) ^ k - t) := by
    rw [show (∑ y : F, f y) =
        (∑ y : F, (1 + quadraticChar F (y + 1)) * (1 + quadraticChar F (y - y ^ 2))) +
          ∑ y : F, (1 + quadraticChar F (y + 1)) * (1 + quadraticChar F (y - y ^ 2)) *
            quadraticChar F (y * (y - y ^ 2) ^ k - (y + 1)) by
        rw [← sum_add_distrib]; refine sum_congr rfl fun y _ ↦ ?_; dsimp [f]; ring, hbase]
    congr 1; rw [← Equiv.sum_comp (Equiv.subRight (1 : F))]
    refine sum_congr rfl fun t _ ↦ ?_
    change (1 + quadraticChar F (t - 1 + 1)) * (1 + quadraticChar F (t - 1 - (t - 1) ^ 2)) *
        quadraticChar F ((t - 1) * (t - 1 - (t - 1) ^ 2) ^ k - (t - 1 + 1)) = _
    rw [show t - 1 + 1 = t by ring,
      show t - 1 - (t - 1) ^ 2 = 1 - t ^ 2 from eq_of_sub_eq_three_mul (t - 1) (by ring)]
  rw [hf_split, sum_rational_sub_eq_hyperelliptic hn hcard,
    boomerangCharSumOne_eq_sum, boomerangCharSumTwo_eq_sum]
  have hh_eval : (∑ u : F, (1 + quadraticChar F (1 - u ^ 4)) *
        (1 + quadraticChar F (u * (u ^ 2 + 1))) * quadraticChar F (u ^ 4 + u ^ 3 - 1)) =
      2 * (∑ u : F, quadraticChar F (u * (u ^ 2 + 1)) * quadraticChar F (u ^ 4 + u ^ 3 - 1)) +
        ∑ u : F, quadraticChar F (u * (1 - u ^ 2)) * quadraticChar F (u ^ 4 + u ^ 3 - 1) := by
    have hexp : ∀ u : F, (1 + quadraticChar F (1 - u ^ 4)) *
          (1 + quadraticChar F (u * (u ^ 2 + 1))) * quadraticChar F (u ^ 4 + u ^ 3 - 1) =
        quadraticChar F (u ^ 4 + u ^ 3 - 1) -
          quadraticChar F (u ^ 4 - 1) * quadraticChar F (u ^ 4 + u ^ 3 - 1) +
          quadraticChar F (u * (u ^ 2 + 1)) * quadraticChar F (u ^ 4 + u ^ 3 - 1) +
          quadraticChar F (u * (1 - u ^ 2)) * quadraticChar F (u ^ 4 + u ^ 3 - 1) := fun u ↦ by
      have h14 : quadraticChar F (1 - u ^ 4) = -quadraticChar F (u ^ 4 - 1) := by
        rw [show 1 - u ^ 4 = -(u ^ 4 - 1) by ring, quadraticChar_neg_of_odd_deg hn hcard]
      have hprod : quadraticChar F (1 - u ^ 4) * quadraticChar F (u * (u ^ 2 + 1)) =
          quadraticChar F (u * (1 - u ^ 2)) := by
        rw [← map_mul, show (1 - u ^ 4) * (u * (u ^ 2 + 1)) = u * (1 - u ^ 2) * (1 + u ^ 2) ^ 2
          by ring, map_mul, quadraticChar_sq_one' (one_add_sq_ne_zero_of_odd_deg hn hcard u),
          mul_one]
      rw [show (1 + quadraticChar F (1 - u ^ 4)) * (1 + quadraticChar F (u * (u ^ 2 + 1))) =
          1 + quadraticChar F (1 - u ^ 4) + quadraticChar F (u * (u ^ 2 + 1)) +
            quadraticChar F (1 - u ^ 4) * quadraticChar F (u * (u ^ 2 + 1)) by ring, hprod, h14]
      ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
    have := sum_quadraticChar_quartic_add_cubic_sub_one hn hcard
    have := sum_quadraticChar_hyperelliptic_pair hn hcard; omega
  rw [hh_eval]; ring

/-- Exact formula for $\nu_0$ in the boomerang spectrum of $F_{3^n - 3}$ for odd $n \ge 3$:
$4 \nu_0 = 3^{n + 1} - 5 - 2\Gamma_1 - \Gamma_2$. -/
theorem four_mul_boomerangSpectrum_inv_cube_zero
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    4 * (boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 0 : ℤ) =
      3 ^ (n + 1) - 5 - 2 * boomerangCharSumOne F - boomerangCharSumTwo F := by
  have hsum := sum_boomerangSpectrum_eq_card_sub_one (unitBinomialMap F (3 ^ n - 3))
  have hle := boomerangUniformity_unitBinomialMap_inv_cube_le_one hn hn3 hcard
  have hnu01 : boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 0 +
      boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 1 = 3 ^ n - 1 := by
    rcases (show boomerangUniformity (unitBinomialMap F (3 ^ n - 3)) = 0 ∨
        boomerangUniformity (unitBinomialMap F (3 ^ n - 3)) = 1 by omega) with h0 | h1
    · have := boomerangSpectrum_eq_zero_of_lt (unitBinomialMap F (3 ^ n - 3)) (i := 1) (by omega)
      rw [h0, sum_range_one, hcard] at hsum; omega
    · rw [h1, sum_range_succ, sum_range_one, hcard] at hsum; omega
  have hnu1 := four_mul_boomerangSpectrum_inv_cube_one hn hn3 hcard
  have hcast : (boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 0 : ℤ) +
      (boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) 1 : ℤ) = (3 ^ n : ℤ) - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) hnu01
    rw [Nat.cast_add, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow] at h
    simpa using h
  rw [pow_succ]; linarith

end SpectrumFormulas

end Papers.arxiv_2605_23224
