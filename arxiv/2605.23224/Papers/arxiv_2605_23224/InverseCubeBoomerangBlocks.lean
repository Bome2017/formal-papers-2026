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

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2605_23224.BinomialFramework
import Papers.arxiv_2605_23224.InverseCubeDifferential
import Papers.arxiv_2605_23224.Preliminaries
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Boomerang Block Characterizations and Upper Bound for $F_{3^n - 3}$ in Characteristic $3$

This module formalizes Lemma 5.2 and the first half of Theorem 5.5 from Section 5 of
`arXiv:2605.23224v1` over finite fields $F$ of characteristic $3$ and odd degree $n \ge 3$ over
$\mathbb{F}_3$ under standard Lean axioms: exact quadratic-character criteria for $B_{ijkl}(b) = 1$,
the hyperelliptic character sums $\Gamma_1$ and $\Gamma_2$, the four-block decomposition of
$\beta_{F_{3^n - 3}}(1, b)$, and the boomerang uniformity bound $\beta_{F_{3^n - 3}} \le 1$.

## Main declarations

* `Papers.arxiv_2605_23224.boomerangQuadCount_swap`,
  `Papers.arxiv_2605_23224.boomerangQuadCount_eq_one_iff_exists`
* `Papers.arxiv_2605_23224.boomerangQuadCount_inv_cube_false_false_false_true_eq_one_iff`,
  `Papers.arxiv_2605_23224.boomerangQuadCount_inv_cube_false_false_true_false_eq_one_iff`,
  `Papers.arxiv_2605_23224.boomerangQuadCount_inv_cube_false_true_false_false_eq_one_iff`,
  `Papers.arxiv_2605_23224.boomerangQuadCount_inv_cube_true_false_false_false_eq_one_iff`
* `Papers.arxiv_2605_23224.boomerangCharSumOne`,
  `Papers.arxiv_2605_23224.boomerangCharSumTwo`
* `Papers.arxiv_2605_23224.boomerangCount_unitBinomialMap_inv_cube_eq_sum_blocks`,
  `Papers.arxiv_2605_23224.boomerangCount_unitBinomialMap_inv_cube_le_one`,
  `Papers.arxiv_2605_23224.boomerangUniformity_unitBinomialMap_inv_cube_le_one`,
  `Papers.arxiv_2605_23224.boomerangSpectrum_inv_cube_eq_zero_of_two_le`

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 5, Lem 5.2 (`\label{BS_lemma r=-2}`, `OnAPNexponentsArxiv.tex:1189-1245`).
* Sec 5, Thm 5.5 (`\label{BS_theorem}`, `OnAPNexponentsArxiv.tex:1316-1350`, $\beta \le 1$).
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

private lemma quadraticChar_inv_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F x⁻¹ = quadraticChar F x := by
  rw [inv_eq_one_div, quadraticChar_div, map_one, one_mul]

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

private lemma unitBinomialMap_of_quadraticChar_one_char3 {F : Type*} [Field F] [Fintype F]
    [CharP F 3] [DecidableEq F] {r : ℕ} {x : F} (hx : quadraticChar F x = 1) :
    unitBinomialMap F r x = -(x ^ r) := by
  rw [unitBinomialMap_apply, hx, Int.cast_one]; exact eq_of_sub_eq_three_mul (x ^ r) (by ring)

private lemma unitBinomialMap_of_quadraticChar_neg_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : ℕ} {x : F} (hx : quadraticChar F x = -1) :
    unitBinomialMap F r x = 0 := by
  rw [unitBinomialMap_apply, hx]; simp

private lemma decEq_congr_quadraticChar {F : Type*} [Field F] [Fintype F]
    (d₁ d₂ : DecidableEq F) (x : F) :
    @quadraticChar F _ _ d₁ x = @quadraticChar F _ _ d₂ x := by
  cases Subsingleton.elim d₁ d₂; rfl

end LocalHelpers

/-! ### 2. Necessary and Sufficient Characterizations of $B_{ijkl}(b) = 1$ -/

section BoomerangBlockCharacterizations

/-- Symmetry of boomerang block counts under negation of $b$:
$B_{ijkl}(b) = B_{klij}(-b)$. -/
theorem boomerangQuadCount_swap {F : Type*} [Field F] [Fintype F]
    (r : ℕ) (i j k l : Bool) (b : F) :
    boomerangQuadCount F r i j k l b = boomerangQuadCount F r k l i j (-b) := by
  classical
  rw [boomerangQuadCount_eq_card, boomerangQuadCount_eq_card]
  refine Finset.card_bij (fun xy _ ↦ (xy.2, xy.1))
    (fun ⟨_, _⟩ hxy ↦ by
      rw [mem_filter, mem_product] at hxy ⊢
      exact ⟨⟨hxy.1.2, hxy.1.1⟩, by linear_combination -hxy.2.1, by linear_combination -hxy.2.2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
    (fun ⟨x, y⟩ hyx ↦ by
      rw [mem_filter, mem_product] at hyx
      exact ⟨(y, x), mem_filter.mpr ⟨mem_product.mpr ⟨hyx.1.2, hyx.1.1⟩,
        by linear_combination -hyx.2.1, by linear_combination -hyx.2.2⟩, rfl⟩)

/-- When a boomerang block count satisfies $B_{ijkl}(b) \le 1$, equality $B_{ijkl}(b) = 1$ holds
if and only if a pair $(x, y) \in S_{ij} \times S_{kl}$ solves the boomerang system at $(1, b)$. -/
theorem boomerangQuadCount_eq_one_iff_exists {F : Type*} [Field F] [Fintype F]
    {r : ℕ} {i j k l : Bool} {b : F} (hle : boomerangQuadCount F r i j k l b ≤ 1) :
    boomerangQuadCount F r i j k l b = 1 ↔
      ∃ x y : F, x ∈ quadPairSet F i j ∧ y ∈ quadPairSet F k l ∧
        unitBinomialMap F r x - unitBinomialMap F r y = b ∧
        unitBinomialMap F r (x + 1) - unitBinomialMap F r (y + 1) = b := by
  classical
  rw [show boomerangQuadCount F r i j k l b = 1 ↔ 0 < boomerangQuadCount F r i j k l b by omega,
    boomerangQuadCount_eq_card, card_pos]
  exact ⟨fun ⟨⟨x, y⟩, hxy⟩ ↦ by rw [mem_filter, mem_product] at hxy; exact ⟨x, y, hxy.1.1,
    hxy.1.2, hxy.2.1, hxy.2.2⟩, fun ⟨x, y, hx, hy, h1, h2⟩ ↦
    ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, h1, h2⟩⟩⟩

private lemma b00_char_iff {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F]
    {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b c : F}
    (hb : b ≠ 0) (hc : c = 1 ∨ c = -1) :
    (∃ u₀ v₀ : F,
        quadraticChar F u₀ = 1 ∧ quadraticChar F (u₀ + c) = 1 ∧
        quadraticChar F v₀ = -1 ∧ quadraticChar F (v₀ + c) = 1 ∧
        u₀ ^ (3 ^ n - 3) + b = 0 ∧ (v₀ + c) ^ (3 ^ n - 3) - (u₀ + c) ^ (3 ^ n - 3) = b) ↔
      quadraticChar F b = -1 ∧ quadraticChar F (c * b ^ ((3 ^ n + 1) / 4) - 1) = -1 ∧
      quadraticChar F (c * b ^ ((3 ^ n + 1) / 4) - b) = -1 ∧
      quadraticChar F (c * b ^ ((3 ^ n + 1) / 4) *
        (c * b ^ ((3 ^ n + 1) / 4) - b) ^ ((3 ^ n + 1) / 4) +
        (c * b ^ ((3 ^ n + 1) / 4) - 1)) = 1 := by
  have hcard4 := card_mod_four_eq_three_of_char3 hn hcard
  set k : ℕ := (3 ^ n + 1) / 4; set t : F := b ^ k
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> ring
  have hts : ∀ (hχb : quadraticChar F b = -1) (hχ_ctb : quadraticChar F (c * t - b) = -1),
      t ^ 2 = -b ∧ quadraticChar F t = -1 ∧ t ≠ 0 ∧
      ((c * t - b) ^ k) ^ 2 = -(c * t - b) ∧ quadraticChar F ((c * t - b) ^ k) = -1 ∧
      t * (c * t - b) ^ k ≠ 0 := fun hχb hχ_ctb ↦ by
    have hχt : quadraticChar F t = -1 := by dsimp [t]; rw [quadraticChar_pow_quarter hn, hχb]
    have hχs : quadraticChar F ((c * t - b) ^ k) = -1 := by
      rw [quadraticChar_pow_quarter hn, hχ_ctb]
    have ht0 := ne_zero_of_chi_eq (by decide) hχt
    exact ⟨pow_quarter_sq_of_neg hn hcard hχb, hχt, ht0, pow_quarter_sq_of_neg hn hcard hχ_ctb,
      hχs, mul_ne_zero ht0 (ne_zero_of_chi_eq (by decide) hχs)⟩
  constructor
  · rintro ⟨u₀, v₀, hu₀, hu₁, hv₀, hv₁, h1, h2⟩
    have hu₀0 := ne_zero_of_chi_eq one_ne_zero hu₀
    have hu₁0 := ne_zero_of_chi_eq one_ne_zero hu₁
    have hv₁0 := ne_zero_of_chi_eq one_ne_zero hv₁
    have hur : (u₀ ^ 2)⁻¹ = -b := by
      rw [← pow_inv_cube_eq_inv_sq hn3 hcard hu₀0]; linear_combination h1
    have hχb : quadraticChar F b = -1 := by
      rcases quadraticChar_dichotomy hb with h1' | hm1
      · have hsq := quadraticChar_sq_one' (inv_ne_zero hu₀0)
        rw [inv_pow, hur, quadraticChar_neg_of_odd_deg hn hcard, h1'] at hsq; omega
      · exact hm1
    have ht_sq := pow_quarter_sq_of_neg hn hcard hχb
    have hχt : quadraticChar F t = -1 := by dsimp [t]; rw [quadraticChar_pow_quarter hn, hχb]
    have ht0 := ne_zero_of_chi_eq (by decide) hχt
    have hu₀_eq : u₀ = -t⁻¹ := eq_of_sq_eq_of_quadraticChar_eq hcard4 hu₀0
      (by rw [neg_sq, inv_pow, ht_sq, ← hur, inv_inv])
      (by rw [hu₀, quadraticChar_neg_of_odd_deg hn hcard, quadraticChar_inv_eq, hχt]; norm_num)
    have hu₁_eq : u₀ + c = (c * t - 1) / t := by
      rw [hu₀_eq, eq_div_iff ht0, add_mul, neg_mul, inv_mul_cancel₀ ht0]; ring
    have hχ_ct1 : quadraticChar F (c * t - 1) = -1 := by
      have h := hu₁; rw [hu₁_eq, quadraticChar_div, hχt] at h; omega
    have hct1_ne := ne_zero_of_chi_eq (by decide) hχ_ct1
    have hv₁_inv_sq : ((v₀ + c) ^ 2)⁻¹ = b * (c * t - b) / (c * t - 1) ^ 2 := by
      have hvr : (v₀ + c) ^ (3 ^ n - 3) = (u₀ + c) ^ (3 ^ n - 3) + b := by linear_combination h2
      rw [pow_inv_cube_eq_inv_sq hn3 hcard hv₁0, pow_inv_cube_eq_inv_sq hn3 hcard hu₁0,
        hu₁_eq, div_pow, inv_div] at hvr
      rw [hvr, eq_div_iff (pow_ne_zero 2 hct1_ne), add_mul,
        div_mul_cancel₀ _ (pow_ne_zero 2 hct1_ne)]
      exact eq_of_sub_eq_three_mul (-(b * c * t))
        (by linear_combination (1 + b * c ^ 2) * ht_sq - b ^ 2 * hc2)
    have hχ_ctb : quadraticChar F (c * t - b) = -1 := by
      have h := quadraticChar_sq_one' (inv_ne_zero hv₁0)
      rw [inv_pow, hv₁_inv_sq, quadraticChar_div, map_mul, hχb,
        quadraticChar_sq_one' hct1_ne] at h; omega
    obtain ⟨_, _, _, hs_sq, hχs, hts0⟩ := hts hχb hχ_ctb; set s : F := (c * t - b) ^ k
    have hv₁_eq : v₀ + c = -(c * t - 1) / (t * s) := eq_of_sq_eq_of_quadraticChar_eq hcard4 hv₁0
      (by rw [div_pow, neg_sq, mul_pow, ht_sq, hs_sq, neg_mul_neg]
          have h := congrArg (fun z : F ↦ z⁻¹) hv₁_inv_sq; rwa [inv_inv, inv_div] at h)
      (by rw [hv₁, quadraticChar_div, quadraticChar_neg_of_odd_deg hn hcard, hχ_ct1,
            map_mul, hχt, hχs]; norm_num)
    have hχ_last : quadraticChar F (c * t * s + (c * t - 1)) = 1 := by
      have h := hv₀; rw [show v₀ = -(c * t * s + (c * t - 1)) / (t * s) by
        rw [show v₀ = (v₀ + c) - c by ring, hv₁_eq, eq_div_iff hts0, sub_mul,
          div_mul_cancel₀ _ hts0]; ring,
        quadraticChar_div, quadraticChar_neg_of_odd_deg hn hcard, map_mul, hχt, hχs] at h; omega
    exact ⟨hχb, hχ_ct1, hχ_ctb, hχ_last⟩
  · rintro ⟨hχb, hχ_ct1, hχ_ctb, hχ_last⟩
    obtain ⟨ht_sq, hχt, ht0, hs_sq, hχs, hts0⟩ := hts hχb hχ_ctb
    have hct1_ne := ne_zero_of_chi_eq (by decide) hχ_ct1; set s : F := (c * t - b) ^ k
    set u₀ : F := -t⁻¹; set v₀ : F := -(c * t * s + (c * t - 1)) / (t * s)
    have hu₁_eq : u₀ + c = (c * t - 1) / t := by
      dsimp [u₀]; rw [eq_div_iff ht0, add_mul, neg_mul, inv_mul_cancel₀ ht0]; ring
    have hv₁_eq : v₀ + c = -(c * t - 1) / (t * s) := by
      dsimp [v₀]; rw [eq_div_iff hts0, add_mul, div_mul_cancel₀ _ hts0]; ring
    have hχu₀ : quadraticChar F u₀ = 1 := by
      dsimp [u₀]; rw [quadraticChar_neg_of_odd_deg hn hcard, quadraticChar_inv_eq, hχt]; norm_num
    have hχu₁ : quadraticChar F (u₀ + c) = 1 := by
      rw [hu₁_eq, quadraticChar_div, hχ_ct1, hχt]; norm_num
    have hχv₀ : quadraticChar F v₀ = -1 := by
      dsimp [v₀]; rw [quadraticChar_div, quadraticChar_neg_of_odd_deg hn hcard, hχ_last,
        map_mul, hχt, hχs]; norm_num
    have hχv₁ : quadraticChar F (v₀ + c) = 1 := by
      rw [hv₁_eq, quadraticChar_div, quadraticChar_neg_of_odd_deg hn hcard, hχ_ct1,
        map_mul, hχt, hχs]; norm_num
    refine ⟨u₀, v₀, hχu₀, hχu₁, hχv₀, hχv₁, ?_, ?_⟩
    · rw [pow_inv_cube_eq_inv_sq hn3 hcard (ne_zero_of_chi_eq one_ne_zero hχu₀)]
      dsimp [u₀]; rw [neg_sq, inv_pow, inv_inv, ht_sq, neg_add_cancel]
    · rw [pow_inv_cube_eq_inv_sq hn3 hcard (ne_zero_of_chi_eq one_ne_zero hχv₁),
        pow_inv_cube_eq_inv_sq hn3 hcard (ne_zero_of_chi_eq one_ne_zero hχu₁),
        hu₁_eq, hv₁_eq, div_pow, div_pow, inv_div, inv_div, neg_sq, mul_pow, hs_sq,
        show t ^ 2 * -(c * t - b) / (c * t - 1) ^ 2 - t ^ 2 / (c * t - 1) ^ 2 =
          (t ^ 2 * -(c * t - b) - t ^ 2) / (c * t - 1) ^ 2 by ring,
        show t ^ 2 * -(c * t - b) - t ^ 2 = b * (c * t - 1) ^ 2 from eq_of_sub_eq_three_mul
          (b * c * t) (by linear_combination (-c * t + b - 1 - b * c ^ 2) * ht_sq + b ^ 2 * hc2),
        mul_div_cancel_right₀ b (pow_ne_zero 2 hct1_ne)]

/-- Necessary and sufficient quadratic-character condition for $B_{0001}(b) = 1$ for
$F_{3^n - 3}$ over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$. -/
theorem boomerangQuadCount_inv_cube_false_false_false_true_eq_one_iff
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    boomerangQuadCount F (3 ^ n - 3) false false false true b = 1 ↔
      quadraticChar F b = -1 ∧ quadraticChar F (b ^ ((3 ^ n + 1) / 4) + 1) = 1 ∧
      quadraticChar F (b ^ ((3 ^ n + 1) / 4) + b) = 1 ∧
      quadraticChar F (b ^ ((3 ^ n + 1) / 4) *
        (b ^ ((3 ^ n + 1) / 4) + b) ^ ((3 ^ n + 1) / 4) -
        (b ^ ((3 ^ n + 1) / 4) + 1)) = 1 := by
  have hle := boomerangQuadCount_false_false_false_true_le_one
    (card_mod_four_eq_three_of_char3 hn hcard) (hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3) b
  rw [hcard] at hle; rw [boomerangQuadCount_eq_one_iff_exists hle]
  have heq : (∃ x y : F, x ∈ quadPairSet F false false ∧ y ∈ quadPairSet F false true ∧
        unitBinomialMap F (3 ^ n - 3) x - unitBinomialMap F (3 ^ n - 3) y = b ∧
        unitBinomialMap F (3 ^ n - 3) (x + 1) - unitBinomialMap F (3 ^ n - 3) (y + 1) = b) ↔
      (∃ u₀ v₀ : F, quadraticChar F u₀ = 1 ∧ quadraticChar F (u₀ + (-1)) = 1 ∧
        quadraticChar F v₀ = -1 ∧ quadraticChar F (v₀ + (-1)) = 1 ∧
        u₀ ^ (3 ^ n - 3) + b = 0 ∧
        (v₀ + (-1)) ^ (3 ^ n - 3) - (u₀ + (-1)) ^ (3 ^ n - 3) = b) :=
    ⟨fun ⟨x, y, hx, hy, h1, h2⟩ ↦ by
      rw [mem_quadPairSet, quadSign_false] at hx
      rw [mem_quadPairSet, quadSign_false, quadSign_true] at hy
      rw [unitBinomialMap_of_quadraticChar_one_char3 hx.1,
        unitBinomialMap_of_quadraticChar_one_char3 hy.1] at h1
      rw [unitBinomialMap_of_quadraticChar_one_char3 hx.2,
        unitBinomialMap_of_quadraticChar_neg_one hy.2, sub_zero] at h2
      refine ⟨x + 1, y + 1, hx.2, ?_, hy.2, ?_, by linear_combination -h2, ?_⟩ <;>
        [exact (add_neg_cancel_right x 1).symm ▸ hx.1;
         exact (add_neg_cancel_right y 1).symm ▸ hy.1;
         (rw [add_neg_cancel_right, add_neg_cancel_right]; linear_combination h1)],
    fun ⟨u₀, v₀, hu₀, hu₁, hv₀, hv₁, h1, h2⟩ ↦ by
      have hu₁' : quadraticChar F (u₀ - 1) = 1 := by simpa [sub_eq_add_neg] using hu₁
      have hv₁' : quadraticChar F (v₀ - 1) = 1 := by simpa [sub_eq_add_neg] using hv₁
      refine ⟨u₀ - 1, v₀ - 1, (mem_quadPairSet F).mpr ⟨hu₁', by simpa⟩,
        (mem_quadPairSet F).mpr ⟨hv₁', by simpa⟩, ?_, ?_⟩
      · rw [unitBinomialMap_of_quadraticChar_one_char3 hu₁',
          unitBinomialMap_of_quadraticChar_one_char3 hv₁', sub_eq_add_neg, sub_eq_add_neg]
        linear_combination h2
      · rw [unitBinomialMap_of_quadraticChar_one_char3 (by simpa),
          unitBinomialMap_of_quadraticChar_neg_one (by simpa), sub_zero]
        linear_combination -h1⟩
  rw [heq, b00_char_iff hn hn3 hcard hb (Or.inr rfl)]
  set k : ℕ := (3 ^ n + 1) / 4; set t : F := b ^ k
  change quadraticChar F b = -1 ∧ quadraticChar F (-1 * t - 1) = -1 ∧
    quadraticChar F (-1 * t - b) = -1 ∧
    quadraticChar F (-1 * t * (-1 * t - b) ^ k + (-1 * t - 1)) = 1 ↔ _
  rw [show (-1 : F) * t - 1 = -(t + 1) by ring, show (-1 : F) * t - b = -(t + b) by ring,
    neg_pow_quarter hn (t + b), quadraticChar_neg_of_odd_deg hn hcard (t + 1),
    quadraticChar_neg_of_odd_deg hn hcard (t + b),
    show -1 * t * -(t + b) ^ k + -(t + 1) = t * (t + b) ^ k - (t + 1) by ring]
  simp only [neg_eq_iff_eq_neg]; rfl

/-- Necessary and sufficient quadratic-character condition for $B_{0010}(b) = 1$ for
$F_{3^n - 3}$ over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$. -/
theorem boomerangQuadCount_inv_cube_false_false_true_false_eq_one_iff
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    boomerangQuadCount F (3 ^ n - 3) false false true false b = 1 ↔
      quadraticChar F b = -1 ∧ quadraticChar F (b ^ ((3 ^ n + 1) / 4) - 1) = -1 ∧
      quadraticChar F (b ^ ((3 ^ n + 1) / 4) - b) = -1 ∧
      quadraticChar F (b ^ ((3 ^ n + 1) / 4) *
        (b ^ ((3 ^ n + 1) / 4) - b) ^ ((3 ^ n + 1) / 4) +
        (b ^ ((3 ^ n + 1) / 4) - 1)) = 1 := by
  have hle := boomerangQuadCount_false_false_true_false_le_one
    (card_mod_four_eq_three_of_char3 hn hcard) (hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3) b
  rw [hcard] at hle; rw [boomerangQuadCount_eq_one_iff_exists hle]
  have heq : (∃ x y : F, x ∈ quadPairSet F false false ∧ y ∈ quadPairSet F true false ∧
        unitBinomialMap F (3 ^ n - 3) x - unitBinomialMap F (3 ^ n - 3) y = b ∧
        unitBinomialMap F (3 ^ n - 3) (x + 1) - unitBinomialMap F (3 ^ n - 3) (y + 1) = b) ↔
      (∃ u₀ v₀ : F, quadraticChar F u₀ = 1 ∧ quadraticChar F (u₀ + 1) = 1 ∧
        quadraticChar F v₀ = -1 ∧ quadraticChar F (v₀ + 1) = 1 ∧
        u₀ ^ (3 ^ n - 3) + b = 0 ∧ (v₀ + 1) ^ (3 ^ n - 3) - (u₀ + 1) ^ (3 ^ n - 3) = b) :=
    ⟨fun ⟨x, y, hx, hy, h1, h2⟩ ↦ by
      rw [mem_quadPairSet, quadSign_false] at hx
      rw [mem_quadPairSet, quadSign_true, quadSign_false] at hy
      rw [unitBinomialMap_of_quadraticChar_one_char3 hx.1,
        unitBinomialMap_of_quadraticChar_neg_one hy.1, sub_zero] at h1
      rw [unitBinomialMap_of_quadraticChar_one_char3 hx.2,
        unitBinomialMap_of_quadraticChar_one_char3 hy.2] at h2
      exact ⟨x, y, hx.1, hx.2, hy.1, hy.2, by linear_combination -h1, by linear_combination h2⟩,
    fun ⟨u₀, v₀, hu₀, hu₁, hv₀, hv₁, h1, h2⟩ ↦
      ⟨u₀, v₀, (mem_quadPairSet F).mpr ⟨hu₀, hu₁⟩, (mem_quadPairSet F).mpr ⟨hv₀, hv₁⟩,
        by rw [unitBinomialMap_of_quadraticChar_one_char3 hu₀,
            unitBinomialMap_of_quadraticChar_neg_one hv₀, sub_zero]; linear_combination -h1,
        by rw [unitBinomialMap_of_quadraticChar_one_char3 hu₁,
            unitBinomialMap_of_quadraticChar_one_char3 hv₁]; linear_combination h2⟩⟩
  rw [heq, b00_char_iff hn hn3 hcard hb (Or.inl rfl)]; simp only [one_mul]

/-- Necessary and sufficient quadratic-character condition for $B_{0100}(b) = 1$ for
$F_{3^n - 3}$ over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$. -/
theorem boomerangQuadCount_inv_cube_false_true_false_false_eq_one_iff
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    boomerangQuadCount F (3 ^ n - 3) false true false false b = 1 ↔
      quadraticChar F b = 1 ∧ quadraticChar F (b ^ ((3 ^ n + 1) / 4) + b) = -1 ∧
      quadraticChar F (b ^ ((3 ^ n + 1) / 4) - 1) = -1 ∧
      quadraticChar F (b ^ ((3 ^ n + 1) / 4) *
        (b ^ ((3 ^ n + 1) / 4) + b) ^ ((3 ^ n + 1) / 4) +
        (b ^ ((3 ^ n + 1) / 4) - 1)) = 1 := by
  rw [boomerangQuadCount_swap,
    boomerangQuadCount_inv_cube_false_false_false_true_eq_one_iff hn hn3 hcard
      (neg_ne_zero.mpr hb)]
  set k : ℕ := (3 ^ n + 1) / 4
  rw [neg_pow_quarter hn b, show -(b ^ k) + 1 = -(b ^ k - 1) by ring,
    show -(b ^ k) + -b = -(b ^ k + b) by ring, neg_pow_quarter hn (b ^ k + b),
    quadraticChar_neg_of_odd_deg hn hcard b, quadraticChar_neg_of_odd_deg hn hcard (b ^ k - 1),
    quadraticChar_neg_of_odd_deg hn hcard (b ^ k + b),
    show -b ^ k * -(b ^ k + b) ^ k - -(b ^ k - 1) = b ^ k * (b ^ k + b) ^ k + (b ^ k - 1) by ring]
  simp only [neg_eq_iff_eq_neg]; tauto

/-- Necessary and sufficient quadratic-character condition for $B_{1000}(b) = 1$ for
$F_{3^n - 3}$ over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$. -/
theorem boomerangQuadCount_inv_cube_true_false_false_false_eq_one_iff
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    boomerangQuadCount F (3 ^ n - 3) true false false false b = 1 ↔
      quadraticChar F b = 1 ∧ quadraticChar F (b ^ ((3 ^ n + 1) / 4) + 1) = 1 ∧
      quadraticChar F (b ^ ((3 ^ n + 1) / 4) - b) = 1 ∧
      quadraticChar F (b ^ ((3 ^ n + 1) / 4) *
        (b ^ ((3 ^ n + 1) / 4) - b) ^ ((3 ^ n + 1) / 4) -
        (b ^ ((3 ^ n + 1) / 4) + 1)) = 1 := by
  rw [boomerangQuadCount_swap,
    boomerangQuadCount_inv_cube_false_false_true_false_eq_one_iff hn hn3 hcard
      (neg_ne_zero.mpr hb)]
  set k : ℕ := (3 ^ n + 1) / 4
  rw [neg_pow_quarter hn b, show -(b ^ k) - 1 = -(b ^ k + 1) by ring,
    show -(b ^ k) - -b = -(b ^ k - b) by ring, neg_pow_quarter hn (b ^ k - b),
    quadraticChar_neg_of_odd_deg hn hcard b, quadraticChar_neg_of_odd_deg hn hcard (b ^ k + 1),
    quadraticChar_neg_of_odd_deg hn hcard (b ^ k - b),
    show -b ^ k * -(b ^ k - b) ^ k + -(b ^ k + 1) = b ^ k * (b ^ k - b) ^ k - (b ^ k + 1) by ring]
  simp only [neg_eq_iff_eq_neg]; tauto

end BoomerangBlockCharacterizations

/-! ### 3. Hyperelliptic Character Sums and Boomerang Uniformity Upper Bound -/

section BoomerangBlocksAndBound

/-- The first hyperelliptic character sum
$\Gamma_1 = \sum_{u \in F} \chi(u(u^2 + 1))\chi(u^4 + u^3 - 1)$ appearing in the boomerang
spectrum of $F_{3^n - 3}$. -/
noncomputable def boomerangCharSumOne (F : Type*) [Field F] [Fintype F] : ℤ :=
  let _ := Classical.decEq F
  ∑ u : F, quadraticChar F (u * (u ^ 2 + 1)) * quadraticChar F (u ^ 4 + u ^ 3 - 1)

/-- Definitional unfolding of `boomerangCharSumOne`. -/
theorem boomerangCharSumOne_def (F : Type*) [Field F] [Fintype F] :
    boomerangCharSumOne F =
      let _ := Classical.decEq F
      ∑ u : F, quadraticChar F (u * (u ^ 2 + 1)) * quadraticChar F (u ^ 4 + u ^ 3 - 1) := by
  rfl

@[simp, grind =]
theorem boomerangCharSumOne_eq_sum (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    boomerangCharSumOne F =
      ∑ u : F, quadraticChar F (u * (u ^ 2 + 1)) * quadraticChar F (u ^ 4 + u ^ 3 - 1) := by
  rw [boomerangCharSumOne_def]; dsimp only
  simp_rw [decEq_congr_quadraticChar (Classical.decEq F) ‹DecidableEq F›]

/-- The second hyperelliptic character sum
$\Gamma_2 = \sum_{u \in F} \chi(u(1 - u^2))\chi(u^4 + u^3 - 1)$ appearing in the boomerang
spectrum of $F_{3^n - 3}$. -/
noncomputable def boomerangCharSumTwo (F : Type*) [Field F] [Fintype F] : ℤ :=
  let _ := Classical.decEq F
  ∑ u : F, quadraticChar F (u * (1 - u ^ 2)) * quadraticChar F (u ^ 4 + u ^ 3 - 1)

/-- Definitional unfolding of `boomerangCharSumTwo`. -/
theorem boomerangCharSumTwo_def (F : Type*) [Field F] [Fintype F] :
    boomerangCharSumTwo F =
      let _ := Classical.decEq F
      ∑ u : F, quadraticChar F (u * (1 - u ^ 2)) * quadraticChar F (u ^ 4 + u ^ 3 - 1) := by
  rfl

@[simp, grind =]
theorem boomerangCharSumTwo_eq_sum (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    boomerangCharSumTwo F =
      ∑ u : F, quadraticChar F (u * (1 - u ^ 2)) * quadraticChar F (u ^ 4 + u ^ 3 - 1) := by
  rw [boomerangCharSumTwo_def]; dsimp only
  simp_rw [decEq_congr_quadraticChar (Classical.decEq F) ‹DecidableEq F›]

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
every nonzero $b \in F^\times$ has $\beta_{F_{3^n - 3}}(1, b) = B_{0001}(b) + B_{0010}(b) +
B_{0100}(b) + B_{1000}(b)$. -/
theorem boomerangCount_unitBinomialMap_inv_cube_eq_sum_blocks
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    boomerangCount (unitBinomialMap F (3 ^ n - 3)) 1 b =
      boomerangQuadCount F (3 ^ n - 3) false false false true b +
        boomerangQuadCount F (3 ^ n - 3) false false true false b +
        boomerangQuadCount F (3 ^ n - 3) false true false false b +
        boomerangQuadCount F (3 ^ n - 3) true false false false b :=
  (boomerangCount_unitBinomialMap_of_ne (card_mod_four_eq_three_of_char3 hn hcard)
    (one_lt_three_pow_sub_three hn3) (hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3)
    (subsingleton_quadPairSet_pow_sub_inv_cube hn hn3 hcard) hb
    (fun α hα h1 ↦ False.elim
      (not_exists_quadPairSet_false_false_pow_sub_eq_one hn hn3 hcard ⟨α, hα, h1⟩))).1

private lemma not_both_boomerangQuadCount_false_false
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    ¬ (boomerangQuadCount F (3 ^ n - 3) false false false true b = 1 ∧
        boomerangQuadCount F (3 ^ n - 3) false false true false b = 1) := by
  classical
  rintro ⟨h1, h2⟩
  obtain ⟨hχb, ht1, htb, _⟩ :=
    (boomerangQuadCount_inv_cube_false_false_false_true_eq_one_iff hn hn3 hcard hb).mp h1
  obtain ⟨_, htm1, htmb, _⟩ :=
    (boomerangQuadCount_inv_cube_false_false_true_false_eq_one_iff hn hn3 hcard hb).mp h2
  set t : F := b ^ ((3 ^ n + 1) / 4)
  have ht_sq : t ^ 2 = -b := pow_quarter_sq_of_neg hn hcard hχb
  have hbp1 : quadraticChar F (b + 1) = 1 := by
    have hm : quadraticChar F (t + 1) * quadraticChar F (t - 1) = -1 := by
      rw [ht1, htm1]; norm_num
    rw [← map_mul, show (t + 1) * (t - 1) = t ^ 2 - 1 by ring, ht_sq,
      show -b - 1 = -(b + 1) by ring, quadraticChar_neg_of_odd_deg hn hcard] at hm; omega
  have hm2 : quadraticChar F (t + b) * quadraticChar F (t - b) = -1 := by
    rw [htb, htmb]; norm_num
  rw [← map_mul, show (t + b) * (t - b) = t ^ 2 - b ^ 2 by ring, ht_sq,
    show -b - b ^ 2 = -(b * (b + 1)) by ring, quadraticChar_neg_of_odd_deg hn hcard,
    map_mul, hχb, hbp1] at hm2; omega

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
every nonzero $b \in F^\times$ satisfies $\beta_{F_{3^n - 3}}(1, b) \le 1$. -/
theorem boomerangCount_unitBinomialMap_inv_cube_le_one
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    boomerangCount (unitBinomialMap F (3 ^ n - 3)) 1 b ≤ 1 := by
  classical
  have hcard4 := card_mod_four_eq_three_of_char3 hn hcard
  have hgcd : Nat.gcd (3 ^ n - 3) (Fintype.card F - 1) ∣ 2 :=
    hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3
  rw [boomerangCount_unitBinomialMap_inv_cube_eq_sum_blocks hn hn3 hcard hb]
  have hle1 := boomerangQuadCount_false_false_false_true_le_one hcard4 hgcd b
  have hle2 := boomerangQuadCount_false_false_true_false_le_one hcard4 hgcd b
  have hle3 := boomerangQuadCount_false_true_false_false_le_one hcard4 hgcd b
  have hle4 := boomerangQuadCount_true_false_false_false_le_one hcard4 hgcd b
  rcases quadraticChar_dichotomy hb with hχ | hχ
  · have hz1 : boomerangQuadCount F (3 ^ n - 3) false false false true b = 0 := by
      by_contra hne; have := (boomerangQuadCount_inv_cube_false_false_false_true_eq_one_iff
        hn hn3 hcard hb).mp (by omega); omega
    have hz2 : boomerangQuadCount F (3 ^ n - 3) false false true false b = 0 := by
      by_contra hne; have := (boomerangQuadCount_inv_cube_false_false_true_false_eq_one_iff
        hn hn3 hcard hb).mp (by omega); omega
    have hnb := not_both_boomerangQuadCount_false_false hn hn3 hcard (neg_ne_zero.mpr hb)
    rw [← boomerangQuadCount_swap (3 ^ n - 3) false true false false b,
      ← boomerangQuadCount_swap (3 ^ n - 3) true false false false b] at hnb; omega
  · have hz3 : boomerangQuadCount F (3 ^ n - 3) false true false false b = 0 := by
      by_contra hne; have := (boomerangQuadCount_inv_cube_false_true_false_false_eq_one_iff
        hn hn3 hcard hb).mp (by omega); omega
    have hz4 : boomerangQuadCount F (3 ^ n - 3) true false false false b = 0 := by
      by_contra hne; have := (boomerangQuadCount_inv_cube_true_false_false_false_eq_one_iff
        hn hn3 hcard hb).mp (by omega); omega
    have := not_both_boomerangQuadCount_false_false hn hn3 hcard hb; omega

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
the boomerang uniformity of $F_{3^n - 3}$ is at most $1$. -/
theorem boomerangUniformity_unitBinomialMap_inv_cube_le_one
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    boomerangUniformity (unitBinomialMap F (3 ^ n - 3)) ≤ 1 := by
  rw [boomerangUniformity_unitBinomialMap_le_iff (card_mod_four_eq_three_of_char3 hn hcard)]
  exact fun _ hb ↦ boomerangCount_unitBinomialMap_inv_cube_le_one hn hn3 hcard hb

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
the boomerang spectrum multiplicities $\nu_i$ of $F_{3^n - 3}$ vanish for all $i \ge 2$. -/
theorem boomerangSpectrum_inv_cube_eq_zero_of_two_le
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {i : ℕ} (hi : 2 ≤ i) :
    boomerangSpectrum (unitBinomialMap F (3 ^ n - 3)) i = 0 :=
  boomerangSpectrum_eq_zero_of_lt _
    (lt_of_le_of_lt (boomerangUniformity_unitBinomialMap_inv_cube_le_one hn hn3 hcard) hi)

end BoomerangBlocksAndBound

end Papers.arxiv_2605_23224
