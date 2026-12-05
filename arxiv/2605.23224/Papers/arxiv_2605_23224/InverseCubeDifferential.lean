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
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Differential Uniformity and Character Sums for $F_{3^n - 3}$ in Characteristic $3$

This module formalizes the differential properties of $F_{3^n - 3}(x) = x^{3^n - 3}(1 + \chi(x))$
and the auxiliary quartic and hyperelliptic quadratic-character sum identities from Section 5 of
`arXiv:2605.23224v1` over finite fields $F$ of characteristic $3$ and odd degree $n \ge 3$ over
$\mathbb{F}_3$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23224.not_exists_quadPairSet_false_false_pow_sub_eq_one`
* `Papers.arxiv_2605_23224.subsingleton_quadPairSet_pow_sub_inv_cube`
* `Papers.arxiv_2605_23224.differentialCount_unitBinomialMap_inv_cube_le_two`,
  `Papers.arxiv_2605_23224.differentialCount_unitBinomialMap_inv_cube_zero`,
  `Papers.arxiv_2605_23224.differentialUniformity_unitBinomialMap_inv_cube`,
  `Papers.arxiv_2605_23224.isLocallyAPN_unitBinomialMap_inv_cube`
* `Papers.arxiv_2605_23224.sum_quadraticChar_quartic_add_cubic_sub_one`,
  `Papers.arxiv_2605_23224.sum_quadraticChar_hyperelliptic_pair`

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 5, Thm 5.1 (`\label{DU_theorem r=-2}`, `OnAPNexponentsArxiv.tex:1108-1184`).
* Sec 5, Lem 5.3 (`\label{chi cubic lemma}`, `OnAPNexponentsArxiv.tex:1250-1270`).
* Sec 5, Lem 5.4 (`\label{chi hyperelliptic lemma}`, `OnAPNexponentsArxiv.tex:1274-1303`).
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField

/-! ### 1. Arithmetic and Irreducibility Helpers in Characteristic $3$ -/

section CharThreeHelpers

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

private lemma gcd_three_pow_sub_one_eighty {n : ℕ} (hn : Odd n) :
    Nat.gcd (3 ^ n - 1) 80 = 2 := by
  rw [Nat.gcd_comm]; rcases hn with ⟨m, rfl⟩
  have hmod : 3 ^ (2 * m + 1) % 80 = 3 ∨ 3 ^ (2 * m + 1) % 80 = 27 := by
    induction m with | zero => norm_num | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
      rcases ih with h | h <;> [right; left] <;> omega
  have := Nat.one_le_pow (2 * m + 1) 3 (by norm_num); rw [Nat.gcd_rec]
  rcases hmod with h | h
  · rw [show (3 ^ (2 * m + 1) - 1) % 80 = 2 by omega]; decide
  · rw [show (3 ^ (2 * m + 1) - 1) % 80 = 26 by omega]; decide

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

private lemma sq_pow_quarter_eq_mul_quadraticChar {F : Type*} [Field F] [Fintype F] [CharP F 3]
    [DecidableEq F] {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (a : F) :
    (a ^ ((3 ^ n + 1) / 4)) ^ 2 = a * (quadraticChar F a : F) := by
  have := three_pow_mod_eight_of_odd hn; by_cases ha : a = 0
  · subst ha; simp [show (3 ^ n + 1) / 4 ≠ 0 by omega]
  · rw [← pow_mul, show (3 ^ n + 1) / 4 * 2 = 1 + Fintype.card F / 2 by omega, pow_add, pow_one,
      ← quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne_two_char3 F) a]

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

private lemma pow_four_add_sq_sub_add_one_ne_zero {F : Type*} [Field F] [Fintype F] [CharP F 3]
    {n : ℕ} (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) (x : F) :
    x ^ 4 + x ^ 2 - x + 1 ≠ 0 := by
  intro h; have hx0 : x ≠ 0 := fun hx ↦ by subst hx; norm_num at h
  have hx10 : x ^ 10 = x ^ 3 - x ^ 2 + x + 1 := eq_of_sub_eq_three_mul
    (-x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x)
    (by linear_combination (x ^ 6 - x ^ 4 + x ^ 3 + x - 1) * h)
  have hx20 : x ^ 20 = -1 := by
    rw [show x ^ 20 = (x ^ 10) ^ 2 by ring, hx10]
    exact eq_of_sub_eq_three_mul (-x ^ 5 + x ^ 4 + 1) (by linear_combination (x ^ 2 + x - 1) * h)
  have h80 : x ^ 80 = 1 := by rw [show x ^ 80 = ((x ^ 20) ^ 2) ^ 2 by ring, hx20]; ring
  have hx2 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (gcd_three_pow_sub_one_eighty hn ▸
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr
      (hcard ▸ FiniteField.pow_card_sub_one_eq_one x hx0)) (orderOf_dvd_iff_pow_eq_one.mpr h80))
  exact hx0 (eq_of_sub_eq_three_mul 1 (by linear_combination -h + (x ^ 2 + 2) * hx2))

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
the equation $(x + 1)^{3^n - 3} - x^{3^n - 3} = 1$ has no solution $x \in S_{00}$. -/
theorem not_exists_quadPairSet_false_false_pow_sub_eq_one
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    ¬ ∃ α ∈ quadPairSet F false false, (α + 1) ^ (3 ^ n - 3) - α ^ (3 ^ n - 3) = 1 := by
  classical
  rintro ⟨α, hα, heq⟩; rw [mem_quadPairSet, quadSign_false] at hα
  have hα0 := ne_zero_of_chi_eq one_ne_zero hα.1
  have hα1 := ne_zero_of_chi_eq one_ne_zero hα.2
  rw [pow_inv_cube_eq_inv_sq hn3 hcard hα1, pow_inv_cube_eq_inv_sq hn3 hcard hα0] at heq
  have hclear : α ^ 2 - (α + 1) ^ 2 = α ^ 2 * (α + 1) ^ 2 := by
    field_simp [hα0, hα1] at heq; linear_combination heq
  set y : F := α - 1; rw [show α = y + 1 by dsimp [y]; ring] at hclear
  exact pow_four_add_sq_sub_add_one_ne_zero hn hcard y
    (eq_of_sub_eq_three_mul (-2 * y ^ 3 - 4 * y ^ 2 - 5 * y - 2) (by linear_combination -hclear))

end CharThreeHelpers

/-! ### 2. Differential Uniformity and Local-APN Property of $F_{3^n - 3}$ -/

section DifferentialInvCube

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
for every nonzero $b_0 \in F^\times$, $(x + 1)^{3^n - 3} - x^{3^n - 3} = b_0$ has at most one
solution $x \in S_{00}$. -/
theorem subsingleton_quadPairSet_pow_sub_inv_cube
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) (b₀ : F) (hb₀ : b₀ ≠ 0) :
    Set.Subsingleton
      {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ (3 ^ n - 3) - x ^ (3 ^ n - 3) = b₀} := by
  classical
  rintro x₁ ⟨hx₁, heq₁⟩ x₂ ⟨hx₂, heq₂⟩; by_contra hne
  rw [mem_quadPairSet, quadSign_false] at hx₁ hx₂
  have hx₁0 := ne_zero_of_chi_eq one_ne_zero hx₁.1; have hx₁1 := ne_zero_of_chi_eq one_ne_zero hx₁.2
  have hx₂0 := ne_zero_of_chi_eq one_ne_zero hx₂.1; have hx₂1 := ne_zero_of_chi_eq one_ne_zero hx₂.2
  set u : F := b₀⁻¹; have hu0 : u ≠ 0 := inv_ne_zero hb₀
  have hq : ∀ {x : F}, x ≠ 0 → x + 1 ≠ 0 → (x + 1) ^ (3 ^ n - 3) - x ^ (3 ^ n - 3) = b₀ →
      (x - 1) ^ 4 + (x - 1) ^ 2 - u * (x - 1) + 1 = 0 := fun {x} hx0 hx1 heq ↦ by
    rw [pow_inv_cube_eq_inv_sq hn3 hcard hx1, pow_inv_cube_eq_inv_sq hn3 hcard hx0] at heq
    have hcl : x ^ 2 - (x + 1) ^ 2 = b₀ * (x ^ 2 * (x + 1) ^ 2) := by
      field_simp [hx0, hx1] at heq; linear_combination heq
    exact eq_of_sub_eq_three_mul (-u * x - 2 * x ^ 3 + 2 * x ^ 2 - 2 * x + 1)
      (by linear_combination -u * hcl - x ^ 2 * (x + 1) ^ 2 * inv_mul_cancel₀ hb₀)
  set y₁ : F := x₁ - 1; set y₂ : F := x₂ - 1
  have hy_ne : y₁ ≠ y₂ := fun h ↦ hne (by dsimp [y₁, y₂] at h; linear_combination h)
  set c : F := -(y₁ + y₂); set d : F := y₁ * y₂
  have hlin : ∀ {y : F}, y ^ 4 + y ^ 2 - u * y + 1 = 0 → y ^ 2 + c * y + d = 0 →
      (-c ^ 3 + 2 * c * d - c - u) * y + (d ^ 2 - c ^ 2 * d - d + 1) = 0 := fun {y} h4 h2 ↦ by
    linear_combination h4 - (y ^ 2 - c * y + c ^ 2 - d + 1) * h2
  have hlin₁ := hlin (hq hx₁0 hx₁1 heq₁) (by dsimp [c, d]; ring)
  have hlin₂ := hlin (hq hx₂0 hx₂1 heq₂) (by dsimp [c, d]; ring)
  have hA : -c ^ 3 + 2 * c * d - c - u = 0 :=
    mul_right_cancel₀ (sub_ne_zero.mpr hy_ne) (by linear_combination hlin₁ - hlin₂)
  have hB : d ^ 2 - c ^ 2 * d - d + 1 = 0 := by linear_combination hlin₁ - y₁ * hA
  have hc0 : c ≠ 0 := fun hc ↦ hu0 (by rw [hc] at hA; linear_combination -hA)
  have hd_sq : (d + (c ^ 2 + 1)) ^ 2 = c ^ 2 * (c ^ 2 - 1) :=
    eq_of_sub_eq_three_mul (c ^ 2 * d + c ^ 2 + d) (by linear_combination hB)
  have hc2_ne : c ^ 2 - 1 ≠ 0 := fun hc2 ↦ by
    have hd0 : d + (c ^ 2 + 1) = 0 := eq_zero_of_pow_eq_zero (by rw [hd_sq, hc2, mul_zero])
    have hd1 : d = 1 := eq_of_sub_eq_three_mul (-1) (by linear_combination hd0 - hc2)
    rw [hd1] at hA; exact hu0 (by linear_combination -hA - c * hc2)
  have hc_p1 : c + 1 ≠ 0 := fun h ↦ hc2_ne (by linear_combination (c - 1) * h)
  have hc_m1 : c - 1 ≠ 0 := fun h ↦ hc2_ne (by linear_combination (c + 1) * h)
  have hχ_c2 : quadraticChar F (c ^ 2 - 1) = 1 := (quadraticChar_one_iff_isSquare hc2_ne).mpr
    ⟨(d + (c ^ 2 + 1)) / c, by
      rw [div_mul_div_comm, ← sq, ← sq, hd_sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc0)]⟩
  have hχ_pm : quadraticChar F (c + 1) = quadraticChar F (c - 1) := by
    have hmul : quadraticChar F (c + 1) * quadraticChar F (c - 1) = 1 := by
      rw [← map_mul, show (c + 1) * (c - 1) = c ^ 2 - 1 by ring, hχ_c2]
    rcases quadraticChar_dichotomy hc_p1 with h1 | hm1 <;>
      rcases quadraticChar_dichotomy hc_m1 with h2 | hm2 <;> simp_all
  set k : ℕ := (3 ^ n + 1) / 4; set s : F := (c ^ 2 - 1) ^ k
  have hs_sq : s ^ 2 = c ^ 2 - 1 := pow_quarter_sq_of_pos hn hcard hχ_c2
  have hχ_s : quadraticChar F s = 1 := by dsimp [s]; rw [quadraticChar_pow_quarter hn, hχ_c2]
  have hd_pm := sq_eq_sq_iff_eq_or_eq_neg.mp
    (show (d + (c ^ 2 + 1)) ^ 2 = (c * s) ^ 2 by rw [hd_sq, mul_pow, hs_sq])
  set e : F := if d + (c ^ 2 + 1) = c * s then 1 else -1
  have he_sq : e ^ 2 = 1 := by dsimp [e]; split_ifs <;> ring
  have hd_eq : d = -(c ^ 2 + 1) + e * c * s := by
    dsimp [e]
    split_ifs with h' <;> [linear_combination h'; linear_combination hd_pm.resolve_left h']
  set u_p : F := (c + 1) ^ k; set u_m : F := (c - 1) ^ k
  have hup_mul_um : u_p * u_m = s := by
    dsimp [u_p, u_m, s]; rw [← mul_pow, show (c + 1) * (c - 1) = c ^ 2 - 1 by ring]
  set ec : F := (quadraticChar F (c + 1) : F)
  have hdiff_sq : (u_p - u_m) ^ 2 = 2 * ec * c + s := eq_of_sub_eq_three_mul (-(u_p * u_m)) (by
    linear_combination sq_pow_quarter_eq_mul_quadraticChar hn hcard (c + 1) +
      (by rw [sq_pow_quarter_eq_mul_quadraticChar hn hcard (c - 1), ← hχ_pm] :
        u_m ^ 2 = (c - 1) * ec) + hup_mul_um)
  have hdisc_id : c ^ 2 - d = (y₁ - y₂) ^ 2 := by
    dsimp [c, d]; exact eq_of_sub_eq_three_mul (y₁ * y₂) (by ring)
  have hdisc_ne : c ^ 2 - d ≠ 0 := hdisc_id ▸ pow_ne_zero 2 (sub_ne_zero.mpr hy_ne)
  have hχ_disc : quadraticChar F (c ^ 2 - d) = 1 :=
    (quadraticChar_one_iff_isSquare hdisc_ne).mpr ⟨y₁ - y₂, by rw [hdisc_id]; ring⟩
  have hc2_sub_d : c ^ 2 - d = s * (2 * e * c - s) :=
    eq_of_sub_eq_three_mul (c ^ 2 - e * c * s) (by linear_combination -hd_eq + hs_sq)
  have hec_sq : ec ^ 2 = 1 := by
    dsimp [ec]
    rcases quadraticChar_dichotomy hc_p1 with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have he_eq_ec : e = ec := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he_sq.trans hec_sq.symm) with h_eq | he_neg
    · exact h_eq
    · have hbad : c ^ 2 - d = -(s * (u_p - u_m) ^ 2) := by rw [hc2_sub_d, he_neg, hdiff_sq]; ring
      have hupm_ne : u_p - u_m ≠ 0 := fun h0 ↦ hdisc_ne (by rw [hbad, h0]; ring)
      have hχ_bad : quadraticChar F (c ^ 2 - d) = -1 := by
        rw [hbad, quadraticChar_neg_of_odd_deg hn hcard, map_mul, hχ_s, one_mul,
          quadraticChar_sq_one' hupm_ne]
      omega
  have hprod_id : x₁ * x₂ * (x₁ + 1) * (x₂ + 1) = -(c ^ 2 * s * (u_p - u_m) ^ 2) := by
    have hstep1 : x₁ * x₂ * (x₁ + 1) * (x₂ + 1) = (d + 1) ^ 2 - c ^ 2 := by
      rw [show x₁ = y₁ + 1 by dsimp [y₁]; ring, show x₂ = y₂ + 1 by dsimp [y₂]; ring]
      dsimp [c, d]; exact eq_of_sub_eq_three_mul
        (y₁ ^ 2 * y₂ + y₁ ^ 2 + y₁ * y₂ ^ 2 + 3 * y₁ * y₂ + 2 * y₁ + y₂ ^ 2 + 2 * y₂ + 1)
        (by ring)
    rw [hstep1, show (d + 1) ^ 2 - c ^ 2 = -(c ^ 2 * s * (2 * e * c + s)) by
      rw [hd_eq]; exact eq_of_sub_eq_three_mul (c ^ 2 * s ^ 2)
        (by linear_combination c ^ 2 * s ^ 2 * he_sq - c ^ 2 * hs_sq), he_eq_ec, hdiff_sq]
  have hupm_ne : u_p - u_m ≠ 0 := fun h0 ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero hx₁0 hx₂0) hx₁1) hx₂1 (by rw [hprod_id, h0]; ring)
  have hχ_lhs : quadraticChar F (x₁ * x₂ * (x₁ + 1) * (x₂ + 1)) = 1 := by
    rw [map_mul, map_mul, map_mul, hx₁.1, hx₂.1, hx₁.2, hx₂.2]; norm_num
  have hχ_rhs : quadraticChar F (x₁ * x₂ * (x₁ + 1) * (x₂ + 1)) = -1 := by
    rw [hprod_id, quadraticChar_neg_of_odd_deg hn hcard, map_mul, map_mul,
      quadraticChar_sq_one' hc0, hχ_s, quadraticChar_sq_one' hupm_ne]; norm_num
  omega

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
every nonzero output difference $b \in F^\times$ of $F_{3^n - 3}$ at input difference $1$ has at
most $2$ solutions: $\delta_{F_{3^n - 3}}(1, b) \le 2$. -/
theorem differentialCount_unitBinomialMap_inv_cube_le_two
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) {b : F} (hb : b ≠ 0) :
    differentialCount (unitBinomialMap F (3 ^ n - 3)) 1 b ≤ 2 :=
  differentialCount_unitBinomialMap_le_two (card_mod_four_eq_three_of_char3 hn hcard)
    (one_lt_three_pow_sub_three hn3) (hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3)
    (subsingleton_quadPairSet_pow_sub_inv_cube hn hn3 hcard) hb

/-- Over a finite field $F$ of cardinality $3^n$ with $n \ge 3$ odd,
$\delta_{F_{3^n - 3}}(1, 0) = (3^n + 1) / 4$. -/
theorem differentialCount_unitBinomialMap_inv_cube_zero
    {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    differentialCount (unitBinomialMap F (3 ^ n - 3)) 1 0 = (3 ^ n + 1) / 4 :=
  (differentialCount_unitBinomialMap_zero (card_mod_four_eq_three_of_char3 hn hcard)
    (one_lt_three_pow_sub_three hn3) (hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3)).trans
    (by rw [hcard])

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
the differential uniformity of $F_{3^n - 3}$ is $(3^n + 1) / 4$. -/
theorem differentialUniformity_unitBinomialMap_inv_cube
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    differentialUniformity (unitBinomialMap F (3 ^ n - 3)) = (3 ^ n + 1) / 4 :=
  (differentialUniformity_unitBinomialMap (card_mod_four_eq_three_of_char3 hn hcard)
    (one_lt_three_pow_sub_three hn3) (hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3)
    (subsingleton_quadPairSet_pow_sub_inv_cube hn hn3 hcard)).trans (by rw [hcard])

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n \ge 3$ over $\mathbb{F}_3$,
the binomial $F_{3^n - 3}$ is locally-APN. -/
theorem isLocallyAPN_unitBinomialMap_inv_cube
    {F : Type*} [Field F] [Fintype F] [CharP F 3] {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) (hcard : Fintype.card F = 3 ^ n) :
    IsLocallyAPN (unitBinomialMap F (3 ^ n - 3)) :=
  isLocallyAPN_unitBinomialMap (card_mod_four_eq_three_of_char3 hn hcard)
    (one_lt_three_pow_sub_three hn3) (hcard ▸ gcd_three_pow_sub_three_dvd_two hn hn3)
    (subsingleton_quadPairSet_pow_sub_inv_cube hn hn3 hcard)

end DifferentialInvCube

/-! ### 3. Quartic and Hyperelliptic Character Sum Lemmas -/

section QuarticAndHyperellipticCharacterSums

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n$ over $\mathbb{F}_3$,
$\sum_{x \in F} \chi(x^4 + x^3 - 1) = -1$. -/
theorem sum_quadraticChar_quartic_add_cubic_sub_one
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) :
    (∑ x : F, quadraticChar F (x ^ 4 + x ^ 3 - 1)) = -1 := by
  have hneg1 := quadraticChar_neg_one_of_card_mod_four_eq_three
    (card_mod_four_eq_three_of_char3 hn hcard)
  set S : ℤ := ∑ x : F, quadraticChar F (x ^ 4 + x ^ 3 - 1)
  have hs1 : S = -1 + ∑ x ∈ univ.erase (0 : F), quadraticChar F (x ^ 4 + x ^ 3 - 1) := by
    dsimp [S]; rw [← add_sum_erase _ _ (mem_univ (0 : F))]; simp [hneg1]
  have hinv : (∑ x ∈ univ.erase (0 : F), quadraticChar F (x ^ 4 + x ^ 3 - 1)) =
      -∑ y ∈ univ.erase (0 : F), quadraticChar F (y ^ 4 - y - 1) := by
    rw [← sum_neg_distrib]
    refine Finset.sum_bij (fun x _ ↦ x⁻¹)
      (fun _ hx ↦ mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp hx).1, mem_univ _⟩)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun y hy ↦ ⟨y⁻¹, mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp hy).1, mem_univ _⟩, inv_inv y⟩)
      (fun x hx ↦ ?_)
    have hx0 := (mem_erase.mp hx).1
    rw [show x ^ 4 + x ^ 3 - 1 = -((x⁻¹) ^ 4 - x⁻¹ - 1) * (x ^ 2) ^ 2 by field_simp [hx0]; ring,
      map_mul, quadraticChar_neg_of_odd_deg hn hcard, quadraticChar_sq_one' (pow_ne_zero 2 hx0),
      mul_one]
  have hs2 : S = -1 + ∑ y ∈ univ.erase (0 : F), quadraticChar F (y ^ 4 - y - 1) := by
    have hsplit2 : (∑ y : F, quadraticChar F (y ^ 4 - y - 1)) =
        -1 + ∑ y ∈ univ.erase (0 : F), quadraticChar F (y ^ 4 - y - 1) := by
      rw [← add_sum_erase _ _ (mem_univ (0 : F))]; simp [hneg1]
    rw [← hsplit2, ← Equiv.sum_comp (Equiv.addRight (1 : F))]
    dsimp [S]; refine sum_congr rfl fun x _ ↦ ?_
    change quadraticChar F (x ^ 4 + x ^ 3 - 1) = quadraticChar F ((x + 1) ^ 4 - (x + 1) - 1)
    congr 1; exact eq_of_sub_eq_three_mul (-(x ^ 3 + 2 * x ^ 2 + x)) (by ring)
  omega

/-- Over a finite field $F$ of characteristic $3$ and odd degree $n$ over $\mathbb{F}_3$,
$\sum_{x \in F} \chi(x(x^2 + 1))\chi(x^4 + x^3 - 1) +
\sum_{x \in F} \chi(x^4 - 1)\chi(x^4 + x^3 - 1) = -1$. -/
theorem sum_quadraticChar_hyperelliptic_pair
    {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F] {n : ℕ}
    (hn : Odd n) (hcard : Fintype.card F = 3 ^ n) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1)) * quadraticChar F (x ^ 4 + x ^ 3 - 1)) +
      (∑ x : F, quadraticChar F (x ^ 4 - 1) * quadraticChar F (x ^ 4 + x ^ 3 - 1)) = -1 := by
  have hneg1 := quadraticChar_neg_one_of_card_mod_four_eq_three
    (card_mod_four_eq_three_of_char3 hn hcard)
  let g : F → ℤ := fun x ↦ quadraticChar F (x ^ 2 + 1) * quadraticChar F (x ^ 4 + x ^ 3 - 1) *
    (quadraticChar F x + quadraticChar F (x ^ 2 - 1))
  let p : F → ℤ := fun y ↦ quadraticChar F (y ^ 2 - y - 1) *
    quadraticChar F (y ^ 4 - y ^ 3 + y + 1) *
    (quadraticChar F (y + 1) + quadraticChar F (y ^ 2 - y))
  let h : F → ℤ := fun z ↦ quadraticChar F (z ^ 2 + z - 1) *
    quadraticChar F (z ^ 4 + z ^ 3 - z + 1) *
    (quadraticChar F (z ^ 2 + z) + quadraticChar F (1 - z))
  have hcomb :
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1)) * quadraticChar F (x ^ 4 + x ^ 3 - 1)) +
        (∑ x : F, quadraticChar F (x ^ 4 - 1) * quadraticChar F (x ^ 4 + x ^ 3 - 1)) =
      ∑ x : F, g x := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun x _ ↦ ?_
    dsimp [g]; rw [map_mul, show x ^ 4 - 1 = (x ^ 2 + 1) * (x ^ 2 - 1) by ring, map_mul]; ring
  set A : ℤ := ∑ x : F, g x
  have hsh1 : A = ∑ y : F, p y := by
    dsimp [A]; rw [← Equiv.sum_comp (Equiv.addRight (1 : F))]
    refine sum_congr rfl fun y _ ↦ ?_; change g (y + 1) = p y; dsimp [g, p]
    rw [eq_of_sub_eq_three_mul (y + 1) (show (y + 1) ^ 2 + 1 - (y ^ 2 - y - 1) = _ by ring),
      eq_of_sub_eq_three_mul (2 * y ^ 3 + 3 * y ^ 2 + 2 * y)
        (show (y + 1) ^ 4 + (y + 1) ^ 3 - 1 - (y ^ 4 - y ^ 3 + y + 1) = _ by ring),
      eq_of_sub_eq_three_mul y (show (y + 1) ^ 2 - 1 - (y ^ 2 - y) = _ by ring)]
  have hinv : (∑ y ∈ univ.erase (0 : F), p y) = -∑ z ∈ univ.erase (0 : F), h z := by
    rw [← sum_neg_distrib]
    refine Finset.sum_bij (fun y _ ↦ y⁻¹)
      (fun _ hy ↦ mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp hy).1, mem_univ _⟩)
      (fun _ _ _ _ heq ↦ inv_injective heq)
      (fun z hz ↦ ⟨z⁻¹, mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp hz).1, mem_univ _⟩, inv_inv z⟩)
      (fun y hy ↦ ?_)
    set z : F := y⁻¹; have hz0 : z ≠ 0 := inv_ne_zero (mem_erase.mp hy).1
    dsimp [p, h]; rw [(inv_inv y).symm]
    have hsq1 := quadraticChar_sq_one' (inv_ne_zero hz0)
    rw [show (z⁻¹) ^ 2 - z⁻¹ - 1 = -(z ^ 2 + z - 1) * (z⁻¹) ^ 2 by field_simp [hz0]; ring,
      map_mul, quadraticChar_neg_of_odd_deg hn hcard, hsq1, mul_one,
      show (z⁻¹) ^ 4 - (z⁻¹) ^ 3 + z⁻¹ + 1 =
        (z ^ 4 + z ^ 3 - z + 1) * ((z ^ 2)⁻¹) ^ 2 by field_simp [hz0]; ring,
      map_mul, quadraticChar_sq_one' (inv_ne_zero (pow_ne_zero 2 hz0)), mul_one,
      show z⁻¹ + 1 = (z ^ 2 + z) * (z⁻¹) ^ 2 by field_simp [hz0]; ring, map_mul, hsq1, mul_one,
      show (z⁻¹) ^ 2 - z⁻¹ = (1 - z) * (z⁻¹) ^ 2 by field_simp [hz0], map_mul, hsq1, mul_one]; ring
  have hsh2 : (∑ z : F, h z) = A := by
    dsimp [A]; rw [← Equiv.sum_comp (Equiv.subLeft (1 : F))]
    refine sum_congr rfl fun w _ ↦ ?_; change h (1 - w) = g w; dsimp [h, g]
    rw [eq_of_sub_eq_three_mul (-w) (show (1 - w) ^ 2 + (1 - w) - 1 - (w ^ 2 + 1) = _ by ring),
      eq_of_sub_eq_three_mul (-2 * w ^ 3 + 3 * w ^ 2 - 2 * w + 1)
        (show (1 - w) ^ 4 + (1 - w) ^ 3 - (1 - w) + 1 - (w ^ 4 + w ^ 3 - 1) = _ by ring),
      eq_of_sub_eq_three_mul (-w + 1) (show (1 - w) ^ 2 + (1 - w) - (w ^ 2 - 1) = _ by ring),
      show 1 - (1 - w) = w by ring]; ring
  have hp0 : p 0 = -1 := by dsimp [p]; simp [hneg1]
  have hh0 : h 0 = -1 := by dsimp [h]; simp [hneg1]
  have := (add_sum_erase univ p (mem_univ (0 : F))).symm
  have := (add_sum_erase univ h (mem_univ (0 : F))).symm; omega

end QuarticAndHyperellipticCharacterSums

end Papers.arxiv_2605_23224
