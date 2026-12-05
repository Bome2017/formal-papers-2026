module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "Exact
   certification of a positive-order Rényi additivity violation for an explicit channel pair",
   arXiv:2608.17376, https://arxiv.org/abs/2608.17376. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17376.JointSpectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Interval Certificates and Theorem 1 (`arXiv:2608.17376`, Sections 1 and 6)

This module proves the master scalar inequality `A(p)² > B(p)` on `(0, 1/22]` by BOTH independent
methods presented in Section 6 of `arXiv:2608.17376`, and deduces **Theorem 1** (`thm:main`,
`main.tex:127-136`):

1. **Staircase argument (Section 6.1, `main.tex:426-447`)**: using monotonicity of `p ↦ x^p` for
   `0 < x < 1` and exact integer-power enclosures on the exact 10-point partition
   `0, 1/100, 1/50, 3/100, 7/200, 1/25, 21/500, 11/250, 9/200, 1/22`, proves `A(r)² > B(l)` on
   every cell `[l, r]` (`master_ineq_staircase`).
2. **Derivative argument (Section 6.2, `main.tex:449-460`)**: proves elementary `artanh`
   logarithm enclosures `2y ≤ ln((1 + y)/(1 - y)) ≤ 2y + (2/3) y³/(1 - y²)` for `0 ≤ y < 1`,
   encloses `-ln q` for all seven rational bases of `A` and `B`, shows `D'(p) < 0` on `[0, 1/22]`
   where `D(p) = A(p)² - B(p)`, and combines with `D(1/22) > 0` to prove `D(p) > 0` on
   `[0, 1/22]` (`master_ineq_derivative`).
3. **Theorem 1 (`renyi_additivity_violation`)**: for every `p ∈ (0, 1/22]`,
   `S_p^{min}(𝒩_R ⊗ 𝒩_{S̄}) < S_p^{min}(𝒩_R) + S_p^{min}(𝒩_{S̄})`.
4. **Non-vacuity witness (`witness_nonvacuity`)**: concrete non-degenerate instantiation at
   `p = 1/22` together with a non-diagonal pure density matrix on `ℂ⁴`.
-/

public section

namespace Papers.arxiv_2608_17376

open Cslib.Quantum
open scoped ComplexOrder

section RationalPowerBounds

/-- Exact rational lower bound on `x ^ (a / (b₁ * b₂))` certified by integer powers
`((m ^ b₁) ^ b₂) * q ^ a ≤ p ^ a * ((n ^ b₁) ^ b₂)` (`main.tex:412-424`). -/
theorem rat_le_rpow_of_nat_pow_le {x : ℝ} {p q m n a b₁ b₂ : ℕ}
    (hx : x = (p : ℝ) / q) (hq : 0 < q) (hn : 0 < n) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h : ((m ^ b₁) ^ b₂) * (q ^ a) ≤ (p ^ a) * ((n ^ b₁) ^ b₂)) :
    (m : ℝ) / n ≤ x ^ ((a : ℝ) / ((b₁ * b₂ : ℕ) : ℝ)) := by
  set b : ℕ := b₁ * b₂
  have hb_pos : 0 < b := Nat.mul_pos hb₁ hb₂
  have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hx_nn : 0 ≤ x := by rw [hx]; positivity
  have hmn_nn : 0 ≤ (m : ℝ) / n := by positivity
  have hnat : (m ^ b) * (q ^ a) ≤ (p ^ a) * (n ^ b) := by
    simpa only [b, pow_mul] using h
  have hreal : ((m ^ b : ℕ) : ℝ) * ((q ^ a : ℕ) : ℝ) ≤
      ((p ^ a : ℕ) : ℝ) * ((n ^ b : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpow : ((m : ℝ) / n) ^ b ≤ x ^ a := by
    rw [hx, div_pow, div_pow]
    have hnb_pos : (0 : ℝ) < (n : ℝ) ^ b := pow_pos (Nat.cast_pos.mpr hn) b
    have hqa_pos : (0 : ℝ) < (q : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hq) a
    rw [div_le_div_iff₀ hnb_pos hqa_pos]
    simpa only [Nat.cast_pow] using hreal
  have hrpow : (((m : ℝ) / n) ^ b) ^ (1 / (b : ℝ)) ≤ (x ^ a) ^ (1 / (b : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hmn_nn b) hpow (by positivity)
  have hL : (((m : ℝ) / n) ^ b) ^ (1 / (b : ℝ)) = (m : ℝ) / n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmn_nn, mul_one_div_cancel hbR_pos.ne',
      Real.rpow_one]
  have hR : (x ^ a) ^ (1 / (b : ℝ)) = x ^ ((a : ℝ) / (b : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn, mul_one_div]
  rw [hL, hR] at hrpow
  exact hrpow

/-- Exact rational upper bound on `x ^ (a / (b₁ * b₂))` certified by integer powers
`p ^ a * ((n ^ b₁) ^ b₂) ≤ ((m ^ b₁) ^ b₂) * q ^ a` (`main.tex:412-424`). -/
theorem rpow_le_rat_of_nat_pow_le {x : ℝ} {p q m n a b₁ b₂ : ℕ}
    (hx : x = (p : ℝ) / q) (hq : 0 < q) (hn : 0 < n) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h : (p ^ a) * ((n ^ b₁) ^ b₂) ≤ ((m ^ b₁) ^ b₂) * (q ^ a)) :
    x ^ ((a : ℝ) / ((b₁ * b₂ : ℕ) : ℝ)) ≤ (m : ℝ) / n := by
  set b : ℕ := b₁ * b₂
  have hb_pos : 0 < b := Nat.mul_pos hb₁ hb₂
  have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hx_nn : 0 ≤ x := by rw [hx]; positivity
  have hmn_nn : 0 ≤ (m : ℝ) / n := by positivity
  have hnat : (p ^ a) * (n ^ b) ≤ (m ^ b) * (q ^ a) := by
    simpa only [b, pow_mul] using h
  have hreal : ((p ^ a : ℕ) : ℝ) * ((n ^ b : ℕ) : ℝ) ≤
      ((m ^ b : ℕ) : ℝ) * ((q ^ a : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpow : x ^ a ≤ ((m : ℝ) / n) ^ b := by
    rw [hx, div_pow, div_pow]
    have hnb_pos : (0 : ℝ) < (n : ℝ) ^ b := pow_pos (Nat.cast_pos.mpr hn) b
    have hqa_pos : (0 : ℝ) < (q : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hq) a
    rw [div_le_div_iff₀ hqa_pos hnb_pos]
    simpa only [Nat.cast_pow] using hreal
  have hrpow : (x ^ a) ^ (1 / (b : ℝ)) ≤ (((m : ℝ) / n) ^ b) ^ (1 / (b : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hx_nn a) hpow (by positivity)
  have hL : (x ^ a) ^ (1 / (b : ℝ)) = x ^ ((a : ℝ) / (b : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn, mul_one_div]
  have hR : (((m : ℝ) / n) ^ b) ^ (1 / (b : ℝ)) = (m : ℝ) / n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmn_nn, mul_one_div_cancel hbR_pos.ne',
      Real.rpow_one]
  rw [hL, hR] at hrpow
  exact hrpow

/-- `A` is antitone on `ℝ` since all three bases lie in `(0, 1)`. -/
theorem A_antitone : Antitone A := by
  intro p q hpq
  rw [A_eq, A_eq]
  have h1 : (2 / 3 : ℝ) ^ q ≤ (2 / 3 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpq
  have h2 : (99097 / 300000 : ℝ) ^ q ≤ (99097 / 300000 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpq
  have h3 : (301 / 100000 : ℝ) ^ q ≤ (301 / 100000 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpq
  linarith

/-- `B` is antitone on `ℝ` since all four bases lie in `(0, 1)`. -/
theorem B_antitone : Antitone B := by
  intro p q hpq
  rw [B_eq, B_eq]
  have h1 : (5 / 46 : ℝ) ^ q ≤ (5 / 46 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpq
  have h2 : (18 / 161 : ℝ) ^ q ≤ (18 / 161 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpq
  have h3 : (51 / 322 : ℝ) ^ q ≤ (51 / 322 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpq
  have h4 : (39 / 322 : ℝ) ^ q ≤ (39 / 322 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpq
  linarith

/-- Master integer-certified cell comparison `B(l) < A(r)²` for rational endpoints `l` and `r`. -/
private theorem cell_B_lt_A_sq {l r : ℝ}
    {al bl₁ bl₂ ar br₁ br₂ den m1 m2 m3 k1 k2 k3 k4 : ℕ}
    (hl : l = (al : ℝ) / ((bl₁ * bl₂ : ℕ) : ℝ))
    (hr : r = (ar : ℝ) / ((br₁ * br₂ : ℕ) : ℝ))
    (hden : 0 < den) (hbl₁ : 0 < bl₁) (hbl₂ : 0 < bl₂) (hbr₁ : 0 < br₁) (hbr₂ : 0 < br₂)
    (hm1 : ((m1 ^ br₁) ^ br₂) * (3 ^ ar) ≤ (2 ^ ar) * ((den ^ br₁) ^ br₂))
    (hm2 : ((m2 ^ br₁) ^ br₂) * (300000 ^ ar) ≤ (99097 ^ ar) * ((den ^ br₁) ^ br₂))
    (hm3 : ((m3 ^ br₁) ^ br₂) * (100000 ^ ar) ≤ (301 ^ ar) * ((den ^ br₁) ^ br₂))
    (hk1 : (5 ^ al) * ((den ^ bl₁) ^ bl₂) ≤ ((k1 ^ bl₁) ^ bl₂) * (46 ^ al))
    (hk2 : (18 ^ al) * ((den ^ bl₁) ^ bl₂) ≤ ((k2 ^ bl₁) ^ bl₂) * (161 ^ al))
    (hk3 : (51 ^ al) * ((den ^ bl₁) ^ bl₂) ≤ ((k3 ^ bl₁) ^ bl₂) * (322 ^ al))
    (hk4 : (39 ^ al) * ((den ^ bl₁) ^ bl₂) ≤ ((k4 ^ bl₁) ^ bl₂) * (322 ^ al))
    (hgap : 2 * (k1 + k2 + k3 + k4) * den < (m1 + m2 + m3) * (m1 + m2 + m3)) :
    B l < (A r) ^ 2 := by
  have ha1 : (m1 : ℝ) / den ≤ (2 / 3 : ℝ) ^ r := by
    rw [hr]
    exact rat_le_rpow_of_nat_pow_le (by norm_num) (by norm_num) hden hbr₁ hbr₂ hm1
  have ha2 : (m2 : ℝ) / den ≤ (99097 / 300000 : ℝ) ^ r := by
    rw [hr]
    exact rat_le_rpow_of_nat_pow_le (by norm_num) (by norm_num) hden hbr₁ hbr₂ hm2
  have ha3 : (m3 : ℝ) / den ≤ (301 / 100000 : ℝ) ^ r := by
    rw [hr]
    exact rat_le_rpow_of_nat_pow_le (by norm_num) (by norm_num) hden hbr₁ hbr₂ hm3
  have hb1 : (5 / 46 : ℝ) ^ l ≤ (k1 : ℝ) / den := by
    rw [hl]
    exact rpow_le_rat_of_nat_pow_le (by norm_num) (by norm_num) hden hbl₁ hbl₂ hk1
  have hb2 : (18 / 161 : ℝ) ^ l ≤ (k2 : ℝ) / den := by
    rw [hl]
    exact rpow_le_rat_of_nat_pow_le (by norm_num) (by norm_num) hden hbl₁ hbl₂ hk2
  have hb3 : (51 / 322 : ℝ) ^ l ≤ (k3 : ℝ) / den := by
    rw [hl]
    exact rpow_le_rat_of_nat_pow_le (by norm_num) (by norm_num) hden hbl₁ hbl₂ hk3
  have hb4 : (39 / 322 : ℝ) ^ l ≤ (k4 : ℝ) / den := by
    rw [hl]
    exact rpow_le_rat_of_nat_pow_le (by norm_num) (by norm_num) hden hbl₁ hbl₂ hk4
  have hAlb : ((m1 + m2 + m3 : ℕ) : ℝ) / den ≤ A r := by
    rw [A_eq]
    push_cast
    linarith [show ((m1 : ℝ) + m2 + m3) / den = (m1 : ℝ) / den + (m2 : ℝ) / den + (m3 : ℝ) / den
      by ring]
  have hBub : B l ≤ (2 * ((k1 + k2 + k3 + k4 : ℕ) : ℝ)) / den := by
    rw [B_eq]
    push_cast
    linarith [show 2 * ((k1 : ℝ) + k2 + k3 + k4) / den =
      2 * ((k1 : ℝ) / den) + 2 * ((k2 : ℝ) / den) +
        2 * ((k3 : ℝ) / den) + 2 * ((k4 : ℝ) / den) by ring]
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hgapR : 2 * ((k1 + k2 + k3 + k4 : ℕ) : ℝ) * (den : ℝ) <
      ((m1 + m2 + m3 : ℕ) : ℝ) * ((m1 + m2 + m3 : ℕ) : ℝ) := by
    exact_mod_cast hgap
  have hstrict : (2 * ((k1 + k2 + k3 + k4 : ℕ) : ℝ)) / den <
      (((m1 + m2 + m3 : ℕ) : ℝ) / den) ^ 2 := by
    rw [div_pow, div_lt_div_iff₀ hden_pos (sq_pos_of_pos hden_pos)]
    nlinarith
  have hsq : (((m1 + m2 + m3 : ℕ) : ℝ) / den) ^ 2 ≤ (A r) ^ 2 := by
    have hnn : 0 ≤ ((m1 + m2 + m3 : ℕ) : ℝ) / den := by positivity
    nlinarith
  linarith

end RationalPowerBounds

section StaircaseProof

private theorem staircase_cell_0 : B 0 < (A (1 / 100)) ^ 2 :=
  cell_B_lt_A_sq (al := 0) (bl₁ := 1) (bl₂ := 1) (ar := 1) (br₁ := 10) (br₂ := 10)
    (den := 100) (m1 := 99) (m2 := 98) (m3 := 94) (k1 := 100) (k2 := 100) (k3 := 100) (k4 := 100)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem staircase_cell_1 : B (1 / 100) < (A (1 / 50)) ^ 2 :=
  cell_B_lt_A_sq (al := 1) (bl₁ := 10) (bl₂ := 10) (ar := 1) (br₁ := 10) (br₂ := 5)
    (den := 100) (m1 := 99) (m2 := 97) (m3 := 89) (k1 := 98) (k2 := 98) (k3 := 99) (k4 := 98)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem staircase_cell_2 : B (1 / 50) < (A (3 / 100)) ^ 2 :=
  cell_B_lt_A_sq (al := 1) (bl₁ := 10) (bl₂ := 5) (ar := 3) (br₁ := 10) (br₂ := 10)
    (den := 100) (m1 := 98) (m2 := 96) (m3 := 84) (k1 := 96) (k2 := 96) (k3 := 97) (k4 := 96)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem staircase_cell_3 : B (3 / 100) < (A (7 / 200)) ^ 2 :=
  cell_B_lt_A_sq (al := 3) (bl₁ := 10) (bl₂ := 10) (ar := 7) (br₁ := 20) (br₂ := 10)
    (den := 100) (m1 := 98) (m2 := 96) (m3 := 81) (k1 := 94) (k2 := 94) (k3 := 95) (k4 := 94)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem staircase_cell_4 : B (7 / 200) < (A (1 / 25)) ^ 2 :=
  cell_B_lt_A_sq (al := 7) (bl₁ := 20) (bl₂ := 10) (ar := 1) (br₁ := 5) (br₂ := 5)
    (den := 500) (m1 := 491) (m2 := 478) (m3 := 396)
    (k1 := 463) (k2 := 464) (k3 := 469) (k4 := 465)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem staircase_cell_5 : B (1 / 25) < (A (21 / 500)) ^ 2 :=
  cell_B_lt_A_sq (al := 1) (bl₁ := 5) (bl₂ := 5) (ar := 21) (br₁ := 25) (br₂ := 20)
    (den := 500) (m1 := 491) (m2 := 477) (m3 := 391)
    (k1 := 458) (k2 := 459) (k3 := 465) (k4 := 460)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem staircase_cell_6 : B (21 / 500) < (A (11 / 250)) ^ 2 :=
  cell_B_lt_A_sq (al := 21) (bl₁ := 25) (bl₂ := 20) (ar := 11) (br₁ := 25) (br₂ := 10)
    (den := 2000) (m1 := 1964) (m2 := 1904) (m3 := 1549)
    (k1 := 1823) (k2 := 1825) (k3 := 1852) (k4 := 1831)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem staircase_cell_7 : B (11 / 250) < (A (9 / 200)) ^ 2 :=
  cell_B_lt_A_sq (al := 11) (bl₁ := 25) (bl₂ := 10) (ar := 9) (br₁ := 20) (br₂ := 10)
    (den := 2000) (m1 := 1963) (m2 := 1902) (m3 := 1540)
    (k1 := 1814) (k2 := 1817) (k3 := 1845) (k4 := 1823)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem staircase_cell_8 : B (9 / 200) < (A (1 / 22)) ^ 2 :=
  cell_B_lt_A_sq (al := 9) (bl₁ := 20) (bl₂ := 10) (ar := 1) (br₁ := 22) (br₂ := 1)
    (den := 2000) (m1 := 1963) (m2 := 1901) (m3 := 1536)
    (k1 := 1810) (k2 := 1813) (k3 := 1841) (k4 := 1819)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

private theorem master_on_cell {l r p : ℝ} (hlp : l ≤ p) (hpr : p ≤ r)
    (hcell : B l < (A r) ^ 2) : B p < (A p) ^ 2 := by
  have hB : B p ≤ B l := B_antitone hlp
  have hA : A r ≤ A p := A_antitone hpr
  have hAr_nn : 0 ≤ A r := (A_pos r).le
  have hAsq : (A r) ^ 2 ≤ (A p) ^ 2 := by nlinarith
  linarith

/-- **Section 6.1 (Staircase certificate, `main.tex:426-447`)**: for every `p ∈ [0, 1/22]`,
`B(p) < A(p)²`, proved strictly via the 10-point rational partition and monotonicity of `x^p`. -/
theorem master_ineq_staircase {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ 1 / 22) :
    B p < (A p) ^ 2 := by
  by_cases h1 : p ≤ 1 / 100
  · exact master_on_cell hp₀ h1 staircase_cell_0
  push Not at h1
  by_cases h2 : p ≤ 1 / 50
  · exact master_on_cell h1.le h2 staircase_cell_1
  push Not at h2
  by_cases h3 : p ≤ 3 / 100
  · exact master_on_cell h2.le h3 staircase_cell_2
  push Not at h3
  by_cases h4 : p ≤ 7 / 200
  · exact master_on_cell h3.le h4 staircase_cell_3
  push Not at h4
  by_cases h5 : p ≤ 1 / 25
  · exact master_on_cell h4.le h5 staircase_cell_4
  push Not at h5
  by_cases h6 : p ≤ 21 / 500
  · exact master_on_cell h5.le h6 staircase_cell_5
  push Not at h6
  by_cases h7 : p ≤ 11 / 250
  · exact master_on_cell h6.le h7 staircase_cell_6
  push Not at h7
  by_cases h8 : p ≤ 9 / 200
  · exact master_on_cell h7.le h8 staircase_cell_7
  push Not at h8
  exact master_on_cell h8.le hp staircase_cell_8

end StaircaseProof

section DerivativeProof

/-- Elementary `artanh` lower bound: `2y ≤ ln((1 + y)/(1 - y))` for `0 ≤ y < 1`. -/
theorem two_mul_le_log_div {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    2 * y ≤ Real.log ((1 + y) / (1 - y)) := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  let g' : ℝ → ℝ := fun t ↦ (1 + t)⁻¹ - (-1) * (1 - t)⁻¹ - 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt g (g' t) t := by
    intro t ht
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have h := ((hasDerivAt_id' t).const_add 1).log h1p
      simpa only [div_eq_mul_inv, one_mul] using h
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) * (1 - t)⁻¹) t := by
      have h := ((hasDerivAt_id' t).const_sub 1).log h1m
      simpa only [div_eq_mul_inv] using h
    have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
    exact (hd1.fun_sub hd2).fun_sub hd3
  have hcont : ContinuousOn g (Set.Icc 0 y) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hypos hcont
    (fun t ht ↦ hg_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc_pos : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have h1p : 0 < 1 + c := by linarith [hc.1]
  have h1m : 0 < 1 - c := by linarith [hc.2]
  have hg'_nonneg : 0 ≤ g' c := by
    have hEq : g' c = 2 * c ^ 2 / (1 - c ^ 2) := by
      dsimp only [g']
      field_simp [h1p.ne', h1m.ne', hc_pos.ne']
      ring
    rw [hEq]
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgy : 0 ≤ g y := by
    rw [hg0, sub_zero, sub_zero] at hslope
    have h1 : 0 ≤ g y / y := hslope ▸ hg'_nonneg
    have h2 := mul_nonneg h1 hypos.le
    rwa [div_mul_cancel₀ _ hypos.ne'] at h2
  have hlog : Real.log ((1 + y) / (1 - y)) = Real.log (1 + y) - Real.log (1 - y) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp only [g] at hgy
  linarith

/-- Elementary `artanh` upper bound with exact geometric tail:
`ln((1 + y)/(1 - y)) ≤ 2y + (2/3) y³ / (1 - y²)` for `0 ≤ y < 1`. -/
theorem log_div_le_two_mul_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.log ((1 + y) / (1 - y)) ≤ 2 * y + (2 / 3) * y ^ 3 / (1 - y ^ 2) := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp
  let h : ℝ → ℝ := fun t ↦
    2 * t + (2 / 3) * (t ^ 3 / (1 - t ^ 2)) - (Real.log (1 + t) - Real.log (1 - t))
  let h' : ℝ → ℝ := fun t ↦
    2 + (2 / 3) * (((3 * t ^ 2) * (1 - t ^ 2) - t ^ 3 * (-(2 * t))) / (1 - t ^ 2) ^ 2) -
      ((1 + t)⁻¹ - (-1) * (1 - t)⁻¹)
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt h (h' t) t := by
    intro t ht
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have h1m : 1 - t ≠ 0 := by linarith [ht.2]
    have h1sq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
    have hd_num : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hsq
    have hd_frac :
        HasDerivAt (fun s : ℝ ↦ (2 / 3) * (s ^ 3 / (1 - s ^ 2)))
          ((2 / 3) * (((3 * t ^ 2) * (1 - t ^ 2) - t ^ 3 * (-(2 * t))) / (1 - t ^ 2) ^ 2)) t :=
      (hd_num.fun_div hd_den h1sq).const_mul (2 / 3)
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have h1 := ((hasDerivAt_id' t).const_add 1).log h1p
      simpa only [div_eq_mul_inv, one_mul] using h1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) * (1 - t)⁻¹) t := by
      have h2 := ((hasDerivAt_id' t).const_sub 1).log h1m
      simpa only [div_eq_mul_inv] using h2
    exact (hd_lin.fun_add hd_frac).fun_sub (hd1.fun_sub hd2)
  have hcont : ContinuousOn h (Set.Icc 0 y) :=
    fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hypos hcont
    (fun t ht ↦ hh_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc_pos : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have h1p : 0 < 1 + c := by linarith [hc.1]
  have h1m : 0 < 1 - c := by linarith [hc.2]
  have hh'_nonneg : 0 ≤ h' c := by
    have hEq : h' c = (4 / 3) * c ^ 4 / (1 - c ^ 2) ^ 2 := by
      dsimp only [h']
      field_simp [h1p.ne', h1m.ne', hc_pos.ne']
      ring
    rw [hEq]
    positivity
  have hh0 : h 0 = 0 := by simp [h]
  have hhy : 0 ≤ h y := by
    rw [hh0, sub_zero, sub_zero] at hslope
    have h1 : 0 ≤ h y / y := hslope ▸ hh'_nonneg
    have h2 := mul_nonneg h1 hypos.le
    rwa [div_mul_cancel₀ _ hypos.ne'] at h2
  have hlog : Real.log ((1 + y) / (1 - y)) = Real.log (1 + y) - Real.log (1 - y) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp only [h] at hhy
  have hmul : (2 / 3) * y ^ 3 / (1 - y ^ 2) = (2 / 3) * (y ^ 3 / (1 - y ^ 2)) := by ring
  linarith

private theorem log_two_bounds : (2 / 3 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 25 / 36 := by
  have h2 : (2 : ℝ) = (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) := by norm_num
  rw [h2]
  constructor
  · have h := two_mul_le_log_div (y := 1 / 3) (by norm_num) (by norm_num)
    linarith
  · have h := log_div_le_two_mul_add (y := 1 / 3) (by norm_num) (by norm_num)
    linarith

private theorem neg_log_ge_of_dyadic {q r : ℝ} (k : ℕ) (hq : 0 < q) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (heq : r = (2 : ℝ) ^ k * q) :
    (k : ℝ) * (2 / 3) + 2 * ((1 - r) / (1 + r)) ≤ -Real.log q := by
  have hlog_r : Real.log r = (k : ℝ) * Real.log 2 + Real.log q := by
    rw [heq, Real.log_mul (by positivity) hq.ne', Real.log_pow]
  have hy0 : 0 ≤ (1 - r) / (1 + r) := by positivity
  have hy1 : (1 - r) / (1 + r) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hdiv : (1 + (1 - r) / (1 + r)) / (1 - (1 - r) / (1 + r)) = 1 / r := by
    have h1pr : 1 + r ≠ 0 := by linarith
    field_simp [h1pr, hr0.ne']
    ring
  have hlb := two_mul_le_log_div hy0 hy1
  rw [hdiv, Real.log_div one_ne_zero hr0.ne', Real.log_one, zero_sub] at hlb
  have h2 := log_two_bounds.1
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private theorem neg_log_le_of_dyadic {q r : ℝ} (k : ℕ) (hq : 0 < q) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (heq : r = (2 : ℝ) ^ k * q) :
    -Real.log q ≤
      (k : ℝ) * (25 / 36) + 2 * ((1 - r) / (1 + r)) +
        (2 / 3) * ((1 - r) / (1 + r)) ^ 3 / (1 - ((1 - r) / (1 + r)) ^ 2) := by
  have hlog_r : Real.log r = (k : ℝ) * Real.log 2 + Real.log q := by
    rw [heq, Real.log_mul (by positivity) hq.ne', Real.log_pow]
  have hy0 : 0 ≤ (1 - r) / (1 + r) := by positivity
  have hy1 : (1 - r) / (1 + r) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hdiv : (1 + (1 - r) / (1 + r)) / (1 - (1 - r) / (1 + r)) = 1 / r := by
    have h1pr : 1 + r ≠ 0 := by linarith
    field_simp [h1pr, hr0.ne']
    ring
  have hub := log_div_le_two_mul_add hy0 hy1
  rw [hdiv, Real.log_div one_ne_zero hr0.ne', Real.log_one, zero_sub] at hub
  have h2 := log_two_bounds.2
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Derivative of `A` (`main.tex:453`). -/
noncomputable def A' (p : ℝ) : ℝ :=
  (2 / 3 : ℝ) ^ p * Real.log (2 / 3) +
    (99097 / 300000 : ℝ) ^ p * Real.log (99097 / 300000) +
    (301 / 100000 : ℝ) ^ p * Real.log (301 / 100000)

/-- Derivative of `B` (`main.tex:453`). -/
noncomputable def B' (p : ℝ) : ℝ :=
  2 * ((5 / 46 : ℝ) ^ p * Real.log (5 / 46)) +
    2 * ((18 / 161 : ℝ) ^ p * Real.log (18 / 161)) +
    2 * ((51 / 322 : ℝ) ^ p * Real.log (51 / 322)) +
    2 * ((39 / 322 : ℝ) ^ p * Real.log (39 / 322))

/-- Gap function `D(p) = A(p)² - B(p)` (`main.tex:453`). -/
noncomputable def D (p : ℝ) : ℝ :=
  (A p) ^ 2 - B p

/-- Derivative `D'(p) = 2 A(p) A'(p) - B'(p)`. -/
noncomputable def D' (p : ℝ) : ℝ :=
  2 * A p * A' p - B' p

/-- `HasDerivAt A (A' p) p` for every `p : ℝ`. -/
theorem hasDerivAt_A (p : ℝ) : HasDerivAt A (A' p) p := by
  have hA : A = fun t : ℝ ↦
      (2 / 3 : ℝ) ^ t + (99097 / 300000 : ℝ) ^ t + (301 / 100000 : ℝ) ^ t :=
    funext A_eq
  rw [hA]
  have h1 := (Real.hasStrictDerivAt_const_rpow (a := (2 / 3 : ℝ)) (by norm_num) p).hasDerivAt
  have h2 := (Real.hasStrictDerivAt_const_rpow (a := (99097 / 300000 : ℝ))
    (by norm_num) p).hasDerivAt
  have h3 := (Real.hasStrictDerivAt_const_rpow (a := (301 / 100000 : ℝ))
    (by norm_num) p).hasDerivAt
  exact (h1.fun_add h2).fun_add h3

/-- `HasDerivAt B (B' p) p` for every `p : ℝ`. -/
theorem hasDerivAt_B (p : ℝ) : HasDerivAt B (B' p) p := by
  have hB : B = fun t : ℝ ↦
      2 * (5 / 46 : ℝ) ^ t + 2 * (18 / 161 : ℝ) ^ t +
        2 * (51 / 322 : ℝ) ^ t + 2 * (39 / 322 : ℝ) ^ t :=
    funext B_eq
  rw [hB]
  have h1 := ((Real.hasStrictDerivAt_const_rpow (a := (5 / 46 : ℝ))
    (by norm_num) p).hasDerivAt).const_mul 2
  have h2 := ((Real.hasStrictDerivAt_const_rpow (a := (18 / 161 : ℝ))
    (by norm_num) p).hasDerivAt).const_mul 2
  have h3 := ((Real.hasStrictDerivAt_const_rpow (a := (51 / 322 : ℝ))
    (by norm_num) p).hasDerivAt).const_mul 2
  have h4 := ((Real.hasStrictDerivAt_const_rpow (a := (39 / 322 : ℝ))
    (by norm_num) p).hasDerivAt).const_mul 2
  exact ((h1.fun_add h2).fun_add h3).fun_add h4

/-- `HasDerivAt D (D' p) p` for every `p : ℝ`. -/
theorem hasDerivAt_D (p : ℝ) : HasDerivAt D (D' p) p := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (A t) ^ 2) (2 * A p * A' p) p := by
    have h := (hasDerivAt_A p).fun_pow 2
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h
  exact hsq.fun_sub (hasDerivAt_B p)

/-- Strictly negative derivative `D'(p) < 0` on the entire interval `[0, 1/22]`
(`main.tex:456`). -/
theorem D'_neg_on_Icc {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ 1 / 22) : D' p < 0 := by
  have hlnA1 : (2 / 5 : ℝ) ≤ -Real.log (2 / 3) := by
    have h := neg_log_ge_of_dyadic (q := 2 / 3) (r := 2 / 3) 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    linarith
  have hlnA2 : (1 : ℝ) ≤ -Real.log (99097 / 300000) := by
    have h := neg_log_ge_of_dyadic (q := 99097 / 300000) (r := 99097 / 150000) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hlnA3 : (11 / 2 : ℝ) ≤ -Real.log (301 / 100000) := by
    have h := neg_log_ge_of_dyadic (q := 301 / 100000) (r := 2408 / 3125) 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hlnB1 : -Real.log (5 / 46) ≤ 9 / 4 := by
    have h := neg_log_le_of_dyadic (q := 5 / 46) (r := 20 / 23) 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hlnB2 : -Real.log (18 / 161) ≤ 11 / 5 := by
    have h := neg_log_le_of_dyadic (q := 18 / 161) (r := 144 / 161) 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hlnB3 : -Real.log (51 / 322) ≤ 19 / 10 := by
    have h := neg_log_le_of_dyadic (q := 51 / 322) (r := 102 / 161) 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hlnB4 : -Real.log (39 / 322) ≤ 11 / 5 := by
    have h := neg_log_le_of_dyadic (q := 39 / 322) (r := 156 / 161) 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have h122 : ((1 : ℕ) : ℝ) / ((22 * 1 : ℕ) : ℝ) = (1 / 22 : ℝ) := by norm_num
  have hA1 : (98 / 100 : ℝ) ≤ (2 / 3 : ℝ) ^ p := by
    have hlb := rat_le_rpow_of_nat_pow_le (x := 2 / 3) (p := 2) (q := 3) (m := 98) (n := 100)
      (a := 1) (b₁ := 22) (b₂ := 1) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    rw [h122] at hlb
    have hmon := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) hp
    linarith
  have hA2 : (95 / 100 : ℝ) ≤ (99097 / 300000 : ℝ) ^ p := by
    have hlb := rat_le_rpow_of_nat_pow_le (x := 99097 / 300000) (p := 99097) (q := 300000)
      (m := 95) (n := 100) (a := 1) (b₁ := 22) (b₂ := 1) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [h122] at hlb
    have hmon := Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 99097 / 300000) (by norm_num) hp
    linarith
  have hA3 : (76 / 100 : ℝ) ≤ (301 / 100000 : ℝ) ^ p := by
    have hlb := rat_le_rpow_of_nat_pow_le (x := 301 / 100000) (p := 301) (q := 100000)
      (m := 76) (n := 100) (a := 1) (b₁ := 22) (b₂ := 1) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [h122] at hlb
    have hmon := Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 301 / 100000) (by norm_num) hp
    linarith
  have hB1 : (5 / 46 : ℝ) ^ p ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 5 / 46) (by norm_num) hp₀
  have hB2 : (18 / 161 : ℝ) ^ p ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 18 / 161) (by norm_num) hp₀
  have hB3 : (51 / 322 : ℝ) ^ p ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 51 / 322) (by norm_num) hp₀
  have hB4 : (39 / 322 : ℝ) ^ p ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 39 / 322) (by norm_num) hp₀
  have hB1_nn : 0 ≤ (5 / 46 : ℝ) ^ p := by positivity
  have hB2_nn : 0 ≤ (18 / 161 : ℝ) ^ p := by positivity
  have hB3_nn : 0 ≤ (51 / 322 : ℝ) ^ p := by positivity
  have hB4_nn : 0 ≤ (39 / 322 : ℝ) ^ p := by positivity
  have hAp : (269 / 100 : ℝ) ≤ A p := by rw [A_eq]; linarith
  have hA'p : A' p ≤ -(2761 / 500 : ℝ) := by
    unfold A'
    nlinarith
  have hB'p : -(171 / 10 : ℝ) ≤ B' p := by
    unfold B'
    have hl1 : Real.log (5 / 46) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hl2 : Real.log (18 / 161) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hl3 : Real.log (51 / 322) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hl4 : Real.log (39 / 322) < 0 := Real.log_neg (by norm_num) (by norm_num)
    nlinarith
  unfold D'
  nlinarith

/-- Strict positivity at the right endpoint `D(1/22) > 0` (`main.tex:456`). -/
theorem D_endpoint_pos : 0 < D (1 / 22) := by
  have h : B (1 / 22) < (A (1 / 22)) ^ 2 :=
    cell_B_lt_A_sq (al := 1) (bl₁ := 22) (bl₂ := 1) (ar := 1) (br₁ := 22) (br₂ := 1)
      (den := 1000) (m1 := 981) (m2 := 950) (m3 := 768)
      (k1 := 905) (k2 := 906) (k3 := 920) (k4 := 909)
      (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  unfold D
  linarith

/-- **Section 6.2 (Independent derivative certificate, `main.tex:449-460`)**: for every
`p ∈ [0, 1/22]`, `B(p) < A(p)²`, proved strictly from `D'(t) < 0` on `[0, 1/22]` and
`D(1/22) > 0`. -/
theorem master_ineq_derivative {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ 1 / 22) :
    B p < (A p) ^ 2 := by
  have hDp : 0 < D p := by
    rcases eq_or_lt_of_le hp with rfl | hlt
    · exact D_endpoint_pos
    · have hcont : ContinuousOn D (Set.Icc p (1 / 22)) :=
        fun t _ ↦ (hasDerivAt_D t).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D D' hlt hcont
        (fun t _ ↦ hasDerivAt_D t)
      have hc_neg : D' c < 0 := D'_neg_on_Icc (le_trans hp₀ hc.1.le) hc.2.le
      have hdiff_pos : 0 < 1 / 22 - p := sub_pos.mpr hlt
      have hsub_neg : D (1 / 22) - D p < 0 := by
        have h1 : (D (1 / 22) - D p) / (1 / 22 - p) < 0 := hslope ▸ hc_neg
        have h2 := mul_neg_of_neg_of_pos h1 hdiff_pos
        rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at h2
      linarith [D_endpoint_pos]
  unfold D at hDp
  linarith

end DerivativeProof

section MainTheoremAndNonVacuity

/-- **Theorem 1** (`thm:main`, `main.tex:127-136`): for the explicit `4 → 3` quantum channels
`𝒩_R` (`channelR`) and `𝒩_{S̄}` (`channelSbar`), the minimum-output Rényi entropy strictly
violates additivity at every order `p ∈ (0, 1/22]`:
`S_p^{min}(𝒩_R ⊗ 𝒩_{S̄}) < S_p^{min}(𝒩_R) + S_p^{min}(𝒩_{S̄})`. -/
theorem renyi_additivity_violation {p : ℝ} (hp₀ : 0 < p) (hp : p ≤ 1 / 22) :
    minOutputRenyiEntropy p jointChannel <
      minOutputRenyiEntropy p channelR + minOutputRenyiEntropy p channelSbar :=
  additivity_violation_of_A_sq_gt_B hp₀ (by linarith) (master_ineq_staircase hp₀.le hp)

/-- Alternative proof of **Theorem 1** via the independent Section 6.2 derivative certificate. -/
theorem renyi_additivity_violation_via_derivative {p : ℝ} (hp₀ : 0 < p) (hp : p ≤ 1 / 22) :
    minOutputRenyiEntropy p jointChannel <
      minOutputRenyiEntropy p channelR + minOutputRenyiEntropy p channelSbar :=
  additivity_violation_of_A_sq_gt_B hp₀ (by linarith) (master_ineq_derivative hp₀.le hp)

/-- Concrete non-diagonal unit vector `(|0⟩ + |1⟩) / √2` on `ℂ⁴` used for non-vacuity. -/
noncomputable def witnessVec4 : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ), 0, 0]

/-- `witnessVec4` is a unit vector. -/
theorem norm_witnessVec4 : ‖witnessVec4‖ = 1 := by
  have hsq : ‖witnessVec4‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinv : ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, h2]
      norm_num
    change ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 + ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 +
      ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
    rw [hinv]
    norm_num
  nlinarith [norm_nonneg witnessVec4]

/-- Non-degenerate joint-hypothesis non-vacuity witness: exhibits a non-diagonal pure density
matrix `ρ = |ψ⟩⟨ψ|` on `ℂ⁴` satisfying both `IsDensityMatrix ρ` and the spectral floor/cap
enclosures of Proposition 4 (`prop_floorcap_R`, `prop_floorcap_Sbar`), together with the strict
Rényi additivity violation of Theorem 1 at `p = 1/22`. -/
theorem witness_nonvacuity :
    ∃ (ρ : Matrix (Fin 4) (Fin 4) ℂ) (hρ : IsDensityMatrix ρ) (p : ℝ),
      ρ 0 1 ≠ 0 ∧ 0 < p ∧ p ≤ 1 / 22 ∧
      (∀ i : Fin 3,
        eigFloor ≤ (channelR_isDensityMatrix hρ).posSemidef.isHermitian.eigenvalues i ∧
        (channelR_isDensityMatrix hρ).posSemidef.isHermitian.eigenvalues i ≤ eigCap) ∧
      (∀ i : Fin 3,
        eigFloor ≤ (channelSbar_isDensityMatrix hρ).posSemidef.isHermitian.eigenvalues i ∧
        (channelSbar_isDensityMatrix hρ).posSemidef.isHermitian.eigenvalues i ≤ eigCap) ∧
      minOutputRenyiEntropy p jointChannel <
        minOutputRenyiEntropy p channelR + minOutputRenyiEntropy p channelSbar := by
  have hρ : IsDensityMatrix (pureState witnessVec4) := isDensityMatrix_pureState norm_witnessVec4
  have hoff : pureState witnessVec4 0 1 ≠ 0 := by
    rw [pureState_apply]
    have hne : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    change (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0
    exact mul_ne_zero hne (star_ne_zero.mpr hne)
  exact ⟨pureState witnessVec4, hρ, 1 / 22, hoff, by norm_num, le_rfl,
    prop_floorcap_R hρ, prop_floorcap_Sbar hρ, renyi_additivity_violation (by norm_num) le_rfl⟩

end MainTheoremAndNonVacuity

end Papers.arxiv_2608_17376
