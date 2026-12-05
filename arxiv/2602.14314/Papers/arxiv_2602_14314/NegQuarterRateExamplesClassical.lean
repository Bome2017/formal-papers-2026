module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14314.NegQuarterRateClassical

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Classical `q → 1` `-1/4` WZ Specializations: Examples 11--22 (Section 4.2)

This module proves in Lean with standard Lean axioms the remaining twelve classical Ramanujan-type
series evaluations of convergence rate `-1/4` from Section 4.2 of John M. Campbell's paper
*"The construction of $q$-analogues via $_3\phi_2$-series and $q$-difference equations"*
(`arXiv:2602.14314v1`), specializing `theoremnegquart_classical` from
`Papers/arxiv_2602_14314/NegQuarterRateClassical.lean`:

- `chu_ex11_sum` (Example 11: `3 π^2 / 8`).
- `chu_ex12_sum` (Example 12: `64 √3 / 3`).
- `ramanujan_type_ex13_sum` (Example 13: `20 * 2^(1/3) / 3`).
- `ramanujan_type_ex14_sum` (Example 14: `16 log 2`).
- `ramanujan_type_ex15_sum` (Example 15: `16 √2`).
- `ramanujan_type_ex16_sum` (Example 16: `5 Γ(1/4)^4 / (16 π)`).
- `ramanujan_type_ex17_sum` (Example 17: `8 Γ(1/4)^2 / π^(3/2)`).
- `ramanujan_type_ex18_sum` (Example 18: `2^(25/3) π / (3 Γ(1/3)^3)`).
- `ramanujan_type_ex19_sum` (Example 19: `15 Γ(1/4)^2 / (28 √(2 π))`).
- `ramanujan_type_ex20_sum` (Example 20: `2^(14/3) √3 Γ(1/3)^3 / (5 π^2)`).
- `ramanujan_type_ex21_sum` (Example 21: `21 π^(3/2) / (2 √2 Γ(1/4)^2)`).
- `ramanujan_type_ex22_sum` (Example 22: `2^(11/3) Γ(1/3)^3 / (5 √3 π^2)`).

## Main declarations

* `Papers.arxiv_2602_14314.chu_ex11_sum`,
  `Papers.arxiv_2602_14314.chu_ex12_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex13_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex14_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex15_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex16_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex17_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex18_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex19_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex20_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex21_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex22_sum`.

## Source correspondence

* `qaccelerateV238.tex`:
  - Section 4.2 Examples 11--22:
    `chu_ex11_sum`, `chu_ex12_sum`, `ramanujan_type_ex13_sum`, `ramanujan_type_ex14_sum`,
    `ramanujan_type_ex15_sum`, `ramanujan_type_ex16_sum`, `ramanujan_type_ex17_sum`,
    `ramanujan_type_ex18_sum`, `ramanujan_type_ex19_sum`, `ramanujan_type_ex20_sum`,
    `ramanujan_type_ex21_sum`, `ramanujan_type_ex22_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

private lemma pochhammer_div_add_one {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (n : ℕ) :
    pochhammer x n / pochhammer (x + 1) n = x / (x + n) := by
  have hden : pochhammer (x + 1) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hx (j + 1) (by push_cast; linear_combination hj)
  have hxn : x + n ≠ 0 := hx n
  rw [div_eq_div_iff hden hxn]
  exact (pochhammer_succ x n).symm.trans (pochhammer_succ_left x n)

private lemma pi_rpow_three_halves : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- **Section 4.2 Example 11 (Chu Example 32, `3 π^2 / 8`)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer 1 n ^ 2 /`
` (pochhammer (5 / 4) n * pochhammer (7 / 4) n)) * ((5 * n + 4) / (2 * n + 1)))`
`(3 * π ^ 2 / 8)`. -/
theorem chu_ex11_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (1 : ℝ) n ^ 2 /
          (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        ((5 * (n : ℝ) + 4) / (2 * (n : ℝ) + 1)))
      (3 * Real.pi ^ 2 / 8) := by
  have hcl := theoremnegquart_classical (a := 1) (b := 1) (c := 3 / 2) (d := 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_fabry_guillera_hypergeom.tsum_eq] at hcl
  have hval : (2 : ℝ) * (3 / 2 + 2 - 1 - 1 - 1) * (3 / 2 + 2 - 1 - 1) * (Real.pi ^ 2 / 4) =
      3 * Real.pi ^ 2 / 8 := by ring
  rw [hval] at hcl
  refine hcl.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((2 : ℝ) - 1) / 2 = 1 / 2 ∧ ((2 : ℝ) - 1 + 1) / 2 = 1 ∧
      ((2 : ℝ) + 1) / 2 = 3 / 2 ∧ ((2 : ℝ) + 2) / 2 = 2 ∧
      ((3 / 2 : ℝ) + 2 - 1 - 1 + 1) / 2 = 5 / 4 ∧ ((3 / 2 : ℝ) + 2 - 1 - 1 + 2) / 2 = 7 / 4 ∧
      (3 / 2 : ℝ) - 1 = 1 / 2 ∧ (2 : ℝ) - 1 = 1 := by norm_num
  have hpoly : negQuarterClassicalPoly 1 1 (3 / 2) 2 n =
      ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (5 * (n : ℝ) + 4) := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  have hr1 := pochhammer_div_add_one (x := 1) (fun m ↦ by positivity) n
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hr1
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2 : pochhammer (2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n /
        (pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n *
          pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n /
          pochhammer (3 / 2 : ℝ) n) =
      (pochhammer (1 : ℝ) n ^ 2 / (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) ^ 2 *
        (pochhammer (1 : ℝ) n / pochhammer (2 : ℝ) n) := by
    field_simp [h32, h2, h54, h74]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr12, hr1]
  have d1 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  have d2 : (1 : ℝ) + n ≠ 0 := by positivity
  have d3 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [d1, d2, d3]
  ring

/-- **Section 4.2 Example 12 (Chu `64 √3 / 3` formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (5 / 12) n * pochhammer (5 / 6) n *`
` pochhammer (11 / 12) n / (pochhammer (2 / 3) n * pochhammer 1 n * pochhammer (5 / 3) n))`
` * (60 * n + 43)) (64 * √3 / 3)`. -/
theorem chu_ex12_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (5 / 12 : ℝ) n * pochhammer (5 / 6 : ℝ) n * pochhammer (11 / 12 : ℝ) n /
          (pochhammer (2 / 3 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        (60 * (n : ℝ) + 43))
      (64 * Real.sqrt 3 / 3) := by
  have hcl := theoremnegquart_classical (a := 1 / 6) (b := 1 / 6) (c := 2 / 3) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom_symm (a := 1 / 6) (b := 1 / 6) (c := 2 / 3)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (2 / 3) * Real.Gamma (2 / 3 - 1 / 6 - 1 / 6) /
      (Real.Gamma (2 / 3 - 1 / 6) * Real.Gamma (2 / 3 - 1 / 6)) = 2 * Real.sqrt 3 / 3 := by
    rw [show (2 / 3 : ℝ) - 1 / 6 - 1 / 6 = 1 / 3 by norm_num,
      show (2 / 3 : ℝ) - 1 / 6 = 1 / 2 by norm_num, gamma_two_thirds, Real.Gamma_one_half_eq]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hG3, hs3, hspi]
    rw [hpi_sq, hs3_sq]
    ring
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left 72
  have hval : 72 * ((1 : ℝ) * (2 / 3 + 1 - 1 / 6 - 1 / 6 - 1) *
      (2 / 3 + 1 - 1 / 6 - 1 / 6) * (2 * Real.sqrt 3 / 3)) = 64 * Real.sqrt 3 / 3 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((1 : ℝ) - 1 / 6) / 2 = 5 / 12 ∧ ((1 : ℝ) - 1 / 6 + 1) / 2 = 11 / 12 ∧
      ((1 : ℝ) + 1) / 2 = 1 ∧ ((1 : ℝ) + 2) / 2 = 3 / 2 ∧
      ((2 / 3 : ℝ) + 1 - 1 / 6 - 1 / 6 + 1) / 2 = 7 / 6 ∧
      ((2 / 3 : ℝ) + 1 - 1 / 6 - 1 / 6 + 2) / 2 = 5 / 3 ∧
      (2 / 3 : ℝ) - 1 / 6 = 1 / 2 ∧ (1 : ℝ) - 1 / 6 = 5 / 6 := by norm_num
  have hpoly : negQuarterClassicalPoly (1 / 6) (1 / 6) (2 / 3) 1 n =
      (2 * (n : ℝ) + 1) * (6 * (n : ℝ) + 1) * (60 * (n : ℝ) + 43) / 72 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  have hr16 := pochhammer_div_add_one (x := 1 / 6) (fun m ↦ by positivity) n
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num] at hr16
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h53 : pochhammer (5 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h23 : pochhammer (2 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (5 / 12 : ℝ) n * pochhammer (11 / 12 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
          pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        (pochhammer (1 / 6 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          pochhammer (2 / 3 : ℝ) n) =
      (pochhammer (5 / 12 : ℝ) n * pochhammer (5 / 6 : ℝ) n * pochhammer (11 / 12 : ℝ) n /
        (pochhammer (2 / 3 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) *
        (pochhammer (1 / 6 : ℝ) n / pochhammer (7 / 6 : ℝ) n) := by
    field_simp [h1, h32, h76, h53, h23]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr12, hr16]
  have d1 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  have d2 : (1 / 6 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

/-- **Section 4.2 Example 13 (`20 * 2^(1/3) / 3` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (1 / 4) n * pochhammer (2 / 3) n *`
` pochhammer (3 / 4) n / (pochhammer (11 / 12) n * pochhammer 1 n * pochhammer (17 / 12) n))`
` * (20 * n + 9)) (20 * (2 : ℝ) ^ (1 / 3 : ℝ) / 3)`. -/
theorem ramanujan_type_ex13_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 4 : ℝ) n * pochhammer (2 / 3 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
          (pochhammer (11 / 12 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (17 / 12 : ℝ) n)) *
        (20 * (n : ℝ) + 9))
      (20 * (2 : ℝ) ^ (1 / 3 : ℝ) / 3) := by
  have hcl := theoremnegquart_classical (a := 1 / 3) (b := 1 / 6) (c := 1) (d := 5 / 6)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 3) (b := 1 / 6) (d := 5 / 6)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (5 / 6) * Real.Gamma (5 / 6 - 1 / 3 - 1 / 6) /
      (Real.Gamma (5 / 6 - 1 / 3) * Real.Gamma (5 / 6 - 1 / 6)) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (5 / 6 : ℝ) - 1 / 3 - 1 / 6 = 1 / 3 by norm_num,
      show (5 / 6 : ℝ) - 1 / 3 = 1 / 2 by norm_num,
      show (5 / 6 : ℝ) - 1 / 6 = 2 / 3 by norm_num,
      gamma_five_sixths_eq_gamma_one_third, gamma_two_thirds, Real.Gamma_one_half_eq]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hp2 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    field_simp [hG3, hs3, hspi, hpi]
    rw [hp2]
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left 18
  have hval : 18 * ((5 / 6 : ℝ) * (1 + 5 / 6 - 1 / 3 - 1 / 6 - 1) *
      (1 + 5 / 6 - 1 / 3 - 1 / 6) * (2 : ℝ) ^ (1 / 3 : ℝ)) =
      20 * (2 : ℝ) ^ (1 / 3 : ℝ) / 3 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((5 / 6 : ℝ) - 1 / 3) / 2 = 1 / 4 ∧ ((5 / 6 : ℝ) - 1 / 3 + 1) / 2 = 3 / 4 ∧
      ((5 / 6 : ℝ) + 1) / 2 = 11 / 12 ∧ ((5 / 6 : ℝ) + 2) / 2 = 17 / 12 ∧
      ((1 : ℝ) + 5 / 6 - 1 / 3 - 1 / 6 + 1) / 2 = 7 / 6 ∧
      ((1 : ℝ) + 5 / 6 - 1 / 3 - 1 / 6 + 2) / 2 = 5 / 3 ∧
      (1 : ℝ) - 1 / 3 = 2 / 3 ∧ (5 / 6 : ℝ) - 1 / 6 = 2 / 3 := by norm_num
  have hpoly : negQuarterClassicalPoly (1 / 3) (1 / 6) 1 (5 / 6) n =
      (6 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) * (20 * (n : ℝ) + 9) / 36 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr16 := pochhammer_div_add_one (x := 1 / 6) (fun m ↦ by positivity) n
  have hr23 := pochhammer_div_add_one (x := 2 / 3) (fun m ↦ by positivity) n
  rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num] at hr16
  rw [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num] at hr23
  have h1112 : pochhammer (11 / 12 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h1712 : pochhammer (17 / 12 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h53 : pochhammer (5 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
        (pochhammer (11 / 12 : ℝ) n * pochhammer (17 / 12 : ℝ) n *
          pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        (pochhammer (1 / 6 : ℝ) n * pochhammer (2 / 3 : ℝ) n * pochhammer (2 / 3 : ℝ) n /
          pochhammer (1 : ℝ) n) =
      (pochhammer (1 / 4 : ℝ) n * pochhammer (2 / 3 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
        (pochhammer (11 / 12 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (17 / 12 : ℝ) n)) *
        (pochhammer (1 / 6 : ℝ) n / pochhammer (7 / 6 : ℝ) n) *
        (pochhammer (2 / 3 : ℝ) n / pochhammer (5 / 3 : ℝ) n) := by
    field_simp [h1112, h1712, h76, h53, h1]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr16, hr23]
  have d1 : (1 / 6 : ℝ) + n ≠ 0 := by positivity
  have d2 : (2 / 3 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

/-- **Section 4.2 Example 14 (`16 log 2` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (3 / 4) n * pochhammer 1 n * pochhammer (5 / 4) n`
` / pochhammer (3 / 2) n ^ 3) * (20 * n + 13)) (16 * log 2)`. -/
theorem ramanujan_type_ex14_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (3 / 4 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (5 / 4 : ℝ) n /
          pochhammer (3 / 2 : ℝ) n ^ 3) *
        (20 * (n : ℝ) + 13))
      (16 * Real.log 2) := by
  have hcl := theoremnegquart_classical (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_log_two_hypergeom.tsum_eq] at hcl
  have hscale := hcl.mul_left 2
  have hval : 2 * ((2 : ℝ) * (3 / 2 + 2 - 1 / 2 - 1 - 1) *
      (3 / 2 + 2 - 1 / 2 - 1) * (2 * Real.log 2)) = 16 * Real.log 2 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((2 : ℝ) - 1 / 2) / 2 = 3 / 4 ∧ ((2 : ℝ) - 1 / 2 + 1) / 2 = 5 / 4 ∧
      ((2 : ℝ) + 1) / 2 = 3 / 2 ∧ ((2 : ℝ) + 2) / 2 = 2 ∧
      ((3 / 2 : ℝ) + 2 - 1 / 2 - 1 + 1) / 2 = 3 / 2 ∧
      ((3 / 2 : ℝ) + 2 - 1 / 2 - 1 + 2) / 2 = 2 ∧
      (3 / 2 : ℝ) - 1 / 2 = 1 ∧ (2 : ℝ) - 1 = 1 := by norm_num
  have hpoly : negQuarterClassicalPoly (1 / 2) 1 (3 / 2) 2 n =
      ((n : ℝ) + 1) ^ 2 * (20 * (n : ℝ) + 13) / 2 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr1 := pochhammer_div_add_one (x := 1) (fun m ↦ by positivity) n
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hr1
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2 : pochhammer (2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (3 / 4 : ℝ) n * pochhammer (5 / 4 : ℝ) n /
        (pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n *
          pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n /
          pochhammer (3 / 2 : ℝ) n) =
      (pochhammer (3 / 4 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (5 / 4 : ℝ) n /
        pochhammer (3 / 2 : ℝ) n ^ 3) *
        (pochhammer (1 : ℝ) n / pochhammer (2 : ℝ) n) ^ 2 := by
    field_simp [h32, h2]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr1]
  have d1 : (1 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1]
  ring

/-- **Section 4.2 Example 15 (`16 √2` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (1 / 8) n * pochhammer (5 / 8) n *`
` pochhammer (3 / 4) n / (pochhammer 1 n * pochhammer (3 / 2) n ^ 2)) * (40 * n + 23))`
`(16 * √2)`. -/
theorem ramanujan_type_ex15_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 8 : ℝ) n * pochhammer (5 / 8 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
          (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n ^ 2)) *
        (40 * (n : ℝ) + 23))
      (16 * Real.sqrt 2) := by
  have hcl := theoremnegquart_classical (a := 3 / 4) (b := 1 / 4) (c := 3 / 2) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom_symm (a := 3 / 4) (b := 1 / 4) (c := 3 / 2)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (3 / 2) * Real.Gamma (3 / 2 - 3 / 4 - 1 / 4) /
      (Real.Gamma (3 / 2 - 3 / 4) * Real.Gamma (3 / 2 - 1 / 4)) = Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) - 3 / 4 - 1 / 4 = 1 / 2 by norm_num,
      show (3 / 2 : ℝ) - 3 / 4 = 3 / 4 by norm_num,
      show (3 / 2 : ℝ) - 1 / 4 = 5 / 4 by norm_num,
      show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      gamma_three_halves, Real.Gamma_one_half_eq, gamma_three_quarters]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hG4, hs2, hpi]
    rw [hpi_sq, hs2_sq]
    ring
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (64 / 3 : ℝ)
  have hval : (64 / 3 : ℝ) * ((1 : ℝ) * (3 / 2 + 1 - 3 / 4 - 1 / 4 - 1) *
      (3 / 2 + 1 - 3 / 4 - 1 / 4) * Real.sqrt 2) = 16 * Real.sqrt 2 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((1 : ℝ) - 3 / 4) / 2 = 1 / 8 ∧ ((1 : ℝ) - 3 / 4 + 1) / 2 = 5 / 8 ∧
      ((1 : ℝ) + 1) / 2 = 1 ∧ ((1 : ℝ) + 2) / 2 = 3 / 2 ∧
      ((3 / 2 : ℝ) + 1 - 3 / 4 - 1 / 4 + 1) / 2 = 5 / 4 ∧
      ((3 / 2 : ℝ) + 1 - 3 / 4 - 1 / 4 + 2) / 2 = 7 / 4 ∧
      (3 / 2 : ℝ) - 3 / 4 = 3 / 4 ∧ (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hpoly : negQuarterClassicalPoly (3 / 4) (1 / 4) (3 / 2) 1 n =
      (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * (40 * (n : ℝ) + 23) / 64 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr14 := pochhammer_div_add_one (x := 1 / 4) (fun m ↦ by positivity) n
  have hr34 := pochhammer_div_add_one (x := 3 / 4) (fun m ↦ by positivity) n
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hr14
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hr34
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (1 / 8 : ℝ) n * pochhammer (5 / 8 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
          pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
          pochhammer (3 / 2 : ℝ) n) =
      (pochhammer (1 / 8 : ℝ) n * pochhammer (5 / 8 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n ^ 2)) *
        (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) *
        (pochhammer (3 / 4 : ℝ) n / pochhammer (7 / 4 : ℝ) n) := by
    field_simp [h1, h32, h54, h74]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr14, hr34]
  have d1 : (1 / 4 : ℝ) + n ≠ 0 := by positivity
  have d2 : (3 / 4 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

/-- **Section 4.2 Example 16 (`5 Γ(1/4)^4 / (16 π)` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (3 / 8) n * pochhammer (7 / 8) n * pochhammer 1 n`
` / (pochhammer (9 / 8) n * pochhammer (5 / 4) n * pochhammer (13 / 8) n)) * (40 * n + 19))`
`(5 * Γ(1 / 4) ^ 4 / (16 * π))`. -/
theorem ramanujan_type_ex16_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (3 / 8 : ℝ) n * pochhammer (7 / 8 : ℝ) n * pochhammer (1 : ℝ) n /
          (pochhammer (9 / 8 : ℝ) n * pochhammer (5 / 4 : ℝ) n * pochhammer (13 / 8 : ℝ) n)) *
        (40 * (n : ℝ) + 19))
      (5 * Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi)) := by
  have hcl := theoremnegquart_classical (a := 3 / 4) (b := 1) (c := 3 / 2) (d := 3 / 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_watson_quarter_hypergeom.tsum_eq] at hcl
  have hscale := hcl.mul_left (32 / 3 : ℝ)
  have hval : (32 / 3 : ℝ) * ((3 / 2 : ℝ) * (3 / 2 + 3 / 2 - 3 / 4 - 1 - 1) *
      (3 / 2 + 3 / 2 - 3 / 4 - 1) * (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi))) =
      5 * Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi) := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((3 / 2 : ℝ) - 3 / 4) / 2 = 3 / 8 ∧ ((3 / 2 : ℝ) - 3 / 4 + 1) / 2 = 7 / 8 ∧
      ((3 / 2 : ℝ) + 1) / 2 = 5 / 4 ∧ ((3 / 2 : ℝ) + 2) / 2 = 7 / 4 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 3 / 4 - 1 + 1) / 2 = 9 / 8 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 3 / 4 - 1 + 2) / 2 = 13 / 8 ∧
      (3 / 2 : ℝ) - 3 / 4 = 3 / 4 ∧ (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  have hpoly : negQuarterClassicalPoly (3 / 4) 1 (3 / 2) (3 / 2) n =
      (4 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1) * (40 * (n : ℝ) + 19) / 32 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr34 := pochhammer_div_add_one (x := 3 / 4) (fun m ↦ by positivity) n
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hr34
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h98 : pochhammer (9 / 8 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h138 : pochhammer (13 / 8 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (3 / 8 : ℝ) n * pochhammer (7 / 8 : ℝ) n /
        (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
          pochhammer (9 / 8 : ℝ) n * pochhammer (13 / 8 : ℝ) n)) *
        (pochhammer (1 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (1 / 2 : ℝ) n /
          pochhammer (3 / 2 : ℝ) n) =
      (pochhammer (3 / 8 : ℝ) n * pochhammer (7 / 8 : ℝ) n * pochhammer (1 : ℝ) n /
        (pochhammer (9 / 8 : ℝ) n * pochhammer (5 / 4 : ℝ) n * pochhammer (13 / 8 : ℝ) n)) *
        (pochhammer (3 / 4 : ℝ) n / pochhammer (7 / 4 : ℝ) n) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) := by
    field_simp [h54, h74, h98, h138, h32]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr34, hr12]
  have d1 : (3 / 4 : ℝ) + n ≠ 0 := by positivity
  have d2 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

/-- **Section 4.2 Example 17 (`8 Γ(1/4)^2 / π^(3/2)` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (3 / 8) n * pochhammer (3 / 4) n *`
` pochhammer (7 / 8) n / (pochhammer 1 n ^ 2 * pochhammer (3 / 2) n)) * (40 * n + 21))`
`(8 * Γ(1 / 4) ^ 2 / π ^ (3 / 2 : ℝ))`. -/
theorem ramanujan_type_ex17_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (3 / 8 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (7 / 8 : ℝ) n /
          (pochhammer (1 : ℝ) n ^ 2 * pochhammer (3 / 2 : ℝ) n)) *
        (40 * (n : ℝ) + 21))
      (8 * Real.Gamma (1 / 4) ^ 2 / Real.pi ^ (3 / 2 : ℝ)) := by
  have hcl := theoremnegquart_classical (a := 1 / 4) (b := 1 / 4) (c := 1) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 4) (b := 1 / 4) (d := 1)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma 1 * Real.Gamma (1 - 1 / 4 - 1 / 4) /
      (Real.Gamma (1 - 1 / 4) * Real.Gamma (1 - 1 / 4)) =
      Real.Gamma (1 / 4) ^ 2 / (2 * Real.pi ^ (3 / 2 : ℝ)) := by
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
      gamma_three_quarters, pi_rpow_three_halves]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hG4, hs2, hpi, hspi]
    rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (64 / 3 : ℝ)
  have hval : (64 / 3 : ℝ) * ((1 : ℝ) * (1 + 1 - 1 / 4 - 1 / 4 - 1) *
      (1 + 1 - 1 / 4 - 1 / 4) * (Real.Gamma (1 / 4) ^ 2 / (2 * Real.pi ^ (3 / 2 : ℝ)))) =
      8 * Real.Gamma (1 / 4) ^ 2 / Real.pi ^ (3 / 2 : ℝ) := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((1 : ℝ) - 1 / 4) / 2 = 3 / 8 ∧ ((1 : ℝ) - 1 / 4 + 1) / 2 = 7 / 8 ∧
      ((1 : ℝ) + 1) / 2 = 1 ∧ ((1 : ℝ) + 2) / 2 = 3 / 2 ∧
      ((1 : ℝ) + 1 - 1 / 4 - 1 / 4 + 1) / 2 = 5 / 4 ∧
      ((1 : ℝ) + 1 - 1 / 4 - 1 / 4 + 2) / 2 = 7 / 4 ∧
      (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hpoly : negQuarterClassicalPoly (1 / 4) (1 / 4) 1 1 n =
      (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * (40 * (n : ℝ) + 21) / 64 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr14 := pochhammer_div_add_one (x := 1 / 4) (fun m ↦ by positivity) n
  have hr34 := pochhammer_div_add_one (x := 3 / 4) (fun m ↦ by positivity) n
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hr14
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hr34
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (3 / 8 : ℝ) n * pochhammer (7 / 8 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
          pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
          pochhammer (1 : ℝ) n) =
      (pochhammer (3 / 8 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (7 / 8 : ℝ) n /
        (pochhammer (1 : ℝ) n ^ 2 * pochhammer (3 / 2 : ℝ) n)) *
        (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) *
        (pochhammer (3 / 4 : ℝ) n / pochhammer (7 / 4 : ℝ) n) := by
    field_simp [h1, h32, h54, h74]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr14, hr34]
  have d1 : (1 / 4 : ℝ) + n ≠ 0 := by positivity
  have d2 : (3 / 4 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

/-- **Section 4.2 Example 18 (`2^(25/3) π / (3 Γ(1/3)^3)` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (3 / 4) n * pochhammer (7 / 6) n *`
` pochhammer (5 / 4) n / (pochhammer 1 n * pochhammer (4 / 3) n * pochhammer 2 n)) * (20 * n + 21))`
`((2 : ℝ) ^ (25 / 3 : ℝ) * π / (3 * Γ(1 / 3) ^ 3))`. -/
theorem ramanujan_type_ex18_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (3 / 4 : ℝ) n * pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 4 : ℝ) n /
          (pochhammer (1 : ℝ) n * pochhammer (4 / 3 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (20 * (n : ℝ) + 21))
      ((2 : ℝ) ^ (25 / 3 : ℝ) * Real.pi / (3 * Real.Gamma (1 / 3) ^ 3)) := by
  have hcl := theoremnegquart_classical (a := 1 / 2) (b := 5 / 6) (c := 1) (d := 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 2) (b := 5 / 6) (d := 2)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma 2 * Real.Gamma (2 - 1 / 2 - 5 / 6) /
      (Real.Gamma (2 - 1 / 2) * Real.Gamma (2 - 5 / 6)) =
      8 * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3 := by
    rw [show (2 : ℝ) - 1 / 2 - 5 / 6 = 2 / 3 by norm_num,
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (2 : ℝ) - 5 / 6 = 7 / 6 by norm_num,
      show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_two, gamma_two_thirds, gamma_three_halves, gamma_one_sixth_eq_gamma_one_third]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hp_ne : (2 : ℝ) ^ (-1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hp_mul : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    field_simp [hG3, hs3, hspi, hp_ne]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linear_combination -24 * hp_mul
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (24 / 5 : ℝ)
  have hval : (24 / 5 : ℝ) * ((2 : ℝ) * (1 + 2 - 1 / 2 - 5 / 6 - 1) *
      (1 + 2 - 1 / 2 - 5 / 6) * (8 * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3)) =
      (2 : ℝ) ^ (25 / 3 : ℝ) * Real.pi / (3 * Real.Gamma (1 / 3) ^ 3) := by
    have hp25 : (256 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (25 / 3 : ℝ) := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      norm_num
    calc
      (24 / 5 : ℝ) * ((2 : ℝ) * (1 + 2 - 1 / 2 - 5 / 6 - 1) * (1 + 2 - 1 / 2 - 5 / 6) *
          (8 * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3))
          = (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * Real.pi / (3 * Real.Gamma (1 / 3) ^ 3) := by ring
      _ = (2 : ℝ) ^ (25 / 3 : ℝ) * Real.pi / (3 * Real.Gamma (1 / 3) ^ 3) := by rw [hp25]
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((2 : ℝ) - 1 / 2) / 2 = 3 / 4 ∧ ((2 : ℝ) - 1 / 2 + 1) / 2 = 5 / 4 ∧
      ((2 : ℝ) + 1) / 2 = 3 / 2 ∧ ((2 : ℝ) + 2) / 2 = 2 ∧
      ((1 : ℝ) + 2 - 1 / 2 - 5 / 6 + 1) / 2 = 4 / 3 ∧
      ((1 : ℝ) + 2 - 1 / 2 - 5 / 6 + 2) / 2 = 11 / 6 ∧
      (1 : ℝ) - 1 / 2 = 1 / 2 ∧ (2 : ℝ) - 5 / 6 = 7 / 6 := by norm_num
  have hpoly : negQuarterClassicalPoly (1 / 2) (5 / 6) 1 2 n =
      (6 * (n : ℝ) + 5) * (2 * (n : ℝ) + 1) * (20 * (n : ℝ) + 21) / 24 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr56 := pochhammer_div_add_one (x := 5 / 6) (fun m ↦ by positivity) n
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  rw [show (5 / 6 : ℝ) + 1 = 11 / 6 by norm_num] at hr56
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2 : pochhammer (2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h43 : pochhammer (4 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h116 : pochhammer (11 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (3 / 4 : ℝ) n * pochhammer (5 / 4 : ℝ) n /
        (pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n *
          pochhammer (4 / 3 : ℝ) n * pochhammer (11 / 6 : ℝ) n)) *
        (pochhammer (5 / 6 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (7 / 6 : ℝ) n /
          pochhammer (1 : ℝ) n) =
      (pochhammer (3 / 4 : ℝ) n * pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 4 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (4 / 3 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (pochhammer (5 / 6 : ℝ) n / pochhammer (11 / 6 : ℝ) n) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) := by
    field_simp [h32, h2, h43, h116, h1]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr56, hr12]
  have d1 : (5 / 6 : ℝ) + n ≠ 0 := by positivity
  have d2 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

/-- **Section 4.2 Example 19 (`15 Γ(1/4)^2 / (28 √(2 π))` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (3 / 8) n * pochhammer (1 / 2) n *`
` pochhammer (15 / 8) n / (pochhammer (9 / 8) n * pochhammer (13 / 8) n * pochhammer (7 / 4) n))`
` * (5 * n + 3)) (15 * Γ(1 / 4) ^ 2 / (28 * √(2 * π)))`. -/
theorem ramanujan_type_ex19_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (3 / 8 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (15 / 8 : ℝ) n /
          (pochhammer (9 / 8 : ℝ) n * pochhammer (13 / 8 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (5 * (n : ℝ) + 3))
      (15 * Real.Gamma (1 / 4) ^ 2 / (28 * Real.sqrt (2 * Real.pi))) := by
  have hcl := theoremnegquart_classical (a := 3 / 4) (b := 1 / 2) (c := 1) (d := 3 / 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := 3 / 4) (b := 1 / 2) (d := 3 / 2)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (3 / 2) * Real.Gamma (3 / 2 - 3 / 4 - 1 / 2) /
      (Real.Gamma (3 / 2 - 3 / 4) * Real.Gamma (3 / 2 - 1 / 2)) =
      Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * Real.pi)) := by
    rw [show (3 / 2 : ℝ) - 3 / 4 - 1 / 2 = 1 / 4 by norm_num,
      show (3 / 2 : ℝ) - 3 / 4 = 3 / 4 by norm_num,
      show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
      gamma_three_halves, gamma_three_quarters, Real.Gamma_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hG4, hs2, hpi, hspi]
    exact Real.sq_sqrt Real.pi_pos.le
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (16 / 7 : ℝ)
  have hval : (16 / 7 : ℝ) * ((3 / 2 : ℝ) * (1 + 3 / 2 - 3 / 4 - 1 / 2 - 1) *
      (1 + 3 / 2 - 3 / 4 - 1 / 2) * (Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * Real.pi)))) =
      15 * Real.Gamma (1 / 4) ^ 2 / (28 * Real.sqrt (2 * Real.pi)) := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((3 / 2 : ℝ) - 3 / 4) / 2 = 3 / 8 ∧ ((3 / 2 : ℝ) - 3 / 4 + 1) / 2 = 7 / 8 ∧
      ((3 / 2 : ℝ) + 1) / 2 = 5 / 4 ∧ ((3 / 2 : ℝ) + 2) / 2 = 7 / 4 ∧
      ((1 : ℝ) + 3 / 2 - 3 / 4 - 1 / 2 + 1) / 2 = 9 / 8 ∧
      ((1 : ℝ) + 3 / 2 - 3 / 4 - 1 / 2 + 2) / 2 = 13 / 8 ∧
      (1 : ℝ) - 3 / 4 = 1 / 4 ∧ (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
  have hpoly : negQuarterClassicalPoly (3 / 4) (1 / 2) 1 (3 / 2) n =
      (4 * (n : ℝ) + 1) * (8 * (n : ℝ) + 7) * (5 * (n : ℝ) + 3) / 16 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr14 := pochhammer_div_add_one (x := 1 / 4) (fun m ↦ by positivity) n
  have hr78 := pochhammer_div_add_one (x := 7 / 8) (fun m ↦ by positivity) n
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hr14
  rw [show (7 / 8 : ℝ) + 1 = 15 / 8 by norm_num] at hr78
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h98 : pochhammer (9 / 8 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h138 : pochhammer (13 / 8 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h158 : pochhammer (15 / 8 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (3 / 8 : ℝ) n * pochhammer (7 / 8 : ℝ) n /
        (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
          pochhammer (9 / 8 : ℝ) n * pochhammer (13 / 8 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 / 4 : ℝ) n * pochhammer (1 : ℝ) n /
          pochhammer (1 : ℝ) n) =
      (pochhammer (3 / 8 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (15 / 8 : ℝ) n /
        (pochhammer (9 / 8 : ℝ) n * pochhammer (13 / 8 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) *
        (pochhammer (7 / 8 : ℝ) n / pochhammer (15 / 8 : ℝ) n) := by
    field_simp [h54, h74, h98, h138, h158, h1]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr14, hr78]
  have d1 : (1 / 4 : ℝ) + n ≠ 0 := by positivity
  have d2 : (7 / 8 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

/-- **Section 4.2 Example 20 (`2^(14/3) √3 Γ(1/3)^3 / (5 π^2)` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (-1 / 4) n * pochhammer (1 / 4) n *`
` pochhammer (5 / 6) n / (pochhammer 1 n * pochhammer (5 / 3) n * pochhammer 2 n))`
` * (20 * n + 17)) ((2 : ℝ) ^ (14 / 3 : ℝ) * √3 * Γ(1 / 3) ^ 3 / (5 * π ^ 2))`. -/
theorem ramanujan_type_ex20_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (-1 / 4 : ℝ) n * pochhammer (1 / 4 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          (pochhammer (1 : ℝ) n * pochhammer (5 / 3 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (20 * (n : ℝ) + 17))
      ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (5 * Real.pi ^ 2)) := by
  have hcl := theoremnegquart_classical (a := 3 / 2) (b := 1 / 6) (c := 2) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom_symm (a := 3 / 2) (b := 1 / 6) (c := 2)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma 2 * Real.Gamma (2 - 3 / 2 - 1 / 6) /
      (Real.Gamma (2 - 3 / 2) * Real.Gamma (2 - 1 / 6)) =
      6 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 /
        (5 * (2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi ^ 2) := by
    rw [show (2 : ℝ) - 3 / 2 - 1 / 6 = 1 / 3 by norm_num,
      show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num,
      show (2 : ℝ) - 1 / 6 = 11 / 6 by norm_num,
      show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_two, Real.Gamma_one_half_eq, gamma_five_sixths_eq_gamma_one_third]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hp_ne : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hG3, hs3, hspi, hpi, hp_ne]
    exact (Real.sq_sqrt Real.pi_pos.le).symm
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left 24
  have hval : 24 * ((1 : ℝ) * (2 + 1 - 3 / 2 - 1 / 6 - 1) * (2 + 1 - 3 / 2 - 1 / 6) *
      (6 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 /
        (5 * (2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi ^ 2))) =
      (2 : ℝ) ^ (14 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (5 * Real.pi ^ 2) := by
    have hp_ne : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hp64 : (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (14 / 3 : ℝ) = 64 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    field_simp [hp_ne, hpi]
    linear_combination -24 * hp64
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((1 : ℝ) - 3 / 2) / 2 = -1 / 4 ∧ ((1 : ℝ) - 3 / 2 + 1) / 2 = 1 / 4 ∧
      ((1 : ℝ) + 1) / 2 = 1 ∧ ((1 : ℝ) + 2) / 2 = 3 / 2 ∧
      ((2 : ℝ) + 1 - 3 / 2 - 1 / 6 + 1) / 2 = 7 / 6 ∧
      ((2 : ℝ) + 1 - 3 / 2 - 1 / 6 + 2) / 2 = 5 / 3 ∧
      (2 : ℝ) - 3 / 2 = 1 / 2 ∧ (1 : ℝ) - 1 / 6 = 5 / 6 := by norm_num
  have hpoly : negQuarterClassicalPoly (3 / 2) (1 / 6) 2 1 n =
      (6 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (20 * (n : ℝ) + 17) / 24 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr16 := pochhammer_div_add_one (x := 1 / 6) (fun m ↦ by positivity) n
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num] at hr16
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h53 : pochhammer (5 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2 : pochhammer (2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (-1 / 4 : ℝ) n * pochhammer (1 / 4 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
          pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        (pochhammer (1 / 6 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          pochhammer (2 : ℝ) n) =
      (pochhammer (-1 / 4 : ℝ) n * pochhammer (1 / 4 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (5 / 3 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (pochhammer (1 / 6 : ℝ) n / pochhammer (7 / 6 : ℝ) n) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) := by
    field_simp [h1, h32, h76, h53, h2]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr16, hr12]
  have d1 : (1 / 6 : ℝ) + n ≠ 0 := by positivity
  have d2 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

/-- **Section 4.2 Example 21 (`21 π^(3/2) / (2 √2 Γ(1/4)^2)` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (1 / 2) n * pochhammer (5 / 4) n *`
` pochhammer (3 / 2) n / (pochhammer (3 / 4) n * pochhammer (11 / 8) n * pochhammer (15 / 8) n))`
` * (5 * n + 4)) (21 * π ^ (3 / 2 : ℝ) / (2 * √2 * Γ(1 / 4) ^ 2))`. -/
theorem ramanujan_type_ex21_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 4 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
          (pochhammer (3 / 4 : ℝ) n * pochhammer (11 / 8 : ℝ) n * pochhammer (15 / 8 : ℝ) n)) *
        (5 * (n : ℝ) + 4))
      (21 * Real.pi ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2 * Real.Gamma (1 / 4) ^ 2)) := by
  have hcl := theoremnegquart_classical (a := -1 / 2) (b := 1 / 4) (c := 1) (d := 1 / 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := -1 / 2) (b := 1 / 4) (d := 1 / 2)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (1 / 2) * Real.Gamma (1 / 2 - (-1 / 2) - 1 / 4) /
      (Real.Gamma (1 / 2 - (-1 / 2)) * Real.Gamma (1 / 2 - 1 / 4)) =
      2 * Real.pi ^ (3 / 2 : ℝ) / (Real.sqrt 2 * Real.Gamma (1 / 4) ^ 2) := by
    rw [show (1 / 2 : ℝ) - (-1 / 2) - 1 / 4 = 3 / 4 by norm_num,
      show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num,
      show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
      Real.Gamma_one_half_eq, gamma_three_quarters, Real.Gamma_one, pi_rpow_three_halves]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hG4, hs2]
    exact Real.sq_sqrt (by norm_num)
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left 8
  have hval : 8 * ((1 / 2 : ℝ) * (1 + 1 / 2 - (-1 / 2) - 1 / 4 - 1) *
      (1 + 1 / 2 - (-1 / 2) - 1 / 4) *
      (2 * Real.pi ^ (3 / 2 : ℝ) / (Real.sqrt 2 * Real.Gamma (1 / 4) ^ 2))) =
      21 * Real.pi ^ (3 / 2 : ℝ) / (2 * Real.sqrt 2 * Real.Gamma (1 / 4) ^ 2) := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((1 / 2 : ℝ) - (-1 / 2)) / 2 = 1 / 2 ∧ ((1 / 2 : ℝ) - (-1 / 2) + 1) / 2 = 1 ∧
      ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 ∧ ((1 / 2 : ℝ) + 2) / 2 = 5 / 4 ∧
      ((1 : ℝ) + 1 / 2 - (-1 / 2) - 1 / 4 + 1) / 2 = 11 / 8 ∧
      ((1 : ℝ) + 1 / 2 - (-1 / 2) - 1 / 4 + 2) / 2 = 15 / 8 ∧
      (1 : ℝ) - (-1 / 2) = 3 / 2 ∧ (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
  have hpoly : negQuarterClassicalPoly (-1 / 2) (1 / 4) 1 (1 / 2) n =
      (4 * (n : ℝ) + 1) ^ 2 * (5 * (n : ℝ) + 4) / 8 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr14 := pochhammer_div_add_one (x := 1 / 4) (fun m ↦ by positivity) n
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hr14
  have h34 : pochhammer (3 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h118 : pochhammer (11 / 8 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h158 : pochhammer (15 / 8 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n /
        (pochhammer (3 / 4 : ℝ) n * pochhammer (5 / 4 : ℝ) n *
          pochhammer (11 / 8 : ℝ) n * pochhammer (15 / 8 : ℝ) n)) *
        (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 2 : ℝ) n * pochhammer (1 / 4 : ℝ) n /
          pochhammer (1 : ℝ) n) =
      (pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 4 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
        (pochhammer (3 / 4 : ℝ) n * pochhammer (11 / 8 : ℝ) n * pochhammer (15 / 8 : ℝ) n)) *
        (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) ^ 2 := by
    field_simp [h34, h54, h118, h158, h1]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr14]
  have d1 : (1 / 4 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1]
  ring

/-- **Section 4.2 Example 22 (`2^(11/3) Γ(1/3)^3 / (5 √3 π^2)` Ramanujan-type formula)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (1 / 4) n * pochhammer (3 / 4) n *`
` pochhammer (5 / 6) n / (pochhammer 1 n ^ 2 * pochhammer (5 / 3) n)) * (4 * n + 3))`
`((2 : ℝ) ^ (11 / 3 : ℝ) * Γ(1 / 3) ^ 3 / (5 * √3 * π ^ 2))`. -/
theorem ramanujan_type_ex22_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          (pochhammer (1 : ℝ) n ^ 2 * pochhammer (5 / 3 : ℝ) n)) *
        (4 * (n : ℝ) + 3))
      ((2 : ℝ) ^ (11 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 /
        (5 * Real.sqrt 3 * Real.pi ^ 2)) := by
  have hcl := theoremnegquart_classical (a := 1 / 2) (b := 1 / 6) (c := 1) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 2) (b := 1 / 6) (d := 1)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma 1 * Real.Gamma (1 - 1 / 2 - 1 / 6) /
      (Real.Gamma (1 - 1 / 2) * Real.Gamma (1 - 1 / 6)) =
      3 * Real.Gamma (1 / 3) ^ 3 /
        ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.sqrt 3 * Real.pi ^ 2) := by
    rw [show (1 : ℝ) - 1 / 2 - 1 / 6 = 1 / 3 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
      Real.Gamma_one, Real.Gamma_one_half_eq, gamma_five_sixths_eq_gamma_one_third]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hp_ne : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hG3, hs3, hspi, hpi, hp_ne]
    rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (24 / 5 : ℝ)
  have hval : (24 / 5 : ℝ) * ((1 : ℝ) * (1 + 1 - 1 / 2 - 1 / 6 - 1) *
      (1 + 1 - 1 / 2 - 1 / 6) *
      (3 * Real.Gamma (1 / 3) ^ 3 / ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.sqrt 3 * Real.pi ^ 2))) =
      (2 : ℝ) ^ (11 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 /
        (5 * Real.sqrt 3 * Real.pi ^ 2) := by
    have hp_ne : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hp32 : (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (11 / 3 : ℝ) = 32 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    field_simp [hp_ne, hs3, hpi]
    linear_combination -144 * hp32
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((1 : ℝ) - 1 / 2) / 2 = 1 / 4 ∧ ((1 : ℝ) - 1 / 2 + 1) / 2 = 3 / 4 ∧
      ((1 : ℝ) + 1) / 2 = 1 ∧ ((1 : ℝ) + 2) / 2 = 3 / 2 ∧
      ((1 : ℝ) + 1 - 1 / 2 - 1 / 6 + 1) / 2 = 7 / 6 ∧
      ((1 : ℝ) + 1 - 1 / 2 - 1 / 6 + 2) / 2 = 5 / 3 ∧
      (1 : ℝ) - 1 / 2 = 1 / 2 ∧ (1 : ℝ) - 1 / 6 = 5 / 6 := by norm_num
  have hpoly : negQuarterClassicalPoly (1 / 2) (1 / 6) 1 1 n =
      5 * (6 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) / 24 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr16 := pochhammer_div_add_one (x := 1 / 6) (fun m ↦ by positivity) n
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num] at hr16
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h53 : pochhammer (5 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
          pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        (pochhammer (1 / 6 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          pochhammer (1 : ℝ) n) =
      (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
        (pochhammer (1 : ℝ) n ^ 2 * pochhammer (5 / 3 : ℝ) n)) *
        (pochhammer (1 / 6 : ℝ) n / pochhammer (7 / 6 : ℝ) n) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) := by
    field_simp [h1, h32, h76, h53]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr16, hr12]
  have d1 : (1 / 6 : ℝ) + n ≠ 0 := by positivity
  have d2 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1, d2]
  ring

end Papers.arxiv_2602_14314
