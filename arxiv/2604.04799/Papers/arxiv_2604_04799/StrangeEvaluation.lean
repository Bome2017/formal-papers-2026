module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a
   $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper", arXiv:2604.04799,
   https://arxiv.org/abs/2604.04799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Papers.arxiv_2604_04799.GosperIntegral

/-!
# Degree-12 Hypergeometric Transformation and Strange ${}_2F_1$-Evaluation

This module formalizes the derivation of the headline ${}_2F_1$-evaluation at
$(172872 / 185039)^2$ from Gosper's ${}_2F_1(1/4)$-identity under standard Lean axioms:

1. **First and second quadratic transformations**: reduces ${}_2F_1(1/2, 5/8; 5/4; z)$ first to
   ${}_2F_1(3/8, 7/8; 9/8; z^2 / (2 - z)^2)$ on $|z| < 1$, and then on $(-1/2, 1/2)$ to
   ${}_2F_1(7/16, 15/16; 9/8; 16 z^2 (z - 1) / (4 - 4z - z^2)^2)$.
2. **Goursat cubic and degree-12 transformation**: applies Goursat's cubic transformation at
   $a = 7/16$ on $[0, 1/4]$ to relate ${}_2F_1(1/2, 5/8; 5/4; z)$ with an explicit radical
   prefactor to ${}_2F_1(7/48, 31/48; 9/8; w_{12}(z))$, where
   $w_{12}(1/4) = (172872 / 185039)^2$.
3. **Specialization at $b = 5/8$ and $z = 1/4$**: evaluates ${}_2F_1(1/2, 5/8; 5/4; 1/4)$ in
   terms of $\Gamma(1/8)^3 \Gamma(5/8)$ via Gosper's identity, Legendre duplication, and Euler
   reflection, and combines this with the degree-12 transformation at $z = 1/4$ to obtain the
   motivating evaluation.

## Main declarations

* `Papers.«arxiv-2604.04799».gosper_first_quadratic_transform`
* `Papers.«arxiv-2604.04799».gosper_second_quadratic_transform`
* `Papers.«arxiv-2604.04799».gosper_degree_twelve_transform`
* `Papers.«arxiv-2604.04799».gosper_five_eighths_quarter`
* `Papers.«arxiv-2604.04799».strange_hypergeometric_evaluation`

## Source correspondence

* `main.tex` (`arXiv:2604.04799v2`, Subsections 1.1 and 3.1):
  - Eq. (15) (`\label{afterfirstquad}`): `gosper_first_quadratic_transform`.
  - Second quadratic transformation (`a = 7/8`, `b = 3/8`):
    `gosper_second_quadratic_transform`.
  - Goursat cubic composition and degree-12 transformation (`a = 7/16`):
    `gosper_degree_twelve_transform`.
  - Specialization of Gosper's identity at `b = 5/8`, `z = 1/4`:
    `gosper_five_eighths_quarter`.
  - Eq. (11) (`\label{maineval}`): `strange_hypergeometric_evaluation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04799

open Set

/-! ### 1. First and Second Quadratic Transformations -/

/-- First quadratic transformation for `${}_2F_1(1/2, 5/8; 5/4; z)` on `|z| < 1`. -/
theorem gosper_first_quadratic_transform {z : ℝ} (hz : |z| < 1) :
    ₂F₁ (1 / 2 : ℝ) (5 / 8) (5 / 4) z =
      (1 - z) ^ (1 / 8 : ℝ) * (1 - z / 2) ^ (-3 / 4 : ℝ) *
        ₂F₁ (3 / 8 : ℝ) (7 / 8) (9 / 8) (z ^ 2 / (2 - z) ^ 2) := by
  have hb : ∀ n : ℕ, 2 * (5 / 8 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hb' : ∀ n : ℕ, (5 / 8 : ℝ) + 1 / 2 + n ≠ 0 := fun n ↦ by positivity
  have h := Real.ordinaryHypergeometric_quad_two_mul (a := (1 / 2 : ℝ)) (b := (5 / 8 : ℝ))
    hb hb' hz
  rw [show 2 * (5 / 8 : ℝ) = 5 / 4 by norm_num,
    show (5 / 8 : ℝ) - 1 / 2 = 1 / 8 by norm_num,
    show (1 / 2 : ℝ) - 5 / 4 = -3 / 4 by norm_num,
    show (5 / 8 : ℝ) - (1 / 2 : ℝ) / 2 = 3 / 8 by norm_num,
    show (5 / 8 : ℝ) + (1 - (1 / 2 : ℝ)) / 2 = 7 / 8 by norm_num,
    show (5 / 8 : ℝ) + 1 / 2 = 9 / 8 by norm_num] at h
  exact h

private lemma quad_arg_mem_Ioo {z : ℝ} (hz0 : -1 / 2 < z) (hz1 : z < 1 / 2) :
    z ^ 2 / (2 - z) ^ 2 ∈ Ioo (-1 / 3 : ℝ) ((2 - Real.sqrt 2) / 4) := by
  have h2z : 0 < 2 - z := by linarith
  have h2z_sq : 0 < (2 - z) ^ 2 := sq_pos_of_pos h2z
  have hnonneg : 0 ≤ z ^ 2 / (2 - z) ^ 2 := div_nonneg (sq_nonneg z) h2z_sq.le
  have hlt_ninth : z ^ 2 / (2 - z) ^ 2 < 1 / 9 := by
    rw [div_lt_div_iff₀ h2z_sq (by norm_num : (0 : ℝ) < 9)]
    nlinarith
  have hsqrt2_lt : 9 * Real.sqrt 2 < 14 := by
    have hsq : (9 * Real.sqrt 2) ^ 2 < 14 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨by linarith, by linarith⟩

private lemma quad_denom_pos {z : ℝ} (hz0 : -1 / 2 < z) (hz1 : z < 1 / 2) :
    0 < 4 - 4 * z - z ^ 2 := by
  nlinarith [sq_nonneg z]

private lemma quad_prefactor_eq {z : ℝ} (hz0 : -1 / 2 < z) (hz1 : z < 1 / 2) :
    (1 - 2 * (z ^ 2 / (2 - z) ^ 2)) ^ (-(7 / 8 : ℝ)) =
      (2 - z) ^ (7 / 4 : ℝ) / (4 - 4 * z - z ^ 2) ^ (7 / 8 : ℝ) := by
  have h2z : 0 < 2 - z := by linarith
  have h2z_ne : 2 - z ≠ 0 := h2z.ne'
  have hq : 0 < 4 - 4 * z - z ^ 2 := quad_denom_pos hz0 hz1
  have hinner : 1 - 2 * (z ^ 2 / (2 - z) ^ 2) = (4 - 4 * z - z ^ 2) / (2 - z) ^ 2 := by
    field_simp [h2z_ne]
    ring
  rw [hinner, Real.rpow_neg_eq_inv_rpow, inv_div,
    Real.div_rpow (sq_nonneg (2 - z)) hq.le,
    ← Real.rpow_natCast_mul h2z.le 2 (7 / 8 : ℝ)]
  norm_num

private lemma quad_transformed_arg_eq {z : ℝ} (hz0 : -1 / 2 < z) (hz1 : z < 1 / 2) :
    4 * (z ^ 2 / (2 - z) ^ 2) * (z ^ 2 / (2 - z) ^ 2 - 1) /
        (2 * (z ^ 2 / (2 - z) ^ 2) - 1) ^ 2 =
      16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2 := by
  have h2z_ne : 2 - z ≠ 0 := by linarith
  have hq_ne : 4 - 4 * z - z ^ 2 ≠ 0 := (quad_denom_pos hz0 hz1).ne'
  have hden_ne : 2 * (z ^ 2 / (2 - z) ^ 2) - 1 ≠ 0 := by
    have heq : 2 * (z ^ 2 / (2 - z) ^ 2) - 1 = -(4 - 4 * z - z ^ 2) / (2 - z) ^ 2 := by
      field_simp [h2z_ne]
      ring
    rw [heq]
    exact div_ne_zero (neg_ne_zero.mpr hq_ne) (pow_ne_zero 2 h2z_ne)
  field_simp [h2z_ne, hq_ne, hden_ne]
  ring

/-- Second quadratic transformation for `${}_2F_1(1/2, 5/8; 5/4; z)` on `(-1/2, 1/2)`. -/
theorem gosper_second_quadratic_transform {z : ℝ} (hz0 : -1 / 2 < z) (hz1 : z < 1 / 2) :
    ₂F₁ (1 / 2 : ℝ) (5 / 8) (5 / 4) z =
      (1 - z) ^ (1 / 8 : ℝ) * (1 - z / 2) ^ (-3 / 4 : ℝ) *
        ((2 - z) ^ (7 / 4 : ℝ) / (4 - 4 * z - z ^ 2) ^ (7 / 8 : ℝ)) *
        ₂F₁ (7 / 16 : ℝ) (15 / 16) (9 / 8) (16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2) := by
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [gosper_first_quadratic_transform hz_abs,
    ordinaryHypergeometric_symm (3 / 8 : ℝ) (7 / 8) (9 / 8)]
  have hc : ∀ n : ℕ, ((7 / 8 : ℝ) + 3 / 8 + 1) / 2 + n ≠ 0 := fun n ↦ by positivity
  have hquad := Real.ordinaryHypergeometric_quad_half_add (a := (7 / 8 : ℝ)) (b := (3 / 8 : ℝ))
    hc (quad_arg_mem_Ioo hz0 hz1)
  have h1 : ((7 / 8 : ℝ) + 3 / 8 + 1) / 2 = 9 / 8 := by norm_num
  have h2 : (7 / 8 : ℝ) / 2 = 7 / 16 := by norm_num
  have h3 : ((7 / 8 : ℝ) + 1) / 2 = 15 / 16 := by norm_num
  rw [h1, h2, h3, quad_prefactor_eq hz0 hz1, quad_transformed_arg_eq hz0 hz1] at hquad
  rw [hquad]
  ring

/-! ### 2. Goursat Cubic Transformation and Degree-12 Identity -/

private lemma cubic_input_mem_Icc {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 4)) :
    16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2 ∈ Icc (-19 / 200 : ℝ) (1 / 200) := by
  rcases hz with ⟨hz0, hz1⟩
  have hq : 47 / 16 ≤ 4 - 4 * z - z ^ 2 := by nlinarith
  have hq_pos : 0 < 4 - 4 * z - z ^ 2 := by linarith
  have hq_sq : (47 / 16 : ℝ) ^ 2 ≤ (4 - 4 * z - z ^ 2) ^ 2 := by nlinarith
  have hnum_le : 16 * z ^ 2 * (1 - z) ≤ 3 / 4 := by
    have hdiff : 0 ≤ (1 / 4 - z) * (3 / 16 + 3 / 4 * z - z ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hq_pos)]
    nlinarith
  · have hnonpos : 16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg z]) (sq_nonneg _)
    linarith

private lemma quartic_denom_pos {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 4)) :
    0 < z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16 := by
  rcases hz with ⟨hz0, hz1⟩
  have hz3 : z ^ 3 ≤ 1 / 64 := by nlinarith [sq_nonneg z]
  nlinarith [sq_nonneg z, sq_nonneg (z ^ 2)]

private lemma cubic_one_sub_nine_mul_eq {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 4)) :
    1 - 9 * (16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2) =
      (z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16) / (4 - 4 * z - z ^ 2) ^ 2 := by
  have hq_pos : 0 < 4 - 4 * z - z ^ 2 := quad_denom_pos (by linarith [hz.1]) (by linarith [hz.2])
  have hq2_ne : (4 - 4 * z - z ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hq_pos.ne'
  rw [eq_div_iff hq2_ne, sub_mul, one_mul, mul_div_assoc', div_mul_cancel₀ _ hq2_ne]
  ring

private lemma cubic_prefactor_combine {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 4)) :
    (1 - z) ^ (1 / 8 : ℝ) * (1 - z / 2) ^ (-3 / 4 : ℝ) *
        ((2 - z) ^ (7 / 4 : ℝ) / (4 - 4 * z - z ^ 2) ^ (7 / 8 : ℝ)) *
        (1 - 9 * (16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2)) ^
          (-2 * (7 / 16 : ℝ) / 3) =
      (2 : ℝ) ^ (3 / 4 : ℝ) * (1 - z) ^ (1 / 8 : ℝ) * (2 - z) /
        ((4 - 4 * z - z ^ 2) * (z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16)) ^
          (7 / 24 : ℝ) := by
  rcases hz with ⟨hz0, hz1⟩
  have h2z_pos : 0 < 2 - z := by linarith
  have hq_pos : 0 < 4 - 4 * z - z ^ 2 := quad_denom_pos (by linarith) (by linarith)
  have hp_pos : 0 < z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16 :=
    quartic_denom_pos ⟨hz0, hz1⟩
  have h1z2 : (1 - z / 2) ^ (-3 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) * (2 - z) ^ (-3 / 4 : ℝ) := by
    rw [show 1 - z / 2 = (2 - z) / 2 by ring, show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num,
      Real.rpow_neg_eq_inv_rpow, inv_div, Real.div_rpow (by norm_num) h2z_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg h2z_pos.le, show -(3 / 4 : ℝ) = -3 / 4 by norm_num]
  have h2z_comb : (2 - z) ^ (-3 / 4 : ℝ) * (2 - z) ^ (7 / 4 : ℝ) = 2 - z := by
    rw [← Real.rpow_add h2z_pos, show (-3 / 4 : ℝ) + 7 / 4 = 1 by norm_num, Real.rpow_one]
  have hcub_pow :
      ((z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16) / (4 - 4 * z - z ^ 2) ^ 2) ^
          (-2 * (7 / 16 : ℝ) / 3) =
        (4 - 4 * z - z ^ 2) ^ (7 / 12 : ℝ) /
          (z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16) ^ (7 / 24 : ℝ) := by
    rw [show -2 * (7 / 16 : ℝ) / 3 = -(7 / 24 : ℝ) by norm_num, Real.rpow_neg_eq_inv_rpow,
      inv_div, Real.div_rpow (sq_nonneg _) hp_pos.le,
      ← Real.rpow_natCast_mul hq_pos.le 2 (7 / 24 : ℝ),
      show (2 : ℕ) * (7 / 24 : ℝ) = 7 / 12 by norm_num]
  have hq_mul : (4 - 4 * z - z ^ 2) ^ (7 / 12 : ℝ) * (4 - 4 * z - z ^ 2) ^ (7 / 24 : ℝ) =
      (4 - 4 * z - z ^ 2) ^ (7 / 8 : ℝ) := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hq8_ne : (4 - 4 * z - z ^ 2) ^ (7 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
  have hq24_ne : (4 - 4 * z - z ^ 2) ^ (7 / 24 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
  have hp24_ne : (z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16) ^ (7 / 24 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hp_pos _).ne'
  rw [h1z2, cubic_one_sub_nine_mul_eq ⟨hz0, hz1⟩, hcub_pow, Real.mul_rpow hq_pos.le hp_pos.le]
  set u := (1 - z) ^ (1 / 8 : ℝ)
  set c2 := (2 : ℝ) ^ (3 / 4 : ℝ)
  set v1 := (2 - z) ^ (-3 / 4 : ℝ)
  set v2 := (2 - z) ^ (7 / 4 : ℝ)
  set q8 := (4 - 4 * z - z ^ 2) ^ (7 / 8 : ℝ)
  set q12 := (4 - 4 * z - z ^ 2) ^ (7 / 12 : ℝ)
  set q24 := (4 - 4 * z - z ^ 2) ^ (7 / 24 : ℝ)
  set p24 := (z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16) ^ (7 / 24 : ℝ)
  field_simp [hq8_ne, hq24_ne, hp24_ne]
  linear_combination u * c2 * q12 * q24 * h2z_comb + u * c2 * (2 - z) * hq_mul

private lemma cubic_transformed_arg_eq {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 4)) :
    -27 * (16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2) *
        (1 - 16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2) ^ 2 /
        (1 - 9 * (16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2)) ^ 2 =
      -432 * (z - 2) ^ 8 * (z - 1) * z ^ 2 /
        ((z ^ 2 + 4 * z - 4) ^ 2 *
          (z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16) ^ 2) := by
  have hq_pos : 0 < 4 - 4 * z - z ^ 2 := quad_denom_pos (by linarith [hz.1]) (by linarith [hz.2])
  have hq2_ne : (4 - 4 * z - z ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hq_pos.ne'
  have hp_ne : z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16 ≠ 0 := (quartic_denom_pos hz).ne'
  have h1w : 1 - 16 * z ^ 2 * (z - 1) / (4 - 4 * z - z ^ 2) ^ 2 =
      (z - 2) ^ 4 / (4 - 4 * z - z ^ 2) ^ 2 := by
    rw [eq_div_iff hq2_ne, sub_mul, one_mul, div_mul_cancel₀ _ hq2_ne]
    ring
  rw [h1w, cubic_one_sub_nine_mul_eq hz,
    show (z ^ 2 + 4 * z - 4) ^ 2 = (4 - 4 * z - z ^ 2) ^ 2 by ring]
  set Q := (4 - 4 * z - z ^ 2) ^ 2
  set P := z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16
  field_simp [hq2_ne, hp_ne]
  ring

/-- Degree-12 hypergeometric transformation for `${}_2F_1(1/2, 5/8; 5/4; z)` on `[0, 1/4]`,
obtained by composing the two quadratic transformations with Goursat's cubic transformation at
`a = 7/16`. -/
theorem gosper_degree_twelve_transform {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 4)) :
    ₂F₁ (1 / 2 : ℝ) (5 / 8) (5 / 4) z =
      ((2 : ℝ) ^ (3 / 4 : ℝ) * (1 - z) ^ (1 / 8 : ℝ) * (2 - z) /
          ((4 - 4 * z - z ^ 2) * (z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16)) ^
            (7 / 24 : ℝ)) *
        ₂F₁ (7 / 48 : ℝ) (31 / 48) (9 / 8)
          (-432 * (z - 2) ^ 8 * (z - 1) * z ^ 2 /
            ((z ^ 2 + 4 * z - 4) ^ 2 *
              (z ^ 4 - 136 * z ^ 3 + 152 * z ^ 2 - 32 * z + 16) ^ 2)) := by
  have hz0 : -1 / 2 < z := by linarith [hz.1]
  have hz1 : z < 1 / 2 := by linarith [hz.2]
  rw [gosper_second_quadratic_transform hz0 hz1]
  have hc : ∀ n : ℕ, (4 * (7 / 16 : ℝ) + 5) / 6 + n ≠ 0 := fun n ↦ by positivity
  have hcub := Real.ordinaryHypergeometric_cubic_four_add_five (a := (7 / 16 : ℝ))
    hc (cubic_input_mem_Icc hz)
  have ha1 : (7 / 16 : ℝ) + 1 / 2 = 15 / 16 := by norm_num
  have ha2 : (4 * (7 / 16 : ℝ) + 5) / 6 = 9 / 8 := by norm_num
  have ha3 : (7 / 16 : ℝ) / 3 = 7 / 48 := by norm_num
  have ha4 : (7 / 48 : ℝ) + 1 / 2 = 31 / 48 := by norm_num
  rw [ha1, ha2, ha3, ha4, cubic_transformed_arg_eq hz] at hcub
  rw [hcub, ← mul_assoc, cubic_prefactor_combine hz]

/-! ### 3. Specialization at $b = 5/8$, $z = 1/4$ and Headline Evaluation -/

private lemma sin_pi_div_eight_sq :
    Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
  have hcos := Real.cos_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hcos
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 8)
  linarith

private lemma gamma_five_fourths_eq :
    Real.Gamma (5 / 4) =
      Real.Gamma (1 / 8) * Real.Gamma (5 / 8) /
        (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt Real.pi) := by
  have hstep : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num]
    exact Real.Gamma_add_one (by norm_num)
  have hdupl := Real.Gamma_mul_Gamma_add_half (1 / 8 : ℝ)
  rw [show (1 / 8 : ℝ) + 1 / 2 = 5 / 8 by norm_num,
    show 2 * (1 / 8 : ℝ) = 1 / 4 by norm_num,
    show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num] at hdupl
  have hden_ne : 4 * (2 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt Real.pi ≠ 0 := by
    have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    positivity
  rw [hstep, eq_div_iff hden_ne]
  linear_combination -hdupl

private lemma gamma_seven_eighths_sq_eq :
    Real.Gamma (7 / 8) ^ 2 =
      4 * Real.pi ^ 2 / (Real.Gamma (1 / 8) ^ 2 * (2 - Real.sqrt 2)) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 8 : ℝ)
  rw [show 1 - (1 / 8 : ℝ) = 7 / 8 by norm_num,
    show Real.pi * (1 / 8 : ℝ) = Real.pi / 8 by ring] at href
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hG18_ne : Real.Gamma (1 / 8) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2s2_pos : 0 < 2 - Real.sqrt 2 := by
    have hlt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hprod : Real.Gamma (1 / 8) * Real.Gamma (7 / 8) * Real.sin (Real.pi / 8) = Real.pi := by
    rw [href, div_mul_cancel₀ _ hsin_pos.ne']
  have hsq : Real.Gamma (1 / 8) ^ 2 * Real.Gamma (7 / 8) ^ 2 * Real.sin (Real.pi / 8) ^ 2 =
      Real.pi ^ 2 := by
    linear_combination (Real.Gamma (1 / 8) * Real.Gamma (7 / 8) * Real.sin (Real.pi / 8) +
      Real.pi) * hprod
  rw [sin_pi_div_eight_sq] at hsq
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hG18_ne) h2s2_pos.ne')]
  linear_combination 4 * hsq

/-- Evaluation of `${}_2F_1(1/2, 5/8; 5/4; 1/4)` in terms of `Γ(1/8)` and `Γ(5/8)` via Gosper's
`${}_2F_1(1/4)`-identity at `b = 5/8`. -/
theorem gosper_five_eighths_quarter :
    ₂F₁ (1 / 2 : ℝ) (5 / 8) (5 / 4) (1 / 4) =
      Real.Gamma (1 / 8) ^ 3 * Real.Gamma (5 / 8) /
        (24 * (1 + Real.sqrt 2) * Real.pi ^ 2) := by
  have hgosper := gosper_hypergeometric_quarter_of_mem_Ioo (b := (5 / 8 : ℝ))
    (by norm_num) (by norm_num)
  rw [show (5 / 2 : ℝ) - 2 * (5 / 8 : ℝ) = 5 / 4 by norm_num,
    show 2 * (5 / 8 : ℝ) = 5 / 4 by norm_num,
    show (3 / 2 : ℝ) - (5 / 8 : ℝ) = 7 / 8 by norm_num] at hgosper
  rw [hgosper, gamma_five_fourths_eq, gamma_seven_eighths_sq_eq]
  have h2_split : (2 : ℝ) ^ (5 / 4 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h2_half : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have h2s2_conj : (2 - Real.sqrt 2) * (1 + Real.sqrt 2) = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -hsq
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2_34_ne : (2 : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hG18_ne : Real.Gamma (1 / 8) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h1s2_ne : 1 + Real.sqrt 2 ≠ 0 := by positivity
  have h2s2_ne : 2 - Real.sqrt 2 ≠ 0 := by
    intro h
    have : Real.sqrt 2 = 0 := by linear_combination -h2s2_conj + (1 + Real.sqrt 2) * h
    nlinarith
  rw [h2_split, h2_half]
  set G18 := Real.Gamma (1 / 8)
  set G58 := Real.Gamma (5 / 8)
  set p2 := (2 : ℝ) ^ (3 / 4 : ℝ)
  set s2 := Real.sqrt 2
  set sp := Real.sqrt Real.pi
  field_simp [h2_34_ne, hsp_ne, hpi_ne, hG18_ne, h1s2_ne, h2s2_ne]
  linear_combination 24 * G58 * (s2 * h2s2_conj + hs2_sq)

private lemma degree_twelve_arg_at_quarter :
    -432 * ((1 / 4 : ℝ) - 2) ^ 8 * ((1 / 4 : ℝ) - 1) * (1 / 4 : ℝ) ^ 2 /
        (((1 / 4 : ℝ) ^ 2 + 4 * (1 / 4 : ℝ) - 4) ^ 2 *
          ((1 / 4 : ℝ) ^ 4 - 136 * (1 / 4 : ℝ) ^ 3 + 152 * (1 / 4 : ℝ) ^ 2 -
            32 * (1 / 4 : ℝ) + 16) ^ 2) =
      (172872 / 185039 : ℝ) ^ 2 := by
  norm_num

private lemma degree_twelve_prefactor_at_quarter :
    (2 : ℝ) ^ (3 / 4 : ℝ) * (1 - (1 / 4 : ℝ)) ^ (1 / 8 : ℝ) * (2 - (1 / 4 : ℝ)) /
        ((4 - 4 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2) *
          ((1 / 4 : ℝ) ^ 4 - 136 * (1 / 4 : ℝ) ^ 3 + 152 * (1 / 4 : ℝ) ^ 2 -
            32 * (1 / 4 : ℝ) + 16)) ^ (7 / 24 : ℝ) =
      28 * (3 : ℝ) ^ (1 / 8 : ℝ) / (185039 : ℝ) ^ (7 / 24 : ℝ) := by
  have h1 : (1 - (1 / 4 : ℝ)) ^ (1 / 8 : ℝ) =
      (3 : ℝ) ^ (1 / 8 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show 1 - (1 / 4 : ℝ) = 3 / (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.div_rpow (by norm_num) (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 2 (1 / 8 : ℝ)]
    norm_num
  have h2 : ((4 - 4 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2) *
      ((1 / 4 : ℝ) ^ 4 - 136 * (1 / 4 : ℝ) ^ 3 + 152 * (1 / 4 : ℝ) ^ 2 -
        32 * (1 / 4 : ℝ) + 16)) ^ (7 / 24 : ℝ) =
      (185039 : ℝ) ^ (7 / 24 : ℝ) / (2 : ℝ) ^ (7 / 2 : ℝ) := by
    rw [show (4 - 4 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2) *
        ((1 / 4 : ℝ) ^ 4 - 136 * (1 / 4 : ℝ) ^ 3 + 152 * (1 / 4 : ℝ) ^ 2 -
          32 * (1 / 4 : ℝ) + 16) = 185039 / (2 : ℝ) ^ (12 : ℕ) by norm_num,
      Real.div_rpow (by norm_num) (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 12 (7 / 24 : ℝ)]
    norm_num
  have h2_comb : (2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (7 / 2 : ℝ) =
      16 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (3 / 4 : ℝ) + 7 / 2 = (4 : ℕ) + (1 / 4 : ℝ) by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    norm_num
  have h2_14_ne : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h2_72_ne : (2 : ℝ) ^ (7 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h185_ne : (185039 : ℝ) ^ (7 / 24 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [h1, h2, show 2 - (1 / 4 : ℝ) = 7 / 4 by norm_num]
  set p185 := (185039 : ℝ) ^ (7 / 24 : ℝ)
  set p3 := (3 : ℝ) ^ (1 / 8 : ℝ)
  set q14 := (2 : ℝ) ^ (1 / 4 : ℝ)
  set q34 := (2 : ℝ) ^ (3 / 4 : ℝ)
  set q72 := (2 : ℝ) ^ (7 / 2 : ℝ)
  field_simp [h2_14_ne, h2_72_ne, h185_ne]
  linear_combination 7 * p3 * h2_comb

/-- Evaluation of the degree-12 transformed hypergeometric series
`${}_2F_1(7/48, 31/48; 9/8; (172872 / 185039)^2)` in closed form via `Γ(1/8)` and `Γ(5/8)`. -/
theorem strange_hypergeometric_evaluation :
    ₂F₁ (7 / 48 : ℝ) (31 / 48) (9 / 8) ((172872 / 185039 : ℝ) ^ 2) =
      (185039 : ℝ) ^ (7 / 24 : ℝ) * Real.Gamma (1 / 8) ^ 3 * Real.Gamma (5 / 8) /
        (672 * (1 + Real.sqrt 2) * (3 : ℝ) ^ (1 / 8 : ℝ) * Real.pi ^ 2) := by
  have h12 := gosper_degree_twelve_transform (z := (1 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩
  rw [gosper_five_eighths_quarter, degree_twelve_prefactor_at_quarter,
    degree_twelve_arg_at_quarter] at h12
  have h185_ne : (185039 : ℝ) ^ (7 / 24 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h3_ne : (3 : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h1s2_ne : 1 + Real.sqrt 2 ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  set F := ₂F₁ (7 / 48 : ℝ) (31 / 48) (9 / 8) ((172872 / 185039 : ℝ) ^ 2)
  set G18 := Real.Gamma (1 / 8)
  set G58 := Real.Gamma (5 / 8)
  set p185 := (185039 : ℝ) ^ (7 / 24 : ℝ)
  set p3 := (3 : ℝ) ^ (1 / 8 : ℝ)
  set s2 := Real.sqrt 2
  field_simp [h185_ne, h3_ne, h1s2_ne, hpi_ne] at h12 ⊢
  linear_combination -h12

end Papers.arxiv_2604_04799

end
