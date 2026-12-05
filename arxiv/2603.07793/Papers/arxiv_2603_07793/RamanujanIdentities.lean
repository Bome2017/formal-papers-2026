module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, "A trigonometric approach to an
   identity by Ramanujan", arXiv:2603.07793, https://arxiv.org/abs/2603.07793. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07793.PolarParameterization
public import Papers.arxiv_2603_07793.TrigonometricLinearization

/-!
# Ramanujan's Entry 45 and Trigonometric Generalizations

This module formalizes Ramanujan's Entry 45 identity and its odd-degree and asymmetric
generalizations from C. Vignat's *A trigonometric approach to an identity by Ramanujan*
(`arXiv:2603.07793`). Both the paper's polar-coordinate trigonometric proofs on $\mathbb{R}$ and
the general polynomial identities over any commutative ring are established, together with
non-degenerate concrete rational instances.

## Main declarations

- `polar_even_power_sum_single`, `polar_even_power_sum_sub`, `polar_odd_power_sum_single`,
  `polar_odd_power_sum_sub`: reduction of signed power sums of polar triples to `trigPowerSum`.
- `ramanujan_entry45_real`, `ramanujan_entry45`: Entry 45 in Chapter 23 of Ramanujan's fourth
  notebook for `a * d = b * c`, proved via polar parameterization on `ℝ` and over any `CommRing`.
- `ramanujan_odd_three_term_real`, `ramanujan_odd_three_term`,
  `ramanujan_odd_three_term_simplified`: three-term odd-power identities (degrees `3, 5, 7`)
  holding unconditionally without `a * d = b * c`.
- `ramanujan_odd_six_term_real`, `ramanujan_odd_six_term`: six-term odd-power generalization
  (degrees `3, 5, 7`) for `a * d - b * c = 0`.
- `ramanujan_degree_eight_prefactor_eq`, `ramanujan_degree_eight_from_six_real`,
  `ramanujan_degree_eight_from_six`, `ramanujan_degree_eight_from_six_factored`,
  `ramanujan_degree_eight_from_six_iff`: degree-6 to degree-8 identities for `a * d = b * c` and
  their equivalence when `a ≠ 0` in an integral domain.
- `ramanujan_entry45_example`, `ramanujan_odd_six_term_example`,
  `ramanujan_degree_eight_example`: non-degenerate rational witnesses with nonzero power sums.

## Source correspondence

- `main_arxiv.tex`:
  - Section 1 (`\label{eq:Ramanujan}`, lines 43–58) & Section 2 (lines 128–136):
    `ramanujan_entry45_real` and `ramanujan_entry45`.
  - Section 3, first proposition (lines 146–163): `ramanujan_odd_three_term_real`,
    `ramanujan_odd_three_term`, and `ramanujan_odd_three_term_simplified`.
  - Section 3, second proposition (`\label{eq:Ramanujan-1}`, lines 170–182):
    `ramanujan_odd_six_term_real` and `ramanujan_odd_six_term`.
  - Section 3, third proposition (lines 186–205): `ramanujan_degree_eight_from_six_real`,
    `ramanujan_degree_eight_from_six`, `ramanujan_degree_eight_from_six_factored`, and
    `ramanujan_degree_eight_from_six_iff`.
-/

public section

namespace Papers.arxiv_2603_07793

/-! ### Polar power-sum reductions -/

/-- For a polar triple `(x, y, z) = (ρ cos θ, ρ cos (θ - 2π/3), ρ cos (θ + 2π/3))`, the even-power
sum `(-y) ^ (2 * k) + x ^ (2 * k) + z ^ (2 * k)` equals `ρ ^ (2 * k) * trigPowerSum (2 * k) θ`. -/
theorem polar_even_power_sum_single (ρ θ : ℝ) (k : ℕ) :
    (-(ρ * Real.cos (θ - 2 * Real.pi / 3))) ^ (2 * k) +
        (ρ * Real.cos θ) ^ (2 * k) +
        (ρ * Real.cos (θ + 2 * Real.pi / 3)) ^ (2 * k) =
      ρ ^ (2 * k) * trigPowerSum (2 * k) θ := by
  have heven : Even (2 * k) := even_two_mul k
  rw [heven.neg_pow, mul_pow, mul_pow, mul_pow, trigPowerSum_def]
  ring

/-- For two polar triples with common radius `ρ` and angles `θ₁, θ₂`, the alternating even-power
difference `(-y₁)^(2k) + x₁^(2k) - x₂^(2k) - (-y₂)^(2k) + z₁^(2k) - z₂^(2k)` equals
`ρ ^ (2 * k) * (trigPowerSum (2 * k) θ₁ - trigPowerSum (2 * k) θ₂)`. -/
theorem polar_even_power_sum_sub (ρ θ₁ θ₂ : ℝ) (k : ℕ) :
    (-(ρ * Real.cos (θ₁ - 2 * Real.pi / 3))) ^ (2 * k) +
        (ρ * Real.cos θ₁) ^ (2 * k) -
        (ρ * Real.cos θ₂) ^ (2 * k) -
        (-(ρ * Real.cos (θ₂ - 2 * Real.pi / 3))) ^ (2 * k) +
        (ρ * Real.cos (θ₁ + 2 * Real.pi / 3)) ^ (2 * k) -
        (ρ * Real.cos (θ₂ + 2 * Real.pi / 3)) ^ (2 * k) =
      ρ ^ (2 * k) * (trigPowerSum (2 * k) θ₁ - trigPowerSum (2 * k) θ₂) := by
  have h1 := polar_even_power_sum_single ρ θ₁ k
  have h2 := polar_even_power_sum_single ρ θ₂ k
  linarith

/-- For a polar triple `(x, y, z)`, the odd-power sum `x ^ (2 * k + 1) + y ^ (2 * k + 1) +
z ^ (2 * k + 1)` equals `ρ ^ (2 * k + 1) * trigPowerSum (2 * k + 1) θ`. -/
theorem polar_odd_power_sum_single (ρ θ : ℝ) (k : ℕ) :
    (ρ * Real.cos θ) ^ (2 * k + 1) +
        (ρ * Real.cos (θ - 2 * Real.pi / 3)) ^ (2 * k + 1) +
        (ρ * Real.cos (θ + 2 * Real.pi / 3)) ^ (2 * k + 1) =
      ρ ^ (2 * k + 1) * trigPowerSum (2 * k + 1) θ := by
  rw [mul_pow, mul_pow, mul_pow, trigPowerSum_def]
  ring

/-- For two polar triples with common radius `ρ` and angles `θ₁, θ₂`, the difference of their
odd-power sums equals `ρ ^ (2 * k + 1) * (trigPowerSum (2 * k + 1) θ₁ -
trigPowerSum (2 * k + 1) θ₂)`. -/
theorem polar_odd_power_sum_sub (ρ θ₁ θ₂ : ℝ) (k : ℕ) :
    ((ρ * Real.cos θ₁) ^ (2 * k + 1) +
        (ρ * Real.cos (θ₁ - 2 * Real.pi / 3)) ^ (2 * k + 1) +
        (ρ * Real.cos (θ₁ + 2 * Real.pi / 3)) ^ (2 * k + 1)) -
      ((ρ * Real.cos θ₂) ^ (2 * k + 1) +
        (ρ * Real.cos (θ₂ - 2 * Real.pi / 3)) ^ (2 * k + 1) +
        (ρ * Real.cos (θ₂ + 2 * Real.pi / 3)) ^ (2 * k + 1)) =
      ρ ^ (2 * k + 1) * (trigPowerSum (2 * k + 1) θ₁ - trigPowerSum (2 * k + 1) θ₂) := by
  rw [polar_odd_power_sum_single, polar_odd_power_sum_single]
  ring

/-! ### Newton power-sum identities for zero-sum triples in commutative rings -/

private lemma zeroSum_pow_two {R : Type*} [CommRing R] {x y z : R} (h : x + y + z = 0) :
    x ^ 2 + y ^ 2 + z ^ 2 = -2 * (x * y + x * z + y * z) := by
  have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  subst hz; ring

private lemma zeroSum_pow_three {R : Type*} [CommRing R] {x y z : R} (h : x + y + z = 0) :
    x ^ 3 + y ^ 3 + z ^ 3 = 3 * (x * y * z) := by
  have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  subst hz; ring

private lemma zeroSum_pow_five {R : Type*} [CommRing R] {x y z : R} (h : x + y + z = 0) :
    x ^ 5 + y ^ 5 + z ^ 5 = -5 * (x * y + x * z + y * z) * (x * y * z) := by
  have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  subst hz; ring

private lemma zeroSum_pow_seven {R : Type*} [CommRing R] {x y z : R} (h : x + y + z = 0) :
    x ^ 7 + y ^ 7 + z ^ 7 = 7 * (x * y + x * z + y * z) ^ 2 * (x * y * z) := by
  have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  subst hz; ring

private lemma zeroSum_pow_six {R : Type*} [CommRing R] {x y z : R} (h : x + y + z = 0) :
    x ^ 6 + y ^ 6 + z ^ 6 =
      -2 * (x * y + x * z + y * z) ^ 3 + 3 * (x * y * z) ^ 2 := by
  have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  subst hz; ring

private lemma zeroSum_pow_eight {R : Type*} [CommRing R] {x y z : R} (h : x + y + z = 0) :
    x ^ 8 + y ^ 8 + z ^ 8 =
      2 * (x * y + x * z + y * z) ^ 4 - 8 * (x * y + x * z + y * z) * (x * y * z) ^ 2 := by
  have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  subst hz; ring

private lemma zeroSum_pow_ten {R : Type*} [CommRing R] {x y z : R} (h : x + y + z = 0) :
    x ^ 10 + y ^ 10 + z ^ 10 =
      -2 * (x * y + x * z + y * z) ^ 5 +
        15 * (x * y + x * z + y * z) ^ 2 * (x * y * z) ^ 2 := by
  have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  subst hz; ring

private lemma param_even_pow_sub_eq {R : Type*} [CommRing R] (a b c d : R) {n : ℕ}
    (hn : Even n) :
    (a + b + c) ^ n + (b + c + d) ^ n - (c + d + a) ^ n - (d + a + b) ^ n +
        (a - d) ^ n - (b - c) ^ n =
      ((b + c + d) ^ n + (-a - b - c) ^ n + (a - d) ^ n) -
        ((a + c + d) ^ n + (-a - b - d) ^ n + (b - c) ^ n) := by
  have h1 : a + b + c = -(-a - b - c) := by ring
  have h2 : c + d + a = a + c + d := by ring
  have h3 : d + a + b = -(-a - b - d) := by ring
  rw [h1, h2, h3, hn.neg_pow, hn.neg_pow]
  ring

private lemma param_odd_pow_sub_eq {R : Type*} [CommRing R] (a b c d : R) {n : ℕ}
    (hn : Odd n) :
    (b + c + d) ^ n - (a + b + c) ^ n - (a + c + d) ^ n + (a + b + d) ^ n +
        (a - d) ^ n - (b - c) ^ n =
      ((b + c + d) ^ n + (-a - b - c) ^ n + (a - d) ^ n) -
        ((a + c + d) ^ n + (-a - b - d) ^ n + (b - c) ^ n) := by
  have h1 : a + b + c = -(-a - b - c) := by ring
  have h2 : a + b + d = -(-a - b - d) := by ring
  rw [h1, h2, hn.neg_pow, hn.neg_pow]
  ring

/-! ### Ramanujan's Entry 45 identity -/

/-- Ramanujan's Entry 45 identity over `ℝ` for `a * d = b * c`, proved via common-radius polar
parameterization and trigonometric linearization of `f_6`, `f_8`, and `f_{10}`. -/
theorem ramanujan_entry45_real {a b c d : ℝ} (h : a * d = b * c) :
    64 * ((a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
        (a - d) ^ 6 - (b - c) ^ 6) *
      ((a + b + c) ^ 10 + (b + c + d) ^ 10 - (c + d + a) ^ 10 - (d + a + b) ^ 10 +
        (a - d) ^ 10 - (b - c) ^ 10) =
    45 * ((a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
        (a - d) ^ 8 - (b - c) ^ 8) ^ 2 := by
  obtain ⟨ρ, _, θ₁, θ₂, ⟨hx₁, hy₁, hz₁⟩, ⟨hx₂, hy₂, hz₂⟩⟩ :=
    exists_common_polar_pair_param h
  have habc : a + b + c = -(-a - b - c) := by ring
  have hcda : c + d + a = a + c + d := by ring
  have hdab : d + a + b = -(-a - b - d) := by ring
  have hs6 :
      (a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
          (a - d) ^ 6 - (b - c) ^ 6 =
        ρ ^ 6 * (trigPowerSum 6 θ₁ - trigPowerSum 6 θ₂) := by
    rw [habc, hcda, hdab, hx₁, hy₁, hz₁, hx₂, hy₂, hz₂]
    exact polar_even_power_sum_sub ρ θ₁ θ₂ 3
  have hs8 :
      (a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
          (a - d) ^ 8 - (b - c) ^ 8 =
        ρ ^ 8 * (trigPowerSum 8 θ₁ - trigPowerSum 8 θ₂) := by
    rw [habc, hcda, hdab, hx₁, hy₁, hz₁, hx₂, hy₂, hz₂]
    exact polar_even_power_sum_sub ρ θ₁ θ₂ 4
  have hs10 :
      (a + b + c) ^ 10 + (b + c + d) ^ 10 - (c + d + a) ^ 10 - (d + a + b) ^ 10 +
          (a - d) ^ 10 - (b - c) ^ 10 =
        ρ ^ 10 * (trigPowerSum 10 θ₁ - trigPowerSum 10 θ₂) := by
    rw [habc, hcda, hdab, hx₁, hy₁, hz₁, hx₂, hy₂, hz₂]
    exact polar_even_power_sum_sub ρ θ₁ θ₂ 5
  rw [hs6, hs8, hs10]
  calc
    64 * (ρ ^ 6 * (trigPowerSum 6 θ₁ - trigPowerSum 6 θ₂)) *
        (ρ ^ 10 * (trigPowerSum 10 θ₁ - trigPowerSum 10 θ₂)) =
      64 * ρ ^ 16 *
        ((trigPowerSum 6 θ₁ - trigPowerSum 6 θ₂) * (trigPowerSum 10 θ₁ - trigPowerSum 10 θ₂)) := by
      ring
    _ = 64 * ρ ^ 16 * (405 / 16384 * (Real.cos (6 * θ₁) - Real.cos (6 * θ₂)) ^ 2) := by
      rw [trigPowerSum_diff_six_mul_ten]
    _ = 45 * ρ ^ 16 * (9 / 256 * (Real.cos (6 * θ₁) - Real.cos (6 * θ₂)) ^ 2) := by ring
    _ = 45 * ρ ^ 16 * (trigPowerSum 8 θ₁ - trigPowerSum 8 θ₂) ^ 2 := by
      rw [trigPowerSum_diff_eight_sq]
    _ = 45 * (ρ ^ 8 * (trigPowerSum 8 θ₁ - trigPowerSum 8 θ₂)) ^ 2 := by ring

/-- Ramanujan's Entry 45 identity over any commutative ring `R` for elements `a, b, c, d : R`
satisfying `a * d = b * c`. -/
theorem ramanujan_entry45 {R : Type*} [CommRing R] {a b c d : R} (h : a * d = b * c) :
    64 * ((a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
        (a - d) ^ 6 - (b - c) ^ 6) *
      ((a + b + c) ^ 10 + (b + c + d) ^ 10 - (c + d + a) ^ 10 - (d + a + b) ^ 10 +
        (a - d) ^ 10 - (b - c) ^ 10) =
    45 * ((a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
        (a - d) ^ 8 - (b - c) ^ 8) ^ 2 := by
  have hz1 := param₁_sum_eq_zero a b c d
  have hz2 := param₂_sum_eq_zero a b c d
  have he2 := param_pairSum_eq h
  rw [param_even_pow_sub_eq a b c d (by decide : Even 6),
    param_even_pow_sub_eq a b c d (by decide : Even 8),
    param_even_pow_sub_eq a b c d (by decide : Even 10),
    zeroSum_pow_six hz1, zeroSum_pow_six hz2, zeroSum_pow_eight hz1,
    zeroSum_pow_eight hz2, zeroSum_pow_ten hz1, zeroSum_pow_ten hz2, he2]
  generalize (a + c + d) * (-a - b - d) + (a + c + d) * (b - c) +
    (-a - b - d) * (b - c) = E
  generalize (b + c + d) * (-a - b - c) * (a - d) = P₁
  generalize (a + c + d) * (-a - b - d) * (b - c) = P₂
  ring

/-! ### Odd-degree generalizations (degrees 3, 5, 7) -/

/-- Three-term odd-degree identity over `ℝ` holding unconditionally without `a * d = b * c`,
proved via polar parameterization of `(b + c + d, -a - b - c, a - d)` and the evaluations of
`f_3`, `f_5`, and `f_7`. -/
theorem ramanujan_odd_three_term_real (a b c d : ℝ) :
    25 * ((b + c + d) ^ 3 - (a + b + c) ^ 3 + (a - d) ^ 3) *
        ((b + c + d) ^ 7 - (a + b + c) ^ 7 + (a - d) ^ 7) =
      21 * ((b + c + d) ^ 5 - (a + b + c) ^ 5 + (a - d) ^ 5) ^ 2 := by
  obtain ⟨ρ, _, θ, hx, hy, hz⟩ := polar_rep_of_sum_eq_zero (param₁_sum_eq_zero a b c d)
  have hneg3 : -(a + b + c) ^ 3 = (-a - b - c) ^ 3 := by ring
  have hneg5 : -(a + b + c) ^ 5 = (-a - b - c) ^ 5 := by ring
  have hneg7 : -(a + b + c) ^ 7 = (-a - b - c) ^ 7 := by ring
  have hs3 : (b + c + d) ^ 3 - (a + b + c) ^ 3 + (a - d) ^ 3 = ρ ^ 3 * trigPowerSum 3 θ := by
    calc
      (b + c + d) ^ 3 - (a + b + c) ^ 3 + (a - d) ^ 3 =
          (b + c + d) ^ 3 + (-a - b - c) ^ 3 + (a - d) ^ 3 := by rw [← hneg3]; ring
      _ = ρ ^ 3 * trigPowerSum 3 θ := by
          rw [hx, hy, hz]; exact polar_odd_power_sum_single ρ θ 1
  have hs5 : (b + c + d) ^ 5 - (a + b + c) ^ 5 + (a - d) ^ 5 = ρ ^ 5 * trigPowerSum 5 θ := by
    calc
      (b + c + d) ^ 5 - (a + b + c) ^ 5 + (a - d) ^ 5 =
          (b + c + d) ^ 5 + (-a - b - c) ^ 5 + (a - d) ^ 5 := by rw [← hneg5]; ring
      _ = ρ ^ 5 * trigPowerSum 5 θ := by
          rw [hx, hy, hz]; exact polar_odd_power_sum_single ρ θ 2
  have hs7 : (b + c + d) ^ 7 - (a + b + c) ^ 7 + (a - d) ^ 7 = ρ ^ 7 * trigPowerSum 7 θ := by
    calc
      (b + c + d) ^ 7 - (a + b + c) ^ 7 + (a - d) ^ 7 =
          (b + c + d) ^ 7 + (-a - b - c) ^ 7 + (a - d) ^ 7 := by rw [← hneg7]; ring
      _ = ρ ^ 7 * trigPowerSum 7 θ := by
          rw [hx, hy, hz]; exact polar_odd_power_sum_single ρ θ 3
  rw [hs3, hs5, hs7, trigPowerSum_three, trigPowerSum_five, trigPowerSum_seven]
  ring

/-- Three-term odd-degree identity over any commutative ring `R`, holding unconditionally without
`a * d = b * c`. -/
theorem ramanujan_odd_three_term {R : Type*} [CommRing R] (a b c d : R) :
    25 * ((b + c + d) ^ 3 - (a + b + c) ^ 3 + (a - d) ^ 3) *
        ((b + c + d) ^ 7 - (a + b + c) ^ 7 + (a - d) ^ 7) =
      21 * ((b + c + d) ^ 5 - (a + b + c) ^ 5 + (a - d) ^ 5) ^ 2 := by
  have hz1 := param₁_sum_eq_zero a b c d
  have hrew : ∀ {n : ℕ}, Odd n →
      (b + c + d) ^ n - (a + b + c) ^ n + (a - d) ^ n =
        (b + c + d) ^ n + (-a - b - c) ^ n + (a - d) ^ n := by
    intro n hn
    have h1 : a + b + c = -(-a - b - c) := by ring
    rw [h1, hn.neg_pow]
    ring
  rw [hrew (by decide : Odd 3), hrew (by decide : Odd 5), hrew (by decide : Odd 7),
    zeroSum_pow_three hz1, zeroSum_pow_five hz1, zeroSum_pow_seven hz1]
  generalize (b + c + d) * (-a - b - c) + (b + c + d) * (a - d) +
    (-a - b - c) * (a - d) = E
  generalize (b + c + d) * (-a - b - c) * (a - d) = P
  ring

/-- Simplified three-variable odd-degree identity obtained by replacing `b + c` by `b`. -/
theorem ramanujan_odd_three_term_simplified {R : Type*} [CommRing R] (a b d : R) :
    25 * ((b + d) ^ 3 - (a + b) ^ 3 + (a - d) ^ 3) *
        ((b + d) ^ 7 - (a + b) ^ 7 + (a - d) ^ 7) =
      21 * ((b + d) ^ 5 - (a + b) ^ 5 + (a - d) ^ 5) ^ 2 := by
  simpa using ramanujan_odd_three_term a b 0 d

/-- Six-term odd-degree generalization over `ℝ` assuming `a * d - b * c = 0`, proved via
common-radius polar parameterization and the differences `f_n(θ₁) - f_n(θ₂)` for
`n ∈ {3, 5, 7}`. -/
theorem ramanujan_odd_six_term_real {a b c d : ℝ} (h : a * d - b * c = 0) :
    25 * ((b + c + d) ^ 3 - (a + b + c) ^ 3 - (a + c + d) ^ 3 + (a + b + d) ^ 3 +
        (a - d) ^ 3 - (b - c) ^ 3) *
      ((b + c + d) ^ 7 - (a + b + c) ^ 7 - (a + c + d) ^ 7 + (a + b + d) ^ 7 +
        (a - d) ^ 7 - (b - c) ^ 7) =
    21 * ((b + c + d) ^ 5 - (a + b + c) ^ 5 - (a + c + d) ^ 5 + (a + b + d) ^ 5 +
        (a - d) ^ 5 - (b - c) ^ 5) ^ 2 := by
  obtain ⟨ρ, _, θ₁, θ₂, ⟨hx₁, hy₁, hz₁⟩, ⟨hx₂, hy₂, hz₂⟩⟩ :=
    exists_common_polar_pair_param (sub_eq_zero.mp h)
  have hs3 :
      (b + c + d) ^ 3 - (a + b + c) ^ 3 - (a + c + d) ^ 3 + (a + b + d) ^ 3 +
          (a - d) ^ 3 - (b - c) ^ 3 =
        ρ ^ 3 * (trigPowerSum 3 θ₁ - trigPowerSum 3 θ₂) := by
    calc
      (b + c + d) ^ 3 - (a + b + c) ^ 3 - (a + c + d) ^ 3 + (a + b + d) ^ 3 +
          (a - d) ^ 3 - (b - c) ^ 3 =
        ((b + c + d) ^ 3 + (-a - b - c) ^ 3 + (a - d) ^ 3) -
          ((a + c + d) ^ 3 + (-a - b - d) ^ 3 + (b - c) ^ 3) := by ring
      _ = ρ ^ 3 * (trigPowerSum 3 θ₁ - trigPowerSum 3 θ₂) := by
          rw [hx₁, hy₁, hz₁, hx₂, hy₂, hz₂]; exact polar_odd_power_sum_sub ρ θ₁ θ₂ 1
  have hs5 :
      (b + c + d) ^ 5 - (a + b + c) ^ 5 - (a + c + d) ^ 5 + (a + b + d) ^ 5 +
          (a - d) ^ 5 - (b - c) ^ 5 =
        ρ ^ 5 * (trigPowerSum 5 θ₁ - trigPowerSum 5 θ₂) := by
    calc
      (b + c + d) ^ 5 - (a + b + c) ^ 5 - (a + c + d) ^ 5 + (a + b + d) ^ 5 +
          (a - d) ^ 5 - (b - c) ^ 5 =
        ((b + c + d) ^ 5 + (-a - b - c) ^ 5 + (a - d) ^ 5) -
          ((a + c + d) ^ 5 + (-a - b - d) ^ 5 + (b - c) ^ 5) := by ring
      _ = ρ ^ 5 * (trigPowerSum 5 θ₁ - trigPowerSum 5 θ₂) := by
          rw [hx₁, hy₁, hz₁, hx₂, hy₂, hz₂]; exact polar_odd_power_sum_sub ρ θ₁ θ₂ 2
  have hs7 :
      (b + c + d) ^ 7 - (a + b + c) ^ 7 - (a + c + d) ^ 7 + (a + b + d) ^ 7 +
          (a - d) ^ 7 - (b - c) ^ 7 =
        ρ ^ 7 * (trigPowerSum 7 θ₁ - trigPowerSum 7 θ₂) := by
    calc
      (b + c + d) ^ 7 - (a + b + c) ^ 7 - (a + c + d) ^ 7 + (a + b + d) ^ 7 +
          (a - d) ^ 7 - (b - c) ^ 7 =
        ((b + c + d) ^ 7 + (-a - b - c) ^ 7 + (a - d) ^ 7) -
          ((a + c + d) ^ 7 + (-a - b - d) ^ 7 + (b - c) ^ 7) := by ring
      _ = ρ ^ 7 * (trigPowerSum 7 θ₁ - trigPowerSum 7 θ₂) := by
          rw [hx₁, hy₁, hz₁, hx₂, hy₂, hz₂]; exact polar_odd_power_sum_sub ρ θ₁ θ₂ 3
  rw [hs3, hs5, hs7, trigPowerSum_diff_three, trigPowerSum_diff_five, trigPowerSum_diff_seven]
  ring

/-- Six-term odd-degree generalization over any commutative ring `R` assuming
`a * d - b * c = 0`. -/
theorem ramanujan_odd_six_term {R : Type*} [CommRing R] {a b c d : R} (h : a * d - b * c = 0) :
    25 * ((b + c + d) ^ 3 - (a + b + c) ^ 3 - (a + c + d) ^ 3 + (a + b + d) ^ 3 +
        (a - d) ^ 3 - (b - c) ^ 3) *
      ((b + c + d) ^ 7 - (a + b + c) ^ 7 - (a + c + d) ^ 7 + (a + b + d) ^ 7 +
        (a - d) ^ 7 - (b - c) ^ 7) =
    21 * ((b + c + d) ^ 5 - (a + b + c) ^ 5 - (a + c + d) ^ 5 + (a + b + d) ^ 5 +
        (a - d) ^ 5 - (b - c) ^ 5) ^ 2 := by
  have hz1 := param₁_sum_eq_zero a b c d
  have hz2 := param₂_sum_eq_zero a b c d
  have he2 := param_pairSum_eq (sub_eq_zero.mp h)
  rw [param_odd_pow_sub_eq a b c d (by decide : Odd 3),
    param_odd_pow_sub_eq a b c d (by decide : Odd 5),
    param_odd_pow_sub_eq a b c d (by decide : Odd 7),
    zeroSum_pow_three hz1, zeroSum_pow_three hz2, zeroSum_pow_five hz1,
    zeroSum_pow_five hz2, zeroSum_pow_seven hz1, zeroSum_pow_seven hz2, he2]
  generalize (a + c + d) * (-a - b - d) + (a + c + d) * (b - c) +
    (-a - b - d) * (b - c) = E
  generalize (b + c + d) * (-a - b - c) * (a - d) = P₁
  generalize (a + c + d) * (-a - b - d) * (b - c) = P₂
  ring

/-! ### Degree-6 to degree-8 relations -/

/-- Prefactor identity linking `4 * ((a+b+c)^2 + (b+c+d)^2 + (a-d)^2)` and
`8 * (a^2 + ab + b^2) * (a^2 + ac + c^2)` when `a * d = b * c`. -/
theorem ramanujan_degree_eight_prefactor_eq {R : Type*} [CommRing R] {a b c d : R}
    (h : a * d = b * c) :
    a ^ 2 * ((a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2) =
      2 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) := by
  calc
    a ^ 2 * ((a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2) =
        (a ^ 2 + a * b + a * c) ^ 2 + (a * b + a * c + a * d) ^ 2 + (a ^ 2 - a * d) ^ 2 := by
      ring
    _ = (a ^ 2 + a * b + a * c) ^ 2 + (a * b + a * c + b * c) ^ 2 + (a ^ 2 - b * c) ^ 2 := by
      rw [h]
    _ = 2 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) := by ring

/-- Asymmetric degree-6 to degree-8 identity over `ℝ` for `a * d = b * c`, proved via the
common polar radius `ρ` (`(a+b+c)^2 + (b+c+d)^2 + (a-d)^2 = (3/2) ρ^2`) and the ratio
`f_8(θ₁) - f_8(θ₂) = 2 (f_6(θ₁) - f_6(θ₂))`. -/
theorem ramanujan_degree_eight_from_six_real {a b c d : ℝ} (h : a * d = b * c) :
    4 * ((a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2) *
        ((a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
          (a - d) ^ 6 - (b - c) ^ 6) =
      3 * ((a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
        (a - d) ^ 8 - (b - c) ^ 8) := by
  obtain ⟨ρ, _, θ₁, θ₂, ⟨hx₁, hy₁, hz₁⟩, ⟨hx₂, hy₂, hz₂⟩⟩ :=
    exists_common_polar_pair_param h
  have habc : a + b + c = -(-a - b - c) := by ring
  have hcda : c + d + a = a + c + d := by ring
  have hdab : d + a + b = -(-a - b - d) := by ring
  have hsq :
      (a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2 = 3 / 2 * ρ ^ 2 := by
    calc
      (a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2 =
          (b + c + d) ^ 2 + (-a - b - c) ^ 2 + (a - d) ^ 2 := by ring
      _ = 3 / 2 * ρ ^ 2 := by
          rw [hx₁, hy₁, hz₁]; exact sum_sq_polar_triple ρ θ₁
  have hs6 :
      (a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
          (a - d) ^ 6 - (b - c) ^ 6 =
        ρ ^ 6 * (trigPowerSum 6 θ₁ - trigPowerSum 6 θ₂) := by
    rw [habc, hcda, hdab, hx₁, hy₁, hz₁, hx₂, hy₂, hz₂]
    exact polar_even_power_sum_sub ρ θ₁ θ₂ 3
  have hs8 :
      (a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
          (a - d) ^ 8 - (b - c) ^ 8 =
        ρ ^ 8 * (trigPowerSum 8 θ₁ - trigPowerSum 8 θ₂) := by
    rw [habc, hcda, hdab, hx₁, hy₁, hz₁, hx₂, hy₂, hz₂]
    exact polar_even_power_sum_sub ρ θ₁ θ₂ 4
  rw [hsq, hs6, hs8, trigPowerSum_six, trigPowerSum_six, trigPowerSum_eight, trigPowerSum_eight]
  ring

/-- Asymmetric degree-6 to degree-8 identity over any commutative ring `R` for `a * d = b * c`. -/
theorem ramanujan_degree_eight_from_six {R : Type*} [CommRing R] {a b c d : R}
    (h : a * d = b * c) :
    4 * ((a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2) *
        ((a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
          (a - d) ^ 6 - (b - c) ^ 6) =
      3 * ((a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
        (a - d) ^ 8 - (b - c) ^ 8) := by
  have hz1 := param₁_sum_eq_zero a b c d
  have hz2 := param₂_sum_eq_zero a b c d
  have he2 := param_pairSum_eq h
  have hs2 :
      (a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2 =
        (b + c + d) ^ 2 + (-a - b - c) ^ 2 + (a - d) ^ 2 := by ring
  rw [hs2, param_even_pow_sub_eq a b c d (by decide : Even 6),
    param_even_pow_sub_eq a b c d (by decide : Even 8),
    zeroSum_pow_two hz1, zeroSum_pow_six hz1, zeroSum_pow_six hz2,
    zeroSum_pow_eight hz1, zeroSum_pow_eight hz2, he2]
  generalize (a + c + d) * (-a - b - d) + (a + c + d) * (b - c) +
    (-a - b - d) * (b - c) = E
  generalize (b + c + d) * (-a - b - c) * (a - d) = P₁
  generalize (a + c + d) * (-a - b - d) * (b - c) = P₂
  ring

/-- Factored form of the degree-6 to degree-8 identity over any commutative ring `R` for
`a * d = b * c`. -/
theorem ramanujan_degree_eight_from_six_factored {R : Type*} [CommRing R] {a b c d : R}
    (h : a * d = b * c) :
    8 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) *
        ((a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
          (a - d) ^ 6 - (b - c) ^ 6) =
      3 * a ^ 2 * ((a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
        (a - d) ^ 8 - (b - c) ^ 8) := by
  have h1 := ramanujan_degree_eight_prefactor_eq h
  have h2 := ramanujan_degree_eight_from_six h
  generalize (a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2 = S₂ at h1 h2 ⊢
  generalize (a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
    (a - d) ^ 6 - (b - c) ^ 6 = S₆ at h2 ⊢
  generalize (a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
    (a - d) ^ 8 - (b - c) ^ 8 = S₈ at h2 ⊢
  calc
    8 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) * S₆ =
      4 * (2 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2)) * S₆ := by ring
    _ = 4 * (a ^ 2 * S₂) * S₆ := by rw [← h1]
    _ = a ^ 2 * (4 * S₂ * S₆) := by ring
    _ = a ^ 2 * (3 * S₈) := by rw [h2]
    _ = 3 * a ^ 2 * S₈ := by ring

/-- Equivalence between the factored and unfactored degree-6 to degree-8 relations in an
integral domain when `a * d = b * c` and `a ≠ 0`. -/
theorem ramanujan_degree_eight_from_six_iff {R : Type*} [CommRing R] [IsDomain R] {a b c d : R}
    (h : a * d = b * c) (ha : a ≠ 0) :
    8 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) *
        ((a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
          (a - d) ^ 6 - (b - c) ^ 6) =
      3 * a ^ 2 * ((a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
        (a - d) ^ 8 - (b - c) ^ 8) ↔
    4 * ((a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2) *
        ((a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
          (a - d) ^ 6 - (b - c) ^ 6) =
      3 * ((a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
        (a - d) ^ 8 - (b - c) ^ 8) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h1 := ramanujan_degree_eight_prefactor_eq h
  generalize (a + b + c) ^ 2 + (b + c + d) ^ 2 + (a - d) ^ 2 = S₂ at h1 ⊢
  generalize (a + b + c) ^ 6 + (b + c + d) ^ 6 - (c + d + a) ^ 6 - (d + a + b) ^ 6 +
    (a - d) ^ 6 - (b - c) ^ 6 = S₆
  generalize (a + b + c) ^ 8 + (b + c + d) ^ 8 - (c + d + a) ^ 8 - (d + a + b) ^ 8 +
    (a - d) ^ 8 - (b - c) ^ 8 = S₈
  have hpref :
      8 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) * S₆ =
        a ^ 2 * (4 * S₂ * S₆) := by
    calc
      8 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) * S₆ =
        4 * (2 * (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2)) * S₆ := by ring
      _ = 4 * (a ^ 2 * S₂) * S₆ := by rw [← h1]
      _ = a ^ 2 * (4 * S₂ * S₆) := by ring
  rw [hpref, show 3 * a ^ 2 * S₈ = a ^ 2 * (3 * S₈) by ring]
  exact mul_right_inj' ha2

/-! ### Non-degenerate concrete witnesses -/

/-- Non-degenerate rational witness `(a, b, c, d) = (1, 2, 3, 6)` satisfying `a * d = b * c`,
Ramanujan's Entry 45 identity, and non-vanishing of all three power-sum brackets. -/
theorem ramanujan_entry45_example :
    (1 : ℚ) * 6 = 2 * 3 ∧
      ((1 + 2 + 3 : ℚ) ^ 8 + (2 + 3 + 6) ^ 8 - (3 + 6 + 1) ^ 8 - (6 + 1 + 2) ^ 8 +
        (1 - 6) ^ 8 - (2 - 3) ^ 8) ≠ 0 ∧
      64 * ((1 + 2 + 3 : ℚ) ^ 6 + (2 + 3 + 6) ^ 6 - (3 + 6 + 1) ^ 6 - (6 + 1 + 2) ^ 6 +
          (1 - 6) ^ 6 - (2 - 3) ^ 6) *
        ((1 + 2 + 3 : ℚ) ^ 10 + (2 + 3 + 6) ^ 10 - (3 + 6 + 1) ^ 10 - (6 + 1 + 2) ^ 10 +
          (1 - 6) ^ 10 - (2 - 3) ^ 10) =
      45 * ((1 + 2 + 3 : ℚ) ^ 8 + (2 + 3 + 6) ^ 8 - (3 + 6 + 1) ^ 8 - (6 + 1 + 2) ^ 8 +
          (1 - 6) ^ 8 - (2 - 3) ^ 8) ^ 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact ramanujan_entry45 (by norm_num : (1 : ℚ) * 6 = 2 * 3)

/-- Non-degenerate rational witness `(a, b, c, d) = (1, 2, 3, 6)` for the six-term odd-degree
identity with non-vanishing fifth-power sum. -/
theorem ramanujan_odd_six_term_example :
    ((2 + 3 + 6 : ℚ) ^ 5 - (1 + 2 + 3) ^ 5 - (1 + 3 + 6) ^ 5 + (1 + 2 + 6) ^ 5 +
        (1 - 6) ^ 5 - (2 - 3) ^ 5) ≠ 0 ∧
      25 * ((2 + 3 + 6 : ℚ) ^ 3 - (1 + 2 + 3) ^ 3 - (1 + 3 + 6) ^ 3 + (1 + 2 + 6) ^ 3 +
          (1 - 6) ^ 3 - (2 - 3) ^ 3) *
        ((2 + 3 + 6 : ℚ) ^ 7 - (1 + 2 + 3) ^ 7 - (1 + 3 + 6) ^ 7 + (1 + 2 + 6) ^ 7 +
          (1 - 6) ^ 7 - (2 - 3) ^ 7) =
      21 * ((2 + 3 + 6 : ℚ) ^ 5 - (1 + 2 + 3) ^ 5 - (1 + 3 + 6) ^ 5 + (1 + 2 + 6) ^ 5 +
          (1 - 6) ^ 5 - (2 - 3) ^ 5) ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  exact ramanujan_odd_six_term (by norm_num : (1 : ℚ) * 6 - 2 * 3 = 0)

/-- Non-degenerate rational witness `(a, b, c, d) = (1, 2, 3, 6)` satisfying `a * d = b * c`,
`a ≠ 0`, non-vanishing sixth-power sum, and the factored degree-6 to degree-8 identity. -/
theorem ramanujan_degree_eight_example :
    (1 : ℚ) * 6 = 2 * 3 ∧
      (1 : ℚ) ≠ 0 ∧
      ((1 + 2 + 3 : ℚ) ^ 6 + (2 + 3 + 6) ^ 6 - (3 + 6 + 1) ^ 6 - (6 + 1 + 2) ^ 6 +
        (1 - 6) ^ 6 - (2 - 3) ^ 6) ≠ 0 ∧
      8 * ((1 : ℚ) ^ 2 + 1 * 2 + 2 ^ 2) * ((1 : ℚ) ^ 2 + 1 * 3 + 3 ^ 2) *
          ((1 + 2 + 3 : ℚ) ^ 6 + (2 + 3 + 6) ^ 6 - (3 + 6 + 1) ^ 6 - (6 + 1 + 2) ^ 6 +
            (1 - 6) ^ 6 - (2 - 3) ^ 6) =
        3 * (1 : ℚ) ^ 2 * ((1 + 2 + 3 : ℚ) ^ 8 + (2 + 3 + 6) ^ 8 - (3 + 6 + 1) ^ 8 -
          (6 + 1 + 2) ^ 8 + (1 - 6) ^ 8 - (2 - 3) ^ 8) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  exact ramanujan_degree_eight_from_six_factored (by norm_num : (1 : ℚ) * 6 = 2 * 3)

end Papers.arxiv_2603_07793
