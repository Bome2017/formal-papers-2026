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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Polar Parameterization of Zero-Sum Triples

This module formalizes the polar coordinate parameterization of zero-sum real triples and
Ramanujan's algebraic parameterization from C. Vignat's *A trigonometric approach to an identity
by Ramanujan* (`arXiv:2603.07793`).

## Main declarations

- `cos_add_cos_sub_two_pi_div_three_add_cos_add_two_pi_div_three`: vanishing sum of three cosines
  shifted by `0`, `-2π/3`, and `+2π/3`.
- `sum_sq_polar_triple` and `pairSum_polar_triple`: norm-squared and pairwise-product invariants
  of a polar triple `(ρ cos θ, ρ cos (θ - 2π/3), ρ cos (θ + 2π/3))`.
- `polar_rep_of_sum_eq_zero`: explicit polar representation of any real triple `(x, y, z)` with
  `x + y + z = 0`, following the complex-argument construction `X = x + y/2`, `Y = (√3 / 2) y`.
- `polar_rep_radius_sq_eq` and `polar_rep_radius_eq_of_pairSum_eq`: radius recovery and uniqueness
  from the elementary symmetric sum `x y + x z + y z`.
- `exists_polar_pair_of_sum_eq_zero` and `exists_common_polar_pair_of_pairSum_eq`: simultaneous
  polar parameterization of two zero-sum triples sharing equal pairwise-product sums.
- `param₁_sum_eq_zero`, `param₂_sum_eq_zero`, `param_pairSum_sub`, `param_pairSum_eq`,
  `param_sum_sq_sub`, `param_sum_sq_eq`, `exists_common_polar_pair_param`, and
  `polar_param_example`: algebraic identities, common-radius polar parameterization for
  Ramanujan's four-variable parameterization under `a * d = b * c`, and a non-degenerate witness.

## Source correspondence

- `main_arxiv.tex`:
  - Section 2, Lemma 1: `exists_polar_pair_of_sum_eq_zero` and
    `exists_common_polar_pair_of_pairSum_eq`.
  - Section 2, parameterization: `param₁_sum_eq_zero`,
    `param₂_sum_eq_zero`, `param_pairSum_sub`, `param_pairSum_eq`, `param_sum_sq_sub`,
    `param_sum_sq_eq`, and `exists_common_polar_pair_param`.
  - Section 4.1 (Proof of Lemma 1): `polar_rep_of_sum_eq_zero`, `polar_rep_radius_sq_eq`, and
    `polar_rep_radius_eq_of_pairSum_eq`.
-/

public section

namespace Papers.arxiv_2603_07793

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The sum of cosines at angles `θ`, `θ - 2π / 3`, and `θ + 2π / 3` vanishes for every
`θ : ℝ`. -/
theorem cos_add_cos_sub_two_pi_div_three_add_cos_add_two_pi_div_three (θ : ℝ) :
    Real.cos θ + Real.cos (θ - 2 * Real.pi / 3) + Real.cos (θ + 2 * Real.pi / 3) = 0 := by
  rw [Real.cos_sub, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

/-- The sum of squares of a polar triple `(ρ cos θ, ρ cos (θ - 2π / 3), ρ cos (θ + 2π / 3))`
equals `(3 / 2) * ρ ^ 2`. -/
theorem sum_sq_polar_triple (ρ θ : ℝ) :
    (ρ * Real.cos θ) ^ 2 + (ρ * Real.cos (θ - 2 * Real.pi / 3)) ^ 2 +
      (ρ * Real.cos (θ + 2 * Real.pi / 3)) ^ 2 = 3 / 2 * ρ ^ 2 := by
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [Real.cos_sub, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
  calc
    (ρ * Real.cos θ) ^ 2 +
        (ρ * (Real.cos θ * -(1 / 2) + Real.sin θ * (√3 / 2))) ^ 2 +
        (ρ * (Real.cos θ * -(1 / 2) - Real.sin θ * (√3 / 2))) ^ 2
      = 3 / 2 * ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          1 / 2 * ρ ^ 2 * Real.sin θ ^ 2 * ((√3) ^ 2 - 3) := by ring
    _ = 3 / 2 * ρ ^ 2 := by rw [htrig, hsq]; ring

/-- The pairwise product sum `x * y + x * z + y * z` of a polar triple
`(ρ cos θ, ρ cos (θ - 2π / 3), ρ cos (θ + 2π / 3))` equals `-(3 / 4) * ρ ^ 2`. -/
theorem pairSum_polar_triple (ρ θ : ℝ) :
    let x := ρ * Real.cos θ
    let y := ρ * Real.cos (θ - 2 * Real.pi / 3)
    let z := ρ * Real.cos (θ + 2 * Real.pi / 3)
    x * y + x * z + y * z = -(3 / 4) * ρ ^ 2 := by
  intro x y z
  have hsum : x + y + z = 0 := by
    dsimp [x, y, z]
    rw [← mul_add, ← mul_add,
      cos_add_cos_sub_two_pi_div_three_add_cos_add_two_pi_div_three, mul_zero]
  have hsq : x ^ 2 + y ^ 2 + z ^ 2 = 3 / 2 * ρ ^ 2 := sum_sq_polar_triple ρ θ
  have hpoly : (x + y + z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * (x * y + x * z + y * z) := by
    ring
  rw [hsum, zero_pow (by norm_num), hsq] at hpoly
  linarith

/-- Any zero-sum real triple `(x, y, z)` admits a polar representation with nonnegative radius `ρ`
and angle `θ`, constructed from `r = √(x^2 + y^2 + z^2)`, `X = x + y / 2`, `Y = (√3 / 2) * y`,
`α = Complex.arg ⟨X, Y⟩`, `ρ = r * √(2 / 3)`, and `θ = α + π / 6`. -/
theorem polar_rep_of_sum_eq_zero {x y z : ℝ} (h : x + y + z = 0) :
    ∃ ρ ≥ 0, ∃ θ : ℝ,
      x = ρ * Real.cos θ ∧
      y = ρ * Real.cos (θ - 2 * Real.pi / 3) ∧
      z = ρ * Real.cos (θ + 2 * Real.pi / 3) := by
  let r : ℝ := √(x ^ 2 + y ^ 2 + z ^ 2)
  let X : ℝ := x + y / 2
  let Y : ℝ := √3 / 2 * y
  let w : ℂ := ⟨X, Y⟩
  let α : ℝ := Complex.arg w
  let ρ : ℝ := r * √(2 / 3)
  let θ : ℝ := α + Real.pi / 6
  have hρ : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hz_eq : z = -x - y := by linarith
  have hsqrt3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt23 : √(2 / 3 : ℝ) = √2 / √3 := Real.sqrt_div (by norm_num) 3
  have hw_sq : ‖w‖ ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  have hw_norm_sq : ‖w‖ ^ 2 = (r / √2) ^ 2 := by
    rw [hw_sq, div_pow, hr_sq, hsqrt2, hz_eq]
    dsimp [X, Y]
    calc
      (x + y / 2) ^ 2 + (√3 / 2 * y) ^ 2
        = x ^ 2 + x * y + y ^ 2 + 1 / 4 * y ^ 2 * ((√3) ^ 2 - 3) := by ring
      _ = (x ^ 2 + y ^ 2 + (-x - y) ^ 2) / 2 := by rw [hsqrt3]; ring
  have hw_norm : ‖w‖ = r / √2 :=
    (sq_eq_sq₀ (norm_nonneg w) (div_nonneg (Real.sqrt_nonneg _) hsqrt2_pos.le)).mp hw_norm_sq
  have hX : X = r / √2 * Real.cos α := by
    calc
      X = w.re := rfl
      _ = ‖w‖ * Real.cos α := (Complex.norm_mul_cos_arg w).symm
      _ = r / √2 * Real.cos α := by rw [hw_norm]
  have hY : Y = r / √2 * Real.sin α := by
    calc
      Y = w.im := rfl
      _ = ‖w‖ * Real.sin α := (Complex.norm_mul_sin_arg w).symm
      _ = r / √2 * Real.sin α := by rw [hw_norm]
  have h_scale : ρ * (√3 / 2) = r / √2 := by
    dsimp [ρ]
    rw [hsqrt23]
    field_simp [hsqrt3_pos.ne', hsqrt2_pos.ne']
    rw [hsqrt2]
  have hy_sin : y = ρ * Real.sin α := by
    have hmul : √3 / 2 * y = √3 / 2 * (ρ * Real.sin α) := by
      calc
        √3 / 2 * y = Y := rfl
        _ = r / √2 * Real.sin α := hY
        _ = (ρ * (√3 / 2)) * Real.sin α := by rw [h_scale]
        _ = √3 / 2 * (ρ * Real.sin α) := by ring
    exact mul_left_cancel₀ (by positivity) hmul
  have hy : y = ρ * Real.cos (θ - 2 * Real.pi / 3) := by
    have h_ang : θ - 2 * Real.pi / 3 = α - Real.pi / 2 := by dsimp [θ]; ring
    have h_cos : Real.cos (α - Real.pi / 2) = Real.sin α := by
      rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    rwa [h_ang, h_cos]
  have hx : x = ρ * Real.cos θ := by
    have h_cos : Real.cos θ = Real.cos α * (√3 / 2) - Real.sin α * (1 / 2) := by
      dsimp [θ]
      rw [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    calc
      x = X - y / 2 := by dsimp [X]; ring
      _ = r / √2 * Real.cos α - (ρ * Real.sin α) / 2 := by rw [hX, hy_sin]
      _ = (ρ * (√3 / 2)) * Real.cos α - (ρ * Real.sin α) / 2 := by rw [h_scale]
      _ = ρ * Real.cos θ := by rw [h_cos]; ring
  have hz : z = ρ * Real.cos (θ + 2 * Real.pi / 3) := by
    have hsum :
        ρ * Real.cos θ + ρ * Real.cos (θ - 2 * Real.pi / 3) +
          ρ * Real.cos (θ + 2 * Real.pi / 3) = 0 := by
      rw [← mul_add, ← mul_add,
        cos_add_cos_sub_two_pi_div_three_add_cos_add_two_pi_div_three, mul_zero]
    linarith
  exact ⟨ρ, hρ, θ, hx, hy, hz⟩

/-- Any triple `(x, y, z)` written in polar coordinates with radius `ρ` and angle `θ` has
sum of squares `(3 / 2) * ρ ^ 2` and pairwise product sum `-(3 / 4) * ρ ^ 2`. -/
theorem polar_rep_radius_sq_eq {x y z ρ θ : ℝ}
    (hx : x = ρ * Real.cos θ)
    (hy : y = ρ * Real.cos (θ - 2 * Real.pi / 3))
    (hz : z = ρ * Real.cos (θ + 2 * Real.pi / 3)) :
    x ^ 2 + y ^ 2 + z ^ 2 = 3 / 2 * ρ ^ 2 ∧
      x * y + x * z + y * z = -(3 / 4) * ρ ^ 2 := by
  subst hx hy hz
  exact ⟨sum_sq_polar_triple ρ θ, pairSum_polar_triple ρ θ⟩

/-- Two polar triples with nonnegative radii `ρ₁, ρ₂ ≥ 0` and equal pairwise product sums
have equal radii `ρ₁ = ρ₂`. -/
theorem polar_rep_radius_eq_of_pairSum_eq {x₁ y₁ z₁ x₂ y₂ z₂ ρ₁ ρ₂ θ₁ θ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hx₁ : x₁ = ρ₁ * Real.cos θ₁)
    (hy₁ : y₁ = ρ₁ * Real.cos (θ₁ - 2 * Real.pi / 3))
    (hz₁ : z₁ = ρ₁ * Real.cos (θ₁ + 2 * Real.pi / 3))
    (hx₂ : x₂ = ρ₂ * Real.cos θ₂)
    (hy₂ : y₂ = ρ₂ * Real.cos (θ₂ - 2 * Real.pi / 3))
    (hz₂ : z₂ = ρ₂ * Real.cos (θ₂ + 2 * Real.pi / 3))
    (hp : x₁ * y₁ + x₁ * z₁ + y₁ * z₁ = x₂ * y₂ + x₂ * z₂ + y₂ * z₂) :
    ρ₁ = ρ₂ := by
  have h1 := (polar_rep_radius_sq_eq hx₁ hy₁ hz₁).2
  have h2 := (polar_rep_radius_sq_eq hx₂ hy₂ hz₂).2
  have hsq : ρ₁ ^ 2 = ρ₂ ^ 2 := by linarith
  exact (sq_eq_sq₀ hρ₁ hρ₂).mp hsq

/-- Two zero-sum real triples `(x₁, y₁, z₁)` and `(x₂, y₂, z₂)` admit polar representations
with nonnegative radii `ρ₁, ρ₂` and angles `θ₁, θ₂`, and equality of their pairwise product
sums implies `ρ₁ = ρ₂`. -/
theorem exists_polar_pair_of_sum_eq_zero {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ + y₁ + z₁ = 0) (h₂ : x₂ + y₂ + z₂ = 0) :
    ∃ ρ₁ ≥ 0, ∃ ρ₂ ≥ 0, ∃ θ₁ θ₂ : ℝ,
      (x₁ = ρ₁ * Real.cos θ₁ ∧
        y₁ = ρ₁ * Real.cos (θ₁ - 2 * Real.pi / 3) ∧
        z₁ = ρ₁ * Real.cos (θ₁ + 2 * Real.pi / 3)) ∧
      (x₂ = ρ₂ * Real.cos θ₂ ∧
        y₂ = ρ₂ * Real.cos (θ₂ - 2 * Real.pi / 3) ∧
        z₂ = ρ₂ * Real.cos (θ₂ + 2 * Real.pi / 3)) ∧
      (x₁ * y₁ + x₁ * z₁ + y₁ * z₁ = x₂ * y₂ + x₂ * z₂ + y₂ * z₂ → ρ₁ = ρ₂) := by
  obtain ⟨ρ₁, hρ₁, θ₁, hx₁, hy₁, hz₁⟩ := polar_rep_of_sum_eq_zero h₁
  obtain ⟨ρ₂, hρ₂, θ₂, hx₂, hy₂, hz₂⟩ := polar_rep_of_sum_eq_zero h₂
  refine ⟨ρ₁, hρ₁, ρ₂, hρ₂, θ₁, θ₂, ⟨hx₁, hy₁, hz₁⟩, ⟨hx₂, hy₂, hz₂⟩, fun hp ↦ ?_⟩
  exact polar_rep_radius_eq_of_pairSum_eq hρ₁ hρ₂ hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ hp

/-- Two zero-sum real triples `(x₁, y₁, z₁)` and `(x₂, y₂, z₂)` with equal pairwise product
sums admit polar representations sharing a common nonnegative radius `ρ ≥ 0`. -/
theorem exists_common_polar_pair_of_pairSum_eq {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ + y₁ + z₁ = 0) (h₂ : x₂ + y₂ + z₂ = 0)
    (hp : x₁ * y₁ + x₁ * z₁ + y₁ * z₁ = x₂ * y₂ + x₂ * z₂ + y₂ * z₂) :
    ∃ ρ ≥ 0, ∃ θ₁ θ₂ : ℝ,
      (x₁ = ρ * Real.cos θ₁ ∧
        y₁ = ρ * Real.cos (θ₁ - 2 * Real.pi / 3) ∧
        z₁ = ρ * Real.cos (θ₁ + 2 * Real.pi / 3)) ∧
      (x₂ = ρ * Real.cos θ₂ ∧
        y₂ = ρ * Real.cos (θ₂ - 2 * Real.pi / 3) ∧
        z₂ = ρ * Real.cos (θ₂ + 2 * Real.pi / 3)) := by
  obtain ⟨ρ₁, hρ₁, ρ₂, _, θ₁, θ₂, hrep₁, hrep₂, heq⟩ :=
    exists_polar_pair_of_sum_eq_zero h₁ h₂
  obtain rfl : ρ₁ = ρ₂ := heq hp
  exact ⟨ρ₁, hρ₁, θ₁, θ₂, hrep₁, hrep₂⟩

/-- The first triple `(b + c + d, -a - b - c, a - d)` in Ramanujan's parameterization sums to
zero in any commutative additive group. -/
theorem param₁_sum_eq_zero {R : Type*} [AddCommGroup R] (a b c d : R) :
    (b + c + d) + (-a - b - c) + (a - d) = 0 := by
  abel

/-- The second triple `(a + c + d, -a - b - d, b - c)` in Ramanujan's parameterization sums to
zero in any commutative additive group. -/
theorem param₂_sum_eq_zero {R : Type*} [AddCommGroup R] (a b c d : R) :
    (a + c + d) + (-a - b - d) + (b - c) = 0 := by
  abel

/-- Difference of pairwise product sums of the two triples in Ramanujan's parameterization equals
`3 * (a * d - b * c)` in any commutative ring. -/
theorem param_pairSum_sub {R : Type*} [CommRing R] (a b c d : R) :
    ((b + c + d) * (-a - b - c) + (b + c + d) * (a - d) + (-a - b - c) * (a - d)) -
      ((a + c + d) * (-a - b - d) + (a + c + d) * (b - c) + (-a - b - d) * (b - c)) =
      3 * (a * d - b * c) := by
  ring

/-- When `a * d = b * c`, the two triples in Ramanujan's parameterization have equal pairwise
product sums. -/
theorem param_pairSum_eq {R : Type*} [CommRing R] {a b c d : R} (h : a * d = b * c) :
    (b + c + d) * (-a - b - c) + (b + c + d) * (a - d) + (-a - b - c) * (a - d) =
      (a + c + d) * (-a - b - d) + (a + c + d) * (b - c) + (-a - b - d) * (b - c) := by
  apply sub_eq_zero.mp
  rw [param_pairSum_sub, h, sub_self, mul_zero]

/-- Difference of sums of squares of the two triples in Ramanujan's parameterization equals
`6 * (b * c - a * d)` in any commutative ring. -/
theorem param_sum_sq_sub {R : Type*} [CommRing R] (a b c d : R) :
    ((b + c + d) ^ 2 + (-a - b - c) ^ 2 + (a - d) ^ 2) -
      ((a + c + d) ^ 2 + (-a - b - d) ^ 2 + (b - c) ^ 2) =
      6 * (b * c - a * d) := by
  ring

/-- When `a * d = b * c`, the two triples in Ramanujan's parameterization have equal sums of
squares. -/
theorem param_sum_sq_eq {R : Type*} [CommRing R] {a b c d : R} (h : a * d = b * c) :
    (b + c + d) ^ 2 + (-a - b - c) ^ 2 + (a - d) ^ 2 =
      (a + c + d) ^ 2 + (-a - b - d) ^ 2 + (b - c) ^ 2 := by
  apply sub_eq_zero.mp
  rw [param_sum_sq_sub, h, sub_self, mul_zero]

/-- For real numbers `a, b, c, d` satisfying `a * d = b * c`, the two triples
`(b + c + d, -a - b - c, a - d)` and `(a + c + d, -a - b - d, b - c)` admit polar
representations with a common nonnegative radius `ρ ≥ 0`. -/
theorem exists_common_polar_pair_param {a b c d : ℝ} (h : a * d = b * c) :
    ∃ ρ ≥ 0, ∃ θ₁ θ₂ : ℝ,
      (b + c + d = ρ * Real.cos θ₁ ∧
        -a - b - c = ρ * Real.cos (θ₁ - 2 * Real.pi / 3) ∧
        a - d = ρ * Real.cos (θ₁ + 2 * Real.pi / 3)) ∧
      (a + c + d = ρ * Real.cos θ₂ ∧
        -a - b - d = ρ * Real.cos (θ₂ - 2 * Real.pi / 3) ∧
        b - c = ρ * Real.cos (θ₂ + 2 * Real.pi / 3)) :=
  exists_common_polar_pair_of_pairSum_eq
    (param₁_sum_eq_zero a b c d) (param₂_sum_eq_zero a b c d) (param_pairSum_eq h)

/-- Concrete non-degenerate instantiation of `exists_common_polar_pair_param` at
`(a, b, c, d) = (1, 2, 3, 6)`, showing that the two zero-sum triples are distinct and share a
strictly positive common radius `ρ > 0`. -/
theorem polar_param_example :
    (1 : ℝ) * 6 = 2 * 3 ∧
      (2 + 3 + 6 : ℝ) ≠ (1 + 3 + 6 : ℝ) ∧
      ∃ ρ > 0, ∃ θ₁ θ₂ : ℝ,
        ((2 + 3 + 6 : ℝ) = ρ * Real.cos θ₁ ∧
          (-1 - 2 - 3 : ℝ) = ρ * Real.cos (θ₁ - 2 * Real.pi / 3) ∧
          (1 - 6 : ℝ) = ρ * Real.cos (θ₁ + 2 * Real.pi / 3)) ∧
        ((1 + 3 + 6 : ℝ) = ρ * Real.cos θ₂ ∧
          (-1 - 2 - 6 : ℝ) = ρ * Real.cos (θ₂ - 2 * Real.pi / 3) ∧
          (2 - 3 : ℝ) = ρ * Real.cos (θ₂ + 2 * Real.pi / 3)) := by
  have h : (1 : ℝ) * 6 = 2 * 3 := by norm_num
  have hne : (2 + 3 + 6 : ℝ) ≠ (1 + 3 + 6 : ℝ) := by norm_num
  obtain ⟨ρ, hρ, θ₁, θ₂, ⟨hx₁, hy₁, hz₁⟩, hrep₂⟩ := exists_common_polar_pair_param h
  have hsq :
      (2 + 3 + 6 : ℝ) ^ 2 + (-1 - 2 - 3 : ℝ) ^ 2 + (1 - 6 : ℝ) ^ 2 = 3 / 2 * ρ ^ 2 :=
    (polar_rep_radius_sq_eq hx₁ hy₁ hz₁).1
  have hρ_pos : 0 < ρ := by
    rcases hρ.eq_or_lt with rfl | hlt
    · norm_num at hsq
    · exact hlt
  exact ⟨h, hne, ρ, hρ_pos, θ₁, θ₂, ⟨hx₁, hy₁, hz₁⟩, hrep₂⟩

end Papers.arxiv_2603_07793
