module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi, Hicham Zoubeir, "Two
   Hornich-Hlawka-type and Gram matrix-based inequalities", arXiv:2601.18768 (v4),
   https://arxiv.org/abs/2601.18768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gram Matrix-Based Inequalities for Three Vectors

Formalization of Section 3 of Nizar El Idrissi and Hicham Zoubeir,
*Two Hornich-Hlawka-type and Gram matrix-based inequalities* (`arXiv:2601.18768v4`),
under standard Lean axioms.

## Main declarations

* `gram_quadratic_form_eq` and `gram_quadratic_inequality`: quadratic form expansion and
  nonnegativity for three vectors in a real semi-inner product space.
* `gram_inner_sq_sum_ge_three_mul`, `gram_inner_sq_sum_ge_neg_six_mul`,
  `gram_inner_sq_sum_div_ge_three_of_pos`, and `gram_inner_sq_sum_ge_six_mul_abs_of_neg`: sharp
  lower bounds on
  `‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2` in terms of
  `D = ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ` and its positive/negative sign regimes.
* `gram_inner_sq_sum_pos_sharp_eq`, `gram_inner_sq_sum_pos_sharp`,
  `gram_inner_sq_sum_neg_sharp_witness_euclidean3`, `gram_inner_sq_sum_neg_sharp_orthonormal`,
  and `gram_inner_sq_sum_neg_sharp`: sharpness of the constants `3` and `-6`.
* `det_gram_three_eq`, `gram_det_reverse_inequality`, `gram_sandwich`,
  `cauchy_schwarz_of_gram_corollary`, and `gram_strict_witness_euclidean3`: Gram determinant
  identity, reverse inequality, two-sided bounds, deduction of the Cauchy--Schwarz inequality,
  and a non-degenerate 3D witness.

## Source correspondence

* Theorem 3.1: `gram_quadratic_form_eq`, `gram_quadratic_inequality`.
* Corollary 3.2: `gram_inner_sq_sum_ge_three_mul`, `gram_inner_sq_sum_ge_neg_six_mul`,
  `gram_inner_sq_sum_div_ge_three_of_pos`, `gram_inner_sq_sum_ge_six_mul_abs_of_neg`.
* Sharpness of Corollary 3.2: `gram_inner_sq_sum_pos_sharp_eq`, `gram_inner_sq_sum_pos_sharp`,
  `gram_inner_sq_sum_neg_sharp_witness_euclidean3`, `gram_inner_sq_sum_neg_sharp_orthonormal`,
  `gram_inner_sq_sum_neg_sharp` (assuming `2 ≤ Module.rank ℝ H`, since in dimension at most `1`
  collinearity forces `⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ ≥ 0`).
* Remark 3.3: `det_gram_three_eq`, `gram_det_reverse_inequality`, `gram_sandwich`,
  `cauchy_schwarz_of_gram_corollary`, `gram_strict_witness_euclidean3`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_18768

open scoped InnerProductSpace Matrix

private lemma gram_quadratic_form_basic
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) (a b c : ℝ) :
    ![a, b, c] ⬝ᵥ (Matrix.gram ℝ ![x, y, z]) *ᵥ ![a, b, c] =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 +
        2 * a * b * ⟪x, y⟫_ℝ + 2 * a * c * ⟪x, z⟫_ℝ + 2 * b * c * ⟪y, z⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, real_inner_self_eq_norm_sq,
    real_inner_comm y x, real_inner_comm z x, real_inner_comm z y]
  ring

/-- Expansion of the Gram matrix quadratic form for three vectors `x, y, z` in a real
semi-inner product space evaluated at `(α * ⟪y, z⟫_ℝ, β * ⟪x, z⟫_ℝ, γ * ⟪x, y⟫_ℝ)`. -/
theorem gram_quadratic_form_eq
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) (α β γ : ℝ) :
    (let u : Fin 3 → ℝ := ![α * ⟪y, z⟫_ℝ, β * ⟪x, z⟫_ℝ, γ * ⟪x, y⟫_ℝ]
    u ⬝ᵥ (Matrix.gram ℝ ![x, y, z]) *ᵥ u) =
      α ^ 2 * ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + β ^ 2 * ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 +
        γ ^ 2 * ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 +
        2 * (α * β + α * γ + β * γ) * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
  dsimp only
  rw [gram_quadratic_form_basic]
  ring

/-- Nonnegativity of the weighted Gram matrix quadratic form for any three vectors `x, y, z`
in a real semi-inner product space and any real scalars `α, β, γ`. -/
theorem gram_quadratic_inequality
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) (α β γ : ℝ) :
    0 ≤ α ^ 2 * ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + β ^ 2 * ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 +
      γ ^ 2 * ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 +
      2 * (α * β + α * γ + β * γ) * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
  let u : Fin 3 → ℝ := ![α * ⟪y, z⟫_ℝ, β * ⟪x, z⟫_ℝ, γ * ⟪x, y⟫_ℝ]
  have hpsd : 0 ≤ star u ⬝ᵥ (Matrix.gram ℝ ![x, y, z]) *ᵥ u :=
    (Matrix.posSemidef_gram ℝ ![x, y, z]).dotProduct_mulVec_nonneg u
  rw [star_trivial, gram_quadratic_form_eq] at hpsd
  exact hpsd

/-- Unconditional lower bound `3 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ)` on the weighted squared
inner product sum for any three vectors `x, y, z` in a real semi-inner product space. -/
theorem gram_inner_sq_sum_ge_three_mul
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (x y z : H) :
    3 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) ≤
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 := by
  have h1 : 0 ≤ ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 +
      4 * ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 - 6 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
    have hq := gram_quadratic_inequality x y z 1 1 (-2)
    linarith
  have h2 : 0 ≤ ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + 4 * ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 +
      ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 - 6 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
    have hq := gram_quadratic_inequality x y z 1 (-2) 1
    linarith
  have h3 : 0 ≤ 4 * ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 +
      ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 - 6 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
    have hq := gram_quadratic_inequality x y z (-2) 1 1
    linarith
  linarith

/-- Unconditional lower bound `-6 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ)` on the weighted squared
inner product sum for any three vectors `x, y, z` in a real semi-inner product space. -/
theorem gram_inner_sq_sum_ge_neg_six_mul
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (x y z : H) :
    -6 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) ≤
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 := by
  have hq := gram_quadratic_inequality x y z 1 1 1
  linarith

/-- Ratio form of the positive triple-product bound: when
`0 < ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ`, the normalized sum of norm-squared inner products is at
least `3`. -/
theorem gram_inner_sq_sum_div_ge_three_of_pos
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {x y z : H}
    (h : 0 < ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) :
    3 ≤ (‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2) /
      (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) :=
  (le_div_iff₀ h).mpr (gram_inner_sq_sum_ge_three_mul x y z)

/-- Absolute-value form of the negative triple-product bound: when
`⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ < 0`, the weighted squared inner product sum is at least
`6 * |⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ|`. -/
theorem gram_inner_sq_sum_ge_six_mul_abs_of_neg
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {x y z : H}
    (h : ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ < 0) :
    6 * |⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ| ≤
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 := by
  rw [abs_of_neg h]
  linarith [gram_inner_sq_sum_ge_neg_six_mul x y z]

/-- Equality case `x = y = z = v` (`v ≠ 0`) for the positive triple-product bound, showing
positivity of the triple product and exact equality with `3` times the triple product. -/
theorem gram_inner_sq_sum_pos_sharp_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : H} (hv : v ≠ 0) :
    0 < ⟪v, v⟫_ℝ * ⟪v, v⟫_ℝ * ⟪v, v⟫_ℝ ∧
      ‖v‖ ^ 2 * ⟪v, v⟫_ℝ ^ 2 + ‖v‖ ^ 2 * ⟪v, v⟫_ℝ ^ 2 + ‖v‖ ^ 2 * ⟪v, v⟫_ℝ ^ 2 =
        3 * (⟪v, v⟫_ℝ * ⟪v, v⟫_ℝ * ⟪v, v⟫_ℝ) := by
  have hvv : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
  refine ⟨by positivity, ?_⟩
  rw [real_inner_self_eq_norm_sq]
  ring

/-- Sharpness of the constant `3` in any nontrivial real inner product space: for every
`C > 3`, there exist `x, y, z` with `0 < ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ` violating the bound
with constant `C`. -/
theorem gram_inner_sq_sum_pos_sharp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {C : ℝ} (hC : 3 < C) :
    ∃ x y z : H, 0 < ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ ∧
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 <
        C * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨hpos, heq⟩ := gram_inner_sq_sum_pos_sharp_eq hv
  refine ⟨v, v, v, hpos, ?_⟩
  rw [heq]
  exact mul_lt_mul_of_pos_right hC hpos

/-- Explicit witness in `EuclideanSpace ℝ (Fin 3)` attaining equality in the negative
triple-product inequality. -/
theorem gram_inner_sq_sum_neg_sharp_witness_euclidean3 :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let y : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, √3 / 2, 0]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, -√3 / 2, 0]
    ⟪x, y⟫_ℝ = 1 / 2 ∧
      ⟪x, z⟫_ℝ = 1 / 2 ∧
      ⟪y, z⟫_ℝ = -1 / 2 ∧
      ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ < 0 ∧
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 =
        -6 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
  intro x y z
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxy : ⟪x, y⟫_ℝ = 1 / 2 := by
    simp only [x, y, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hxz : ⟪x, z⟫_ℝ = 1 / 2 := by
    simp only [x, z, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hyz : ⟪y, z⟫_ℝ = -1 / 2 := by
    simp only [y, z, PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, RCLike.inner_apply, conj_trivial]
    linear_combination -1 / 4 * hsq3
  have hx_norm : ‖x‖ ^ 2 = 1 := by
    simp only [x, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hy_norm : ‖y‖ ^ 2 = 1 := by
    simp only [y, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination 1 / 4 * hsq3
  have hz_norm : ‖z‖ ^ 2 = 1 := by
    simp only [z, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination 1 / 4 * hsq3
  refine ⟨hxy, hxz, hyz, ?_, ?_⟩
  · rw [hxy, hxz, hyz]
    norm_num
  · rw [hxy, hxz, hyz, hx_norm, hy_norm, hz_norm]
    norm_num

/-- Equality case constructed from any orthonormal pair `e₁, e₂` in a real semi-inner product
space, attaining equality in the negative triple-product inequality. -/
theorem gram_inner_sq_sum_neg_sharp_orthonormal
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e₁ e₂ : H} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    let x := e₁
    let y := (1 / 2 : ℝ) • e₁ + (√3 / 2) • e₂
    let z := (1 / 2 : ℝ) • e₁ - (√3 / 2) • e₂
    ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ < 0 ∧
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 =
        -6 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
  intro x y z
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  have hxy : ⟪x, y⟫_ℝ = 1 / 2 := by
    simp only [x, y, inner_add_right, inner_smul_right, h11, he₁₂]
    ring
  have hxz : ⟪x, z⟫_ℝ = 1 / 2 := by
    simp only [x, z, inner_sub_right, inner_smul_right, h11, he₁₂]
    ring
  have hyz : ⟪y, z⟫_ℝ = -1 / 2 := by
    simp only [y, z, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, h11, h22, he₁₂, h21]
    linear_combination -1 / 4 * hsq3
  have hx_norm : ‖x‖ ^ 2 = 1 := by rw [he₁, one_pow]
  have hy_norm : ‖y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [y, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, h11, h22, he₁₂, h21]
    linear_combination 1 / 4 * hsq3
  have hz_norm : ‖z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, h11, h22, he₁₂, h21]
    linear_combination 1 / 4 * hsq3
  refine ⟨?_, ?_⟩
  · rw [hxy, hxz, hyz]
    norm_num
  · rw [hxy, hxz, hyz, hx_norm, hy_norm, hz_norm]
    norm_num

private lemma norm_inv_norm_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u : H} (hu : u ≠ 0) :
    ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private lemma exists_orthonormal_pair
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : 2 ≤ Module.rank ℝ H) :
    ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 := by
  have hdim' : ((2 : ℕ) : Cardinal) ≤ Module.rank ℝ H := by simpa using hdim
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp hdim'
  have hu₀ : v 0 ≠ 0 := hv.ne_zero 0
  let e₁ : H := ‖v 0‖⁻¹ • v 0
  have he₁ : ‖e₁‖ = 1 := norm_inv_norm_smul hu₀
  let c : ℝ := ⟪v 1, e₁⟫_ℝ
  let w : H := v 1 - c • e₁
  have hw : w ≠ 0 := by
    intro hw0
    have hlin : (-(c * ‖v 0‖⁻¹)) • v 0 + (1 : ℝ) • v 1 = 0 := by
      have hsub : v 1 - (c * ‖v 0‖⁻¹) • v 0 = 0 := by
        simpa [w, e₁, smul_smul] using hw0
      rw [← hsub]
      module
    have hcoeff := Fintype.linearIndependent_iff.mp hv ![-(c * ‖v 0‖⁻¹), 1]
      (by simpa [Fin.sum_univ_two] using hlin) 1
    simp at hcoeff
  let e₂ : H := ‖w‖⁻¹ • w
  have he₂ : ‖e₂‖ = 1 := norm_inv_norm_smul hw
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    simp only [e₂, w, inner_smul_right, inner_sub_right, real_inner_comm e₁ (v 1), c, he₁_sq]
    ring
  exact ⟨e₁, e₂, he₁, he₂, he₁₂⟩

/-- Sharpness of the constant `-6` in any real inner product space of dimension at least `2`:
for every `C > 6`, there exist `x, y, z` with `⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ < 0` violating the
bound with constant `-C`. -/
theorem gram_inner_sq_sum_neg_sharp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hdim : 2 ≤ Module.rank ℝ H) {C : ℝ} (hC : 6 < C) :
    ∃ x y z : H, ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ < 0 ∧
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 <
        -C * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂⟩ := exists_orthonormal_pair hdim
  obtain ⟨hneg, heq⟩ := gram_inner_sq_sum_neg_sharp_orthonormal he₁ he₂ he₁₂
  refine ⟨e₁, (1 / 2 : ℝ) • e₁ + (√3 / 2) • e₂, (1 / 2 : ℝ) • e₁ - (√3 / 2) • e₂, hneg, ?_⟩
  rw [heq]
  have hdiff : 0 < (-C - -6) * (⟪e₁, (1 / 2 : ℝ) • e₁ + (√3 / 2) • e₂⟫_ℝ *
      ⟪e₁, (1 / 2 : ℝ) • e₁ - (√3 / 2) • e₂⟫_ℝ *
      ⟪(1 / 2 : ℝ) • e₁ + (√3 / 2) • e₂, (1 / 2 : ℝ) • e₁ - (√3 / 2) • e₂⟫_ℝ) :=
    mul_pos_of_neg_of_neg (by linarith) hneg
  linarith

/-- Explicit formula for the determinant of the `3 × 3` Gram matrix of three vectors `x, y, z`
in a real semi-inner product space. -/
theorem det_gram_three_eq
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    (Matrix.gram ℝ ![x, y, z]).det =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 + 2 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) -
        (‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2) := by
  rw [Matrix.det_fin_three]
  have h2 : ![x, y, z] 2 = z := rfl
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2,
    real_inner_self_eq_norm_sq, real_inner_comm y x, real_inner_comm z x, real_inner_comm z y]
  ring

/-- Reverse Gram determinant inequality for three vectors `x, y, z` in a real semi-inner
product space, following from nonnegativity of the `3 × 3` Gram determinant. -/
theorem gram_det_reverse_inequality
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 ≤
      ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 + 2 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
  have hdet : 0 ≤ (Matrix.gram ℝ ![x, y, z]).det :=
    (Matrix.posSemidef_gram ℝ ![x, y, z]).det_nonneg
  rw [det_gram_three_eq] at hdet
  linarith

/-- Two-sided bounds on
`‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2`
combining the cubic inner-product lower bounds with the reverse Gram determinant inequality. -/
theorem gram_sandwich
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (x y z : H) :
    max (3 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ)) (-6 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ)) ≤
        ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 ∧
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 ≤
        ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 + 2 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) :=
  ⟨max_le (gram_inner_sq_sum_ge_three_mul x y z) (gram_inner_sq_sum_ge_neg_six_mul x y z),
    gram_det_reverse_inequality x y z⟩

/-- Deduction of the Cauchy--Schwarz inequality `|⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖` by specializing the
cubic inner-product bound to `z = y`. -/
theorem cauchy_schwarz_of_gram_corollary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := by
  by_cases hy : y = 0
  · subst hy
    simp
  have hcor := gram_inner_sq_sum_ge_three_mul x y y
  rw [real_inner_self_eq_norm_sq] at hcor
  have hy_sq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hsq_le : ‖y‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * (‖x‖ * ‖y‖) ^ 2 := by
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left hsq_le hy_sq) (by positivity))

/-- Non-degenerate three-dimensional linearly independent witness in `EuclideanSpace ℝ (Fin 3)`
exhibiting positive triple inner product and strict inequalities in both the lower bound and
the reverse Gram determinant inequality. -/
theorem gram_strict_witness_euclidean3 :
    let x : EuclideanSpace ℝ (Fin 3) := !₂[2, 1, 0]
    let y : EuclideanSpace ℝ (Fin 3) := !₂[1, 2, 1]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 2]
    LinearIndependent ℝ ![x, y, z] ∧
      0 < ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ ∧
      3 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) <
        ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 ∧
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 + ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 <
        ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 + 2 * (⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) := by
  intro x y z
  have hli : LinearIndependent ℝ ![x, y, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 * 2 + c 1 = 0 := by
      simpa [x, y, z, Fin.sum_univ_three] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
    have h1 : c 0 + c 1 * 2 + c 2 = 0 := by
      simpa [x, y, z, Fin.sum_univ_three] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
    have h2 : c 1 + c 2 * 2 = 0 := by
      simpa [x, y, z, Fin.sum_univ_three] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro i
    fin_cases i <;> assumption
  have hxy : ⟪x, y⟫_ℝ = 4 := by
    simp only [x, y, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hxz : ⟪x, z⟫_ℝ = 1 := by
    simp only [x, z, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hyz : ⟪y, z⟫_ℝ = 4 := by
    simp only [y, z, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hx_norm : ‖x‖ ^ 2 = 5 := by
    simp only [x, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hy_norm : ‖y‖ ^ 2 = 6 := by
    simp only [y, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hz_norm : ‖z‖ ^ 2 = 5 := by
    simp only [z, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num
  refine ⟨hli, ?_, ?_, ?_⟩
  · rw [hxy, hxz, hyz]
    norm_num
  · rw [hxy, hxz, hyz, hx_norm, hy_norm, hz_norm]
    norm_num
  · rw [hxy, hxz, hyz, hx_norm, hy_norm, hz_norm]
    norm_num

end Papers.arxiv_2601_18768
