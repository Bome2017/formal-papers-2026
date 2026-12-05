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

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Strong Hornich–Hlawka Inequality

This module formalizes Section 2 Theorem 2.1 and Remark 2.2 of Nizar El Idrissi and Hicham Zoubeir,
*Two Hornich-Hlawka-type and Gram matrix-based inequalities* (`arXiv:2601.18768` v4), under
standard Lean axioms. Proposition 2.3 is formalized in
`Papers.arxiv_2601_18768.StrongHornichHlawkaEquality`.

## Main declarations

* `hornichHlawkaSignExpr`: the inner-product expression
  `‖x‖ ^ 2 * ⟪y, z⟫_ℝ + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ - ‖z‖ ^ 2 * ⟪x, y⟫_ℝ + 2 * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ`
  governing the sign of the reduced right-hand side.
* `hornichHlawkaXi`: the Gram-polynomial discriminant `L₁² - R₁²` arising in the squared reduction
  of the strong Hornich–Hlawka inequality, together with its Gram-matrix decomposition
  `hornichHlawkaXi_eq_gram_add` and nonnegativity `hornichHlawkaXi_nonneg`.
* `strong_hornich_hlawka`: for all `x y z` in a real inner product space,
  `‖x + z‖ * ‖y + z‖ ≤ ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖`.
* `hornichHlawkaXi_pos_of_det_gram_ne_zero`, `hornichHlawkaXi_pos_of_linearIndependent`,
  `strong_hornich_hlawka_lt_of_det_gram_ne_zero`, `strong_hornich_hlawka_lt_of_linearIndependent`:
  strict positivity of `hornichHlawkaXi` and strict strong Hornich–Hlawka inequality whenever
  the `3 × 3` Gram determinant is nonzero or `![x, y, z]` is linearly independent.
* `strong_hornich_hlawka_complex`: the complex inner product space version via restriction of
  scalars (`InnerProductSpace.complexToReal`).
* `strong_hornich_hlawka_normedField`: direct proof of the strong Hornich–Hlawka inequality in
  any `NormedField` (in particular `ℝ` and `ℂ`) via norm multiplicativity and the triangle
  inequality.
* `hornich_hlawka_iff_cyclic_strong_sum`: equivalence of the classical Hornich–Hlawka inequality
  with nonnegativity of the cyclic sum of the three strong Hornich–Hlawka differences.
* `hornich_hlawka_of_strong`, `hornich_hlawka`: deduction of the classical Hornich–Hlawka
  inequality `‖x + y‖ + ‖x + z‖ + ‖y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖`.

## Source correspondence

* Theorem 2.1: `strong_hornich_hlawka`,
  `hornichHlawkaXi_nonneg`, `hornichHlawkaXi_pos_of_det_gram_ne_zero`,
  `hornichHlawkaXi_pos_of_linearIndependent`, `strong_hornich_hlawka_lt_of_det_gram_ne_zero`,
  `strong_hornich_hlawka_lt_of_linearIndependent`.
* Remark 2.2: `strong_hornich_hlawka_complex`, `strong_hornich_hlawka_normedField`,
  `hornich_hlawka_iff_cyclic_strong_sum`, `hornich_hlawka_of_strong`, `hornich_hlawka`.
* Proposition 2.3: formalized in
  `Papers.arxiv_2601_18768.StrongHornichHlawkaEquality`.
-/

public section

namespace Papers.arxiv_2601_18768

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Core definitions and `@[simp]` API -/

/-- Sign-determining inner-product expression `‖x‖^2 ⟪y, z⟫ + ‖y‖^2 ⟪x, z⟫ - ‖z‖^2 ⟪x, y⟫ +
2 ⟪x, z⟫ ⟪y, z⟫` arising in the squared reduction of the strong Hornich–Hlawka inequality. -/
def hornichHlawkaSignExpr {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : ℝ :=
  ‖x‖ ^ 2 * ⟪y, z⟫_ℝ + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ - ‖z‖ ^ 2 * ⟪x, y⟫_ℝ + 2 * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ

/-- Unfolding lemma for `hornichHlawkaSignExpr`. -/
lemma hornichHlawkaSignExpr_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    hornichHlawkaSignExpr x y z =
      ‖x‖ ^ 2 * ⟪y, z⟫_ℝ + ‖y‖ ^ 2 * ⟪x, z⟫_ℝ - ‖z‖ ^ 2 * ⟪x, y⟫_ℝ + 2 * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ := by
  rfl

/-- Evaluation of `hornichHlawkaSignExpr` when the first vector argument is `0`. -/
@[simp]
lemma hornichHlawkaSignExpr_zero_left {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y z : H) :
    hornichHlawkaSignExpr (0 : H) y z = 0 := by
  simp [hornichHlawkaSignExpr_def]

/-- Evaluation of `hornichHlawkaSignExpr` when the second vector argument is `0`. -/
@[simp]
lemma hornichHlawkaSignExpr_zero_mid {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x z : H) :
    hornichHlawkaSignExpr x (0 : H) z = 0 := by
  simp [hornichHlawkaSignExpr_def]

/-- Evaluation of `hornichHlawkaSignExpr` when the third vector argument is `0`. -/
@[simp]
lemma hornichHlawkaSignExpr_zero_right {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    hornichHlawkaSignExpr x y (0 : H) = 0 := by
  simp [hornichHlawkaSignExpr_def]

/-- Symmetry of `hornichHlawkaSignExpr` in its first two vector arguments. -/
lemma hornichHlawkaSignExpr_comm_left {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y z : H) :
    hornichHlawkaSignExpr x y z = hornichHlawkaSignExpr y x z := by
  rw [hornichHlawkaSignExpr_def, hornichHlawkaSignExpr_def, real_inner_comm y x]
  ring

/-- Gram-polynomial discriminant
`‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 * ‖x + y + z‖ ^ 2 - hornichHlawkaSignExpr x y z ^ 2`
governing the squared reduction of the strong Hornich–Hlawka inequality. -/
def hornichHlawkaXi {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : ℝ :=
  ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 *
    (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + 2 * ⟪x, z⟫_ℝ + 2 * ⟪y, z⟫_ℝ) -
    hornichHlawkaSignExpr x y z ^ 2

/-- Unfolding lemma for `hornichHlawkaXi`. -/
lemma hornichHlawkaXi_def {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    hornichHlawkaXi x y z =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 *
        (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + 2 * ⟪x, z⟫_ℝ + 2 * ⟪y, z⟫_ℝ) -
        hornichHlawkaSignExpr x y z ^ 2 := by
  rfl

/-- Symmetry of `hornichHlawkaXi` in its first two vector arguments. -/
lemma hornichHlawkaXi_comm_left {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y z : H) :
    hornichHlawkaXi x y z = hornichHlawkaXi y x z := by
  rw [hornichHlawkaXi_def, hornichHlawkaXi_def, hornichHlawkaSignExpr_comm_left,
    real_inner_comm y x]
  ring

/-! ### Algebraic and Gram-matrix identities -/

private lemma quadratic_nonneg_of_det_nonneg {U V W X Y : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hdet : W ^ 2 ≤ U * V) :
    0 ≤ U * X ^ 2 + V * Y ^ 2 + 2 * X * Y * W := by
  rcases eq_or_lt_of_le hU with rfl | hU_pos
  · simp only [zero_mul] at hdet
    have hW : W = 0 := sq_eq_zero_iff.mp (le_antisymm hdet (sq_nonneg W))
    subst hW
    rw [zero_mul, zero_add, mul_zero, add_zero]
    exact mul_nonneg hV (sq_nonneg Y)
  · have hmul : 0 ≤ U * (U * X ^ 2 + V * Y ^ 2 + 2 * X * Y * W) := by
      calc
        U * (U * X ^ 2 + V * Y ^ 2 + 2 * X * Y * W)
            = (U * X + W * Y) ^ 2 + (U * V - W ^ 2) * Y ^ 2 := by ring
        _ ≥ 0 := by
          have hsub : 0 ≤ U * V - W ^ 2 := sub_nonneg.mpr hdet
          positivity
    exact nonneg_of_mul_nonneg_right hmul hU_pos

private lemma xi_poly_identity (a2 b2 c2 p q r : ℝ) :
    a2 * b2 * c2 * (a2 + b2 + c2 + 2 * p + 2 * q + 2 * r) -
      (a2 * r + b2 * q - c2 * p + 2 * q * r) ^ 2 =
      c2 * (a2 * b2 * c2 + 2 * p * q * r - a2 * r ^ 2 - b2 * q ^ 2 - c2 * p ^ 2) +
        ((a2 * c2 - q ^ 2) * (b2 + r) ^ 2 + (b2 * c2 - r ^ 2) * (a2 + q) ^ 2 +
          2 * (a2 + q) * (b2 + r) * (c2 * p - q * r)) := by
  ring

private lemma det_sub_sq_identity (a2 b2 c2 p q r : ℝ) :
    (a2 * c2 - q ^ 2) * (b2 * c2 - r ^ 2) - (c2 * p - q * r) ^ 2 =
      c2 * (a2 * b2 * c2 + 2 * p * q * r - a2 * r ^ 2 - b2 * q ^ 2 - c2 * p ^ 2) := by
  ring

/-- Expansion of `‖x + y + z‖ ^ 2` in a real inner product space. -/
lemma norm_add3_sq_real {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    ‖x + y + z‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + 2 * ⟪x, z⟫_ℝ + 2 * ⟪y, z⟫_ℝ := by
  rw [norm_add_sq_real (x + y) z, norm_add_sq_real x y, inner_add_left]
  ring

/-- Difference of squares identity reducing the strong Hornich–Hlawka inequality to
`hornichHlawkaSignExpr x y z ≤ ‖x‖ * ‖y‖ * ‖z‖ * ‖x + y + z‖`. -/
lemma lhs_sq_sub_rhs_sq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    (‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖) ^ 2 - (‖x + z‖ * ‖y + z‖) ^ 2 =
      2 * (‖x‖ * ‖y‖ * ‖z‖ * ‖x + y + z‖ - hornichHlawkaSignExpr x y z) := by
  have h1 : (‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖) ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖z‖ ^ 2 * ‖x + y + z‖ ^ 2 +
        2 * (‖x‖ * ‖y‖ * ‖z‖ * ‖x + y + z‖) := by
    ring
  have h2 : (‖x + z‖ * ‖y + z‖) ^ 2 = ‖x + z‖ ^ 2 * ‖y + z‖ ^ 2 := by ring
  rw [h1, h2, norm_add3_sq_real, norm_add_sq_real x z, norm_add_sq_real y z,
    hornichHlawkaSignExpr_def]
  ring

/-- Explicit expansion of the `3 × 3` Gram determinant `(Matrix.gram ℝ ![x, y, z]).det`. -/
lemma det_gram_three {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    (Matrix.gram ℝ ![x, y, z]).det =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 + 2 * ⟪x, y⟫_ℝ * ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ -
        ‖x‖ ^ 2 * ⟪y, z⟫_ℝ ^ 2 - ‖y‖ ^ 2 * ⟪x, z⟫_ℝ ^ 2 - ‖z‖ ^ 2 * ⟪x, y⟫_ℝ ^ 2 := by
  have h0 : ![x, y, z] 0 = x := rfl
  have h1 : ![x, y, z] 1 = y := rfl
  have h2 : ![x, y, z] 2 = z := rfl
  rw [Matrix.det_fin_three]
  simp only [Matrix.gram_apply, h0, h1, h2, real_inner_self_eq_norm_sq]
  rw [real_inner_comm y x, real_inner_comm z x, real_inner_comm z y]
  ring

/-- Squared Cauchy–Schwarz inequality in difference form: `0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2`. -/
lemma cauchy_schwarz_sq {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) :
    0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  have hcs : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have hsq : ⟪u, v⟫_ℝ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
  nlinarith

/-- Decomposition of `hornichHlawkaXi x y z` as `‖z‖ ^ 2 * det G` plus a positive semidefinite
quadratic form in `(‖y‖ ^ 2 + ⟪y, z⟫_ℝ, ‖x‖ ^ 2 + ⟪x, z⟫_ℝ)`. -/
lemma hornichHlawkaXi_eq_gram_add {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y z : H) :
    hornichHlawkaXi x y z =
      ‖z‖ ^ 2 * (Matrix.gram ℝ ![x, y, z]).det +
        ((‖x‖ ^ 2 * ‖z‖ ^ 2 - ⟪x, z⟫_ℝ ^ 2) * (‖y‖ ^ 2 + ⟪y, z⟫_ℝ) ^ 2 +
          (‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2) * (‖x‖ ^ 2 + ⟪x, z⟫_ℝ) ^ 2 +
          2 * (‖x‖ ^ 2 + ⟪x, z⟫_ℝ) * (‖y‖ ^ 2 + ⟪y, z⟫_ℝ) *
            (‖z‖ ^ 2 * ⟪x, y⟫_ℝ - ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ)) := by
  rw [hornichHlawkaXi_def, hornichHlawkaSignExpr_def, det_gram_three]
  exact xi_poly_identity (‖x‖ ^ 2) (‖y‖ ^ 2) (‖z‖ ^ 2) ⟪x, y⟫_ℝ ⟪x, z⟫_ℝ ⟪y, z⟫_ℝ

/-- Nonnegativity of `hornichHlawkaXi x y z` for all `x, y, z` in a real inner product space. -/
lemma hornichHlawkaXi_nonneg {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y z : H) :
    0 ≤ hornichHlawkaXi x y z := by
  have hgram : 0 ≤ (Matrix.gram ℝ ![x, y, z]).det :=
    (Matrix.posSemidef_gram ℝ ![x, y, z]).det_nonneg
  have h1 : 0 ≤ ‖z‖ ^ 2 * (Matrix.gram ℝ ![x, y, z]).det :=
    mul_nonneg (sq_nonneg _) hgram
  have hdet :
      (‖z‖ ^ 2 * ⟪x, y⟫_ℝ - ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) ^ 2 ≤
        (‖x‖ ^ 2 * ‖z‖ ^ 2 - ⟪x, z⟫_ℝ ^ 2) * (‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2) := by
    rw [← sub_nonneg, det_sub_sq_identity, ← det_gram_three]
    exact h1
  have h2 := quadratic_nonneg_of_det_nonneg
    (X := ‖y‖ ^ 2 + ⟪y, z⟫_ℝ) (Y := ‖x‖ ^ 2 + ⟪x, z⟫_ℝ)
    (cauchy_schwarz_sq x z) (cauchy_schwarz_sq y z) hdet
  rw [hornichHlawkaXi_eq_gram_add]
  linarith

/-- Strict positivity of `hornichHlawkaXi x y z` whenever the `3 × 3` Gram determinant of
`(x, y, z)` is nonzero. -/
theorem hornichHlawkaXi_pos_of_det_gram_ne_zero {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} (hdet : (Matrix.gram ℝ ![x, y, z]).det ≠ 0) :
    0 < hornichHlawkaXi x y z := by
  have hgram_pos : 0 < (Matrix.gram ℝ ![x, y, z]).det :=
    lt_of_le_of_ne (Matrix.posSemidef_gram ℝ ![x, y, z]).det_nonneg (Ne.symm hdet)
  have hz_ne : ‖z‖ ≠ 0 := by
    intro hz
    have hxz : ⟪x, z⟫_ℝ = 0 := by
      have hcs := abs_real_inner_le_norm x z
      rw [hz, mul_zero] at hcs
      exact abs_eq_zero.mp (le_antisymm hcs (abs_nonneg _))
    have hyz : ⟪y, z⟫_ℝ = 0 := by
      have hcs := abs_real_inner_le_norm y z
      rw [hz, mul_zero] at hcs
      exact abs_eq_zero.mp (le_antisymm hcs (abs_nonneg _))
    have hdet0 : (Matrix.gram ℝ ![x, y, z]).det = 0 := by
      rw [det_gram_three, hz, hxz, hyz]
      ring
    exact hdet hdet0
  have h1 : 0 < ‖z‖ ^ 2 * (Matrix.gram ℝ ![x, y, z]).det :=
    mul_pos (sq_pos_of_ne_zero hz_ne) hgram_pos
  have hdet_q :
      (‖z‖ ^ 2 * ⟪x, y⟫_ℝ - ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) ^ 2 ≤
        (‖x‖ ^ 2 * ‖z‖ ^ 2 - ⟪x, z⟫_ℝ ^ 2) * (‖y‖ ^ 2 * ‖z‖ ^ 2 - ⟪y, z⟫_ℝ ^ 2) := by
    rw [← sub_nonneg, det_sub_sq_identity, ← det_gram_three]
    exact h1.le
  have h2 := quadratic_nonneg_of_det_nonneg
    (X := ‖y‖ ^ 2 + ⟪y, z⟫_ℝ) (Y := ‖x‖ ^ 2 + ⟪x, z⟫_ℝ)
    (cauchy_schwarz_sq x z) (cauchy_schwarz_sq y z) hdet_q
  rw [hornichHlawkaXi_eq_gram_add]
  linarith

/-- Strict positivity of `hornichHlawkaXi x y z` whenever `![x, y, z]` is linearly independent
over `ℝ`. -/
theorem hornichHlawkaXi_pos_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} (hli : LinearIndependent ℝ ![x, y, z]) :
    0 < hornichHlawkaXi x y z :=
  hornichHlawkaXi_pos_of_det_gram_ne_zero
    ((Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ) (v := ![x, y, z])).mpr hli)

/-! ### Strong Hornich–Hlawka inequality and consequences -/

/-- Strong Hornich–Hlawka inequality in a real inner product space:
`‖x + z‖ * ‖y + z‖ ≤ ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖`. -/
theorem strong_hornich_hlawka {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    ‖x + z‖ * ‖y + z‖ ≤ ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ := by
  let L : ℝ := ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖
  let R : ℝ := ‖x + z‖ * ‖y + z‖
  let BL : ℝ := ‖x‖ * ‖y‖ * ‖z‖ * ‖x + y + z‖
  let BR : ℝ := hornichHlawkaSignExpr x y z
  have hBL_nonneg : 0 ≤ BL := by positivity
  have hBR_le_BL : BR ≤ BL := by
    rcases le_or_gt BR 0 with hBR | hBR
    · exact hBR.trans hBL_nonneg
    · have hxi : 0 ≤ BL ^ 2 - BR ^ 2 := by
        have hxi' := hornichHlawkaXi_nonneg x y z
        rw [hornichHlawkaXi_def, ← norm_add3_sq_real] at hxi'
        have hsq : BL ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 * ‖x + y + z‖ ^ 2 := by
          dsimp [BL]
          ring
        linarith
      exact le_of_sq_le_sq (sub_nonneg.mp hxi) hBL_nonneg
  have hLR_sq : R ^ 2 ≤ L ^ 2 := by
    have hdiff := lhs_sq_sub_rhs_sq x y z
    change L ^ 2 - R ^ 2 = 2 * (BL - BR) at hdiff
    linarith
  exact le_of_sq_le_sq hLR_sq (by positivity)

/-- Strict strong Hornich–Hlawka inequality whenever the `3 × 3` Gram determinant of `(x, y, z)`
is nonzero. -/
theorem strong_hornich_hlawka_lt_of_det_gram_ne_zero {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} (hdet : (Matrix.gram ℝ ![x, y, z]).det ≠ 0) :
    ‖x + z‖ * ‖y + z‖ < ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ := by
  let L : ℝ := ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖
  let R : ℝ := ‖x + z‖ * ‖y + z‖
  let BL : ℝ := ‖x‖ * ‖y‖ * ‖z‖ * ‖x + y + z‖
  let BR : ℝ := hornichHlawkaSignExpr x y z
  have hBL_nonneg : 0 ≤ BL := by positivity
  have hxi : 0 < BL ^ 2 - BR ^ 2 := by
    have hxi' := hornichHlawkaXi_pos_of_det_gram_ne_zero hdet
    rw [hornichHlawkaXi_def, ← norm_add3_sq_real] at hxi'
    have hsq : BL ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 * ‖x + y + z‖ ^ 2 := by
      dsimp [BL]
      ring
    linarith
  have hBR_lt_BL : BR < BL := by nlinarith
  have hLR_sq : R ^ 2 < L ^ 2 := by
    have hdiff := lhs_sq_sub_rhs_sq x y z
    change L ^ 2 - R ^ 2 = 2 * (BL - BR) at hdiff
    linarith
  have hL_nonneg : 0 ≤ L := by positivity
  have hR_nonneg : 0 ≤ R := by positivity
  change R < L
  nlinarith

/-- Strict strong Hornich–Hlawka inequality whenever `![x, y, z]` is linearly independent over
`ℝ`. -/
theorem strong_hornich_hlawka_lt_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y z : H} (hli : LinearIndependent ℝ ![x, y, z]) :
    ‖x + z‖ * ‖y + z‖ < ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ :=
  strong_hornich_hlawka_lt_of_det_gram_ne_zero
    ((Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ) (v := ![x, y, z])).mpr hli)

/-- Strong Hornich–Hlawka inequality in a complex inner product space, obtained by restricting
scalars to `ℝ` via `InnerProductSpace.complexToReal`. -/
theorem strong_hornich_hlawka_complex {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y z : H) :
    ‖x + z‖ * ‖y + z‖ ≤ ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ :=
  @strong_hornich_hlawka H _ InnerProductSpace.complexToReal x y z

/-- Direct proof of the strong Hornich–Hlawka inequality in any `NormedField` (in particular
`ℝ` and `ℂ`), expanding `(x + z) * (y + z) = x * y + z * (x + y + z)` and applying
multiplicativity of the norm and the triangle inequality. -/
theorem strong_hornich_hlawka_normedField {𝕜 : Type*} [NormedField 𝕜] (x y z : 𝕜) :
    ‖x + z‖ * ‖y + z‖ ≤ ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ := by
  calc
    ‖x + z‖ * ‖y + z‖ = ‖(x + z) * (y + z)‖ := (norm_mul (x + z) (y + z)).symm
    _ = ‖x * y + z * (x + y + z)‖ := by
      congr 1
      ring
    _ ≤ ‖x * y‖ + ‖z * (x + y + z)‖ := norm_add_le _ _
    _ = ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ := by rw [norm_mul, norm_mul]

/-- Equivalence of the classical Hornich–Hlawka inequality in a real inner product space with
nonnegativity of the cyclic sum of the three strong Hornich–Hlawka differences, obtained by
expanding the squares of both sides. -/
theorem hornich_hlawka_iff_cyclic_strong_sum {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y z : H) :
    ‖x + y‖ + ‖x + z‖ + ‖y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ ↔
      0 ≤ (‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ - ‖y + z‖ * ‖z + x‖) +
        (‖y‖ * ‖z‖ + ‖x‖ * ‖x + y + z‖ - ‖z + x‖ * ‖x + y‖) +
        (‖x‖ * ‖z‖ + ‖y‖ * ‖x + y + z‖ - ‖x + y‖ * ‖y + z‖) := by
  have hsq_iff :
      ‖x + y‖ + ‖x + z‖ + ‖y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ ↔
        (‖x + y‖ + ‖x + z‖ + ‖y + z‖) ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖) ^ 2 :=
    ⟨fun h => by nlinarith [norm_nonneg (x + y), norm_nonneg (x + z), norm_nonneg (y + z)],
      fun h => le_of_sq_le_sq h (by positivity)⟩
  have hL :
      (‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖) ^ 2 =
        ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖x + y + z‖ ^ 2 +
          2 * (‖x‖ * ‖y‖ + ‖y‖ * ‖z‖ + ‖x‖ * ‖z‖ + (‖x‖ + ‖y‖ + ‖z‖) * ‖x + y + z‖) := by
    ring
  have hR :
      (‖x + y‖ + ‖x + z‖ + ‖y + z‖) ^ 2 =
        ‖x + y‖ ^ 2 + ‖x + z‖ ^ 2 + ‖y + z‖ ^ 2 +
          2 * (‖y + z‖ * ‖z + x‖ + ‖z + x‖ * ‖x + y‖ + ‖x + y‖ * ‖y + z‖) := by
    rw [add_comm z x]
    ring
  have hsum_sq :
      ‖x + y‖ ^ 2 + ‖x + z‖ ^ 2 + ‖y + z‖ ^ 2 =
        ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖x + y + z‖ ^ 2 := by
    rw [norm_add_sq_real x y, norm_add_sq_real x z, norm_add_sq_real y z, norm_add3_sq_real]
    ring
  rw [hsq_iff, hL, hR, hsum_sq]
  constructor <;> intro h <;> linarith

/-- Deduction of the classical Hornich–Hlawka inequality from any cyclic strong Hornich–Hlawka
bound on `(x, y, z)`. -/
theorem hornich_hlawka_of_strong {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hstrong : ∀ u v w : H, ‖u + w‖ * ‖v + w‖ ≤ ‖u‖ * ‖v‖ + ‖w‖ * ‖u + v + w‖)
    (x y z : H) :
    ‖x + y‖ + ‖x + z‖ + ‖y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ := by
  rw [hornich_hlawka_iff_cyclic_strong_sum]
  have h1 : ‖y + z‖ * ‖z + x‖ ≤ ‖x‖ * ‖y‖ + ‖z‖ * ‖x + y + z‖ := by
    have h1' := hstrong x y z
    rwa [mul_comm ‖x + z‖ ‖y + z‖, add_comm x z] at h1'
  have h2 : ‖z + x‖ * ‖x + y‖ ≤ ‖y‖ * ‖z‖ + ‖x‖ * ‖x + y + z‖ := by
    have h2' := hstrong y z x
    rwa [add_comm y x, mul_comm ‖x + y‖ ‖z + x‖, show y + z + x = x + y + z by abel] at h2'
  have h3 : ‖x + y‖ * ‖y + z‖ ≤ ‖x‖ * ‖z‖ + ‖y‖ * ‖x + y + z‖ := by
    have h3' := hstrong z x y
    rwa [add_comm z y, mul_comm ‖y + z‖ ‖x + y‖, mul_comm ‖z‖ ‖x‖,
      show z + x + y = x + y + z by abel] at h3'
  linarith

/-- Classical Hornich–Hlawka inequality in a real inner product space. -/
theorem hornich_hlawka {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) :
    ‖x + y‖ + ‖x + z‖ + ‖y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ :=
  hornich_hlawka_of_strong strong_hornich_hlawka x y z

end Papers.arxiv_2601_18768
