module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Trinomial Polynomials, Discriminants, and Rational Parameters

This module formalizes the foundational definitions, symmetries, quadratic remark, discriminant
parameters, and rational transformations from Sections 1, 3, 4, and 6 of S. R. Mane,
*Power series for roots of a trinomial and Kummer-like identities for higher order hypergeometric
series* (`arXiv:2606.23750`).

## Main definitions and results

* `trinomialPoly`, `trinomialDiscriminant`: the trinomial `x ^ n + p * x + q` and its
  discriminant `(-1) ^ n * (n - 1) ^ (n - 1) * p ^ n - n ^ n * q ^ (n - 1)`, bridged for
  `n = 3` to `Real.depressedCubic` and `Real.depressedCubicDiscriminant`.
* Edge cases (`p = 0`, `q = 0`) and root symmetries under `p ↦ -p` (`Even n`) and `q ↦ -q`
  (`Odd n`).
* Quadratic trinomial roots over `ℂ` and `ℝ`, their reciprocal expressions, and exact `iff`
  geometric-series convergence criteria `‖D‖ < ‖p‖ ^ 2`.
* `discCoeff`, `etaParam`, `chiParam`, `etaHatParam`, `chiHatParam`, `fcParam`: discriminant and
  Fuss-Catalan parameters, their symmetries, the four Section 6 Moebius relations, the
  `q ^ n / p ^ n` conversion identities, and the cubic discriminant regime equivalences.
-/

public section

namespace Papers.arxiv_2606_23750

open scoped Polynomial

/-! ### Trinomial polynomial, discriminant, and Section 1 symmetries -/

section PolynomialAndDiscriminant

/-- The trinomial polynomial `X ^ n + C p * X + C q` over a commutative ring `R`. -/
noncomputable def trinomialPoly {R : Type*} [CommRing R] (n : ℕ) (p q : R) : R[X] :=
  Polynomial.X ^ n + Polynomial.C p * Polynomial.X + Polynomial.C q

/-- Definitional expansion of `trinomialPoly`. -/
theorem trinomialPoly_def {R : Type*} [CommRing R] (n : ℕ) (p q : R) :
    trinomialPoly n p q = Polynomial.X ^ n + Polynomial.C p * Polynomial.X + Polynomial.C q := by
  unfold trinomialPoly
  rfl

/-- Evaluation of `trinomialPoly n p q` at `x`. -/
@[simp] theorem trinomialPoly_eval {R : Type*} [CommRing R] (n : ℕ) (p q x : R) :
    (trinomialPoly n p q).eval x = x ^ n + p * x + q := by
  rw [trinomialPoly_def]
  simp

/-- For `n = 3` over `ℝ`, evaluating `trinomialPoly 3 p q` agrees with
`Real.depressedCubic p q`. -/
theorem trinomialPoly_three_eval_real (p q x : ℝ) :
    (trinomialPoly 3 p q).eval x = Real.depressedCubic p q x := by
  rw [trinomialPoly_eval, Real.depressedCubic_def]

/-- The discriminant `(-1) ^ n * (n - 1) ^ (n - 1) * p ^ n - n ^ n * q ^ (n - 1)` of the
trinomial `x ^ n + p * x + q`. -/
def trinomialDiscriminant {R : Type*} [CommRing R] (n : ℕ) (p q : R) : R :=
  (-1 : R) ^ n * ((n - 1 : ℕ) : R) ^ (n - 1) * p ^ n - (n : R) ^ n * q ^ (n - 1)

/-- Definitional expansion of `trinomialDiscriminant`. -/
theorem trinomialDiscriminant_def {R : Type*} [CommRing R] (n : ℕ) (p q : R) :
    trinomialDiscriminant n p q =
      (-1 : R) ^ n * ((n - 1 : ℕ) : R) ^ (n - 1) * p ^ n - (n : R) ^ n * q ^ (n - 1) := by
  unfold trinomialDiscriminant
  rfl

/-- For `n = 2`, `trinomialDiscriminant 2 p q = p ^ 2 - 4 * q`. -/
@[simp] theorem trinomialDiscriminant_two {R : Type*} [CommRing R] (p q : R) :
    trinomialDiscriminant 2 p q = p ^ 2 - 4 * q := by
  rw [trinomialDiscriminant_def]
  norm_num

/-- Algebraic formula for `trinomialDiscriminant 3 p q` over any commutative ring. -/
theorem trinomialDiscriminant_three_eq {R : Type*} [CommRing R] (p q : R) :
    trinomialDiscriminant 3 p q = -(4 * p ^ 3 + 27 * q ^ 2) := by
  rw [trinomialDiscriminant_def]
  norm_num
  ring

/-- Over `ℝ`, `trinomialDiscriminant 3 p q` agrees with `Real.depressedCubicDiscriminant p q`. -/
theorem trinomialDiscriminant_three (p q : ℝ) :
    trinomialDiscriminant 3 p q = Real.depressedCubicDiscriminant p q := by
  rw [trinomialDiscriminant_three_eq, Real.depressedCubicDiscriminant_def]

/-- Simplified expression of `trinomialDiscriminant` for even degree `n`. -/
theorem trinomialDiscriminant_even_eq {R : Type*} [CommRing R] {n : ℕ} (hn : Even n) (p q : R) :
    trinomialDiscriminant n p q =
      ((n - 1 : ℕ) : R) ^ (n - 1) * p ^ n - (n : R) ^ n * q ^ (n - 1) := by
  rw [trinomialDiscriminant_def, hn.neg_one_pow, one_mul]

/-- Simplified expression of `trinomialDiscriminant` for odd degree `n`. -/
theorem trinomialDiscriminant_odd_eq {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) (p q : R) :
    trinomialDiscriminant n p q =
      -(((n - 1 : ℕ) : R) ^ (n - 1) * p ^ n + (n : R) ^ n * q ^ (n - 1)) := by
  rw [trinomialDiscriminant_def, hn.neg_one_pow]
  ring

/-- When `n` is even, `trinomialDiscriminant` is invariant under `p ↦ -p`. -/
theorem trinomialDiscriminant_even_neg_p {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    (p q : R) :
    trinomialDiscriminant n (-p) q = trinomialDiscriminant n p q := by
  rw [trinomialDiscriminant_def, trinomialDiscriminant_def, hn.neg_pow p]

/-- When `n` is odd, `trinomialDiscriminant` is invariant under `q ↦ -q`. -/
theorem trinomialDiscriminant_odd_neg_q {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    (p q : R) :
    trinomialDiscriminant n p (-q) = trinomialDiscriminant n p q := by
  rcases hn with ⟨k, rfl⟩
  have heven : Even (2 * k + 1 - 1) := by simp
  rw [trinomialDiscriminant_def, trinomialDiscriminant_def, heven.neg_pow q]

/-- When `trinomialDiscriminant 3 p q ≤ 0`, `Real.cardanoRoot p q` is a root of
`trinomialPoly 3 p q`. -/
theorem trinomialPoly_three_cardanoRoot {p q : ℝ} (hD : trinomialDiscriminant 3 p q ≤ 0) :
    (trinomialPoly 3 p q).eval (Real.cardanoRoot p q) = 0 := by
  rw [trinomialPoly_three_eval_real]
  exact Real.depressedCubic_cardanoRoot (by rwa [← trinomialDiscriminant_three])

/-- Degenerate case `p = 0`: roots of `x ^ n + q = 0` are solutions to `x ^ n = -q`. -/
theorem trinomialPoly_p_zero_eval_eq_zero {R : Type*} [CommRing R] (n : ℕ) (q x : R) :
    (trinomialPoly n 0 q).eval x = 0 ↔ x ^ n = -q := by
  rw [trinomialPoly_eval, zero_mul, add_zero, add_eq_zero_iff_eq_neg]

/-- Degenerate case `q = 0` (for `1 ≤ n`): roots of `x ^ n + p * x = 0` are `0` and roots of
`x ^ (n - 1) = -p`. -/
theorem trinomialPoly_q_zero_eval_eq_zero {R : Type*} [CommRing R] [NoZeroDivisors R]
    {n : ℕ} (hn : 1 ≤ n) (p x : R) :
    (trinomialPoly n p 0).eval x = 0 ↔ x = 0 ∨ x ^ (n - 1) = -p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [trinomialPoly_eval, add_zero, Nat.add_sub_cancel]
  have hfac : x ^ (m + 1) + p * x = x * (x ^ m + p) := by ring
  rw [hfac, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Even-degree symmetry: when `n` is even, `(trinomialPoly n (-p) q).eval (-x)` equals
`(trinomialPoly n p q).eval x`. -/
theorem trinomialPoly_even_neg_p_eval {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    (p q x : R) :
    (trinomialPoly n (-p) q).eval (-x) = (trinomialPoly n p q).eval x := by
  rw [trinomialPoly_eval, trinomialPoly_eval, hn.neg_pow x, neg_mul_neg]

/-- Even-degree root symmetry: when `n` is even, `-x` is a root for `(-p, q)` if and only if
`x` is a root for `(p, q)`. -/
theorem trinomialPoly_even_neg_p_eval_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ}
    (hn : Even n) (p q x : R) :
    (trinomialPoly n (-p) q).eval (-x) = 0 ↔ (trinomialPoly n p q).eval x = 0 := by
  rw [trinomialPoly_even_neg_p_eval hn]

/-- Odd-degree symmetry: when `n` is odd, `(trinomialPoly n p (-q)).eval (-x)` equals
`-(trinomialPoly n p q).eval x`. -/
theorem trinomialPoly_odd_neg_q_eval {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    (p q x : R) :
    (trinomialPoly n p (-q)).eval (-x) = -(trinomialPoly n p q).eval x := by
  rw [trinomialPoly_eval, trinomialPoly_eval, hn.neg_pow x]
  ring

/-- Odd-degree root symmetry: when `n` is odd, `-x` is a root for `(p, -q)` if and only if `x`
is a root for `(p, q)`. -/
theorem trinomialPoly_odd_neg_q_eval_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ}
    (hn : Odd n) (p q x : R) :
    (trinomialPoly n p (-q)).eval (-x) = 0 ↔ (trinomialPoly n p q).eval x = 0 := by
  rw [trinomialPoly_odd_neg_q_eval hn, neg_eq_zero]

end PolynomialAndDiscriminant

/-! ### Quadratic trinomial remark and geometric series convergence -/

section QuadraticRemark

private lemma quadratic_factor_identity {R : Type*} [CommRing R] (p q s x : R)
    (hs : s ^ 2 = p ^ 2 - 4 * q) :
    4 * (x ^ 2 + p * x + q) = (2 * x + p - s) * (2 * x + p + s) := by
  calc
    4 * (x ^ 2 + p * x + q) = (2 * x + p) ^ 2 - (p ^ 2 - 4 * q) := by ring
    _ = (2 * x + p) ^ 2 - s ^ 2 := by rw [hs]
    _ = (2 * x + p - s) * (2 * x + p + s) := by ring

private lemma quadratic_eval_eq_zero_iff_of_charZero {K : Type*} [Field K] [CharZero K]
    {p q s : K} (hs : s ^ 2 = trinomialDiscriminant 2 p q) (x : K) :
    (trinomialPoly 2 p q).eval x = 0 ↔ x = (-p + s) / 2 ∨ x = (-p - s) / 2 := by
  rw [trinomialDiscriminant_two] at hs
  rw [trinomialPoly_eval]
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h2 : (2 : K) ≠ 0 := by norm_num
  rw [← mul_right_inj' h4, mul_zero, quadratic_factor_identity p q s x hs, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; field_simp [h2]; linear_combination h
    · right; field_simp [h2]; linear_combination h
  · rintro (rfl | rfl)
    · left; ring
    · right; ring

/-- Over `ℂ`, `(-p + s) / 2` is a root of `x ^ 2 + p * x + q` whenever `s ^ 2 = D`. -/
theorem quadratic_root_pos_eval_eq_zero {p q s : ℂ} (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    (trinomialPoly 2 p q).eval ((-p + s) / 2) = 0 :=
  (quadratic_eval_eq_zero_iff_of_charZero hs _).mpr (Or.inl rfl)

/-- Over `ℂ`, `(-p - s) / 2` is a root of `x ^ 2 + p * x + q` whenever `s ^ 2 = D`. -/
theorem quadratic_root_neg_eval_eq_zero {p q s : ℂ} (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    (trinomialPoly 2 p q).eval ((-p - s) / 2) = 0 :=
  (quadratic_eval_eq_zero_iff_of_charZero hs _).mpr (Or.inr rfl)

/-- Root classification for the complex quadratic trinomial `x ^ 2 + p * x + q = 0`. -/
theorem quadratic_eval_eq_zero_iff {p q s : ℂ} (hs : s ^ 2 = trinomialDiscriminant 2 p q)
    (x : ℂ) :
    (trinomialPoly 2 p q).eval x = 0 ↔ x = (-p + s) / 2 ∨ x = (-p - s) / 2 :=
  quadratic_eval_eq_zero_iff_of_charZero hs x

/-- Root classification for the real quadratic trinomial when `0 ≤ trinomialDiscriminant 2 p q`. -/
theorem quadratic_real_eval_eq_zero_iff {p q : ℝ} (hD : 0 ≤ trinomialDiscriminant 2 p q)
    (x : ℝ) :
    (trinomialPoly 2 p q).eval x = 0 ↔
      x = (-p + √(trinomialDiscriminant 2 p q)) / 2 ∨
        x = (-p - √(trinomialDiscriminant 2 p q)) / 2 :=
  quadratic_eval_eq_zero_iff_of_charZero (Real.sq_sqrt hD) x

private lemma quadratic_den_ne_zero_of_charZero {K : Type*} [Field K] [CharZero K]
    {p q s : K} (hq : q ≠ 0) (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    -p + s ≠ 0 ∧ -p - s ≠ 0 := by
  rw [trinomialDiscriminant_two] at hs
  have hprod : (-p + s) * (-p - s) = 4 * q := by linear_combination -hs
  have h4q : (4 : K) * q ≠ 0 := mul_ne_zero (by norm_num) hq
  rw [← hprod] at h4q
  exact ⟨left_ne_zero_of_mul h4q, right_ne_zero_of_mul h4q⟩

/-- When `q ≠ 0` and `s ^ 2 = p ^ 2 - 4 * q`, `-p + s` is nonzero. -/
theorem quadratic_den_pos_ne_zero {p q s : ℂ} (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) : -p + s ≠ 0 :=
  (quadratic_den_ne_zero_of_charZero hq hs).1

/-- When `q ≠ 0` and `s ^ 2 = p ^ 2 - 4 * q`, `-p - s` is nonzero. -/
theorem quadratic_den_neg_ne_zero {p q s : ℂ} (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) : -p - s ≠ 0 :=
  (quadratic_den_ne_zero_of_charZero hq hs).2

/-- Reciprocal representation `(-p + s) / 2 = 2 * q / (-p - s)` for `q ≠ 0`. -/
theorem quadratic_root_pos_eq_div {p q s : ℂ} (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    (-p + s) / 2 = 2 * q / (-p - s) := by
  have hne := quadratic_den_neg_ne_zero hq hs
  rw [trinomialDiscriminant_two] at hs
  field_simp [hne]
  linear_combination -hs

/-- Reciprocal representation `(-p - s) / 2 = 2 * q / (-p + s)` for `q ≠ 0`. -/
theorem quadratic_root_neg_eq_div {p q s : ℂ} (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    (-p - s) / 2 = 2 * q / (-p + s) := by
  have hne := quadratic_den_pos_ne_zero hq hs
  rw [trinomialDiscriminant_two] at hs
  field_simp [hne]
  linear_combination -hs

/-- Real reciprocal representation for `(-p + √D) / 2` when `0 ≤ D` and `q ≠ 0`. -/
theorem quadratic_real_root_pos_eq_div {p q : ℝ} (hq : q ≠ 0)
    (hD : 0 ≤ trinomialDiscriminant 2 p q) :
    (-p + √(trinomialDiscriminant 2 p q)) / 2 =
      2 * q / (-p - √(trinomialDiscriminant 2 p q)) := by
  have hs := Real.sq_sqrt hD
  have hne := (quadratic_den_ne_zero_of_charZero hq hs).2
  rw [trinomialDiscriminant_two] at hs
  rw [div_eq_div_iff (by norm_num) hne, trinomialDiscriminant_two]
  linear_combination -hs

/-- Real reciprocal representation for `(-p - √D) / 2` when `0 ≤ D` and `q ≠ 0`. -/
theorem quadratic_real_root_neg_eq_div {p q : ℝ} (hq : q ≠ 0)
    (hD : 0 ≤ trinomialDiscriminant 2 p q) :
    (-p - √(trinomialDiscriminant 2 p q)) / 2 =
      2 * q / (-p + √(trinomialDiscriminant 2 p q)) := by
  have hs := Real.sq_sqrt hD
  have hne := (quadratic_den_ne_zero_of_charZero hq hs).1
  rw [trinomialDiscriminant_two] at hs
  rw [div_eq_div_iff (by norm_num) hne, trinomialDiscriminant_two]
  linear_combination -hs

/-- Norm equivalence `‖s / p‖ < 1 ↔ ‖D‖ < ‖p‖ ^ 2` when `p ≠ 0` and `s ^ 2 = D`. -/
theorem quadratic_norm_div_lt_one_iff {p q s : ℂ} (hp : p ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    ‖s / p‖ < 1 ↔ ‖trinomialDiscriminant 2 p q‖ < ‖p‖ ^ 2 := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [norm_div, div_lt_one hp_pos, ← sq_lt_sq₀ (norm_nonneg s) hp_pos.le, ← norm_pow, hs]

private lemma quadratic_geom_sum_eq_div_neg {p q s : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    -(2 * q / p) * (1 - (-s / p))⁻¹ = 2 * q / (-p - s) := by
  have hne := quadratic_den_neg_ne_zero hq hs
  have h1 : 1 - -s / p = (-p - s) / (-p) := by field_simp [hp]; ring
  rw [h1, inv_div]
  field_simp [hp, hne]

private lemma quadratic_geom_sum_eq_div_pos {p q s : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    -(2 * q / p) * (1 - s / p)⁻¹ = 2 * q / (-p + s) := by
  have hne := quadratic_den_pos_ne_zero hq hs
  have h1 : 1 - s / p = (-p + s) / (-p) := by field_simp [hp]; ring
  rw [h1, inv_div]
  field_simp [hp, hne]

/-- Exact `iff` convergence criterion for the geometric series of `r₊ = 2 * q / (-p - s)`:
`HasSum` holds if and only if `‖D‖ < ‖p‖ ^ 2`. -/
theorem quadratic_root_pos_hasSum_iff {p q s : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    HasSum (fun k : ℕ ↦ -(2 * q / p) * (-s / p) ^ k) (2 * q / (-p - s)) ↔
      ‖trinomialDiscriminant 2 p q‖ < ‖p‖ ^ 2 := by
  have hc : -(2 * q / p) ≠ 0 := by simp [hp, hq]
  constructor
  · intro hsum
    have hmul := hsum.summable.mul_left (-(2 * q / p))⁻¹
    simp only [inv_mul_cancel_left₀ hc] at hmul
    have hnorm : ‖-s / p‖ < 1 := summable_geometric_iff_norm_lt_one.mp hmul
    rw [neg_div, norm_neg] at hnorm
    exact (quadratic_norm_div_lt_one_iff hp hs).mp hnorm
  · intro hlt
    have hnorm : ‖-s / p‖ < 1 := by
      rw [neg_div, norm_neg]
      exact (quadratic_norm_div_lt_one_iff hp hs).mpr hlt
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (-(2 * q / p))
    rwa [quadratic_geom_sum_eq_div_neg hp hq hs] at hgeom

/-- Exact `iff` convergence criterion for the geometric series of `r₋ = 2 * q / (-p + s)`:
`HasSum` holds if and only if `‖D‖ < ‖p‖ ^ 2`. -/
theorem quadratic_root_neg_hasSum_iff {p q s : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    HasSum (fun k : ℕ ↦ -(2 * q / p) * (s / p) ^ k) (2 * q / (-p + s)) ↔
      ‖trinomialDiscriminant 2 p q‖ < ‖p‖ ^ 2 := by
  have hc : -(2 * q / p) ≠ 0 := by simp [hp, hq]
  constructor
  · intro hsum
    have hmul := hsum.summable.mul_left (-(2 * q / p))⁻¹
    simp only [inv_mul_cancel_left₀ hc] at hmul
    exact (quadratic_norm_div_lt_one_iff hp hs).mp (summable_geometric_iff_norm_lt_one.mp hmul)
  · intro hlt
    have hnorm : ‖s / p‖ < 1 := (quadratic_norm_div_lt_one_iff hp hs).mpr hlt
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (-(2 * q / p))
    rwa [quadratic_geom_sum_eq_div_pos hp hq hs] at hgeom

/-- Absolute summability criterion for the quadratic root series: `Summable` of the norms holds
if and only if `‖D‖ < ‖p‖ ^ 2`. -/
theorem quadratic_series_abs_summable_iff {p q s : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q) :
    (Summable fun k : ℕ ↦ ‖-(2 * q / p) * (-s / p) ^ k‖) ↔
      ‖trinomialDiscriminant 2 p q‖ < ‖p‖ ^ 2 := by
  have hc : ‖-(2 * q / p)‖ ≠ 0 := norm_ne_zero_iff.mpr (by simp [hp, hq])
  have hfun : (fun k : ℕ ↦ ‖-(2 * q / p) * (-s / p) ^ k‖) =
      fun k : ℕ ↦ ‖-(2 * q / p)‖ * ‖s / p‖ ^ k := by
    ext k
    simp only [norm_mul, norm_pow, neg_div, norm_neg]
  rw [hfun]
  constructor
  · intro hs0
    have hmul := hs0.mul_left ‖-(2 * q / p)‖⁻¹
    simp only [inv_mul_cancel_left₀ hc] at hmul
    have hnorm : ‖‖s / p‖‖ < 1 := summable_geometric_iff_norm_lt_one.mp hmul
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hnorm
    exact (quadratic_norm_div_lt_one_iff hp hs).mp hnorm
  · intro hlt
    have hnorm : ‖‖s / p‖‖ < 1 := by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (quadratic_norm_div_lt_one_iff hp hs).mpr hlt
    exact (summable_geometric_of_norm_lt_one hnorm).mul_left _

/-- Explicit `tsum` formula for `r₊ = 2 * q / (-p - s)` when `‖D‖ < ‖p‖ ^ 2`. -/
theorem quadratic_root_pos_eq_tsum {p q s : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q)
    (hlt : ‖trinomialDiscriminant 2 p q‖ < ‖p‖ ^ 2) :
    2 * q / (-p - s) = -(2 * q / p) * ∑' k : ℕ, (-s / p) ^ k := by
  have hnorm : ‖-s / p‖ < 1 := by
    rw [neg_div, norm_neg]
    exact (quadratic_norm_div_lt_one_iff hp hs).mpr hlt
  rw [(hasSum_geometric_of_norm_lt_one hnorm).tsum_eq, quadratic_geom_sum_eq_div_neg hp hq hs]

/-- Explicit `tsum` formula for `r₋ = 2 * q / (-p + s)` when `‖D‖ < ‖p‖ ^ 2`. -/
theorem quadratic_root_neg_eq_tsum {p q s : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : s ^ 2 = trinomialDiscriminant 2 p q)
    (hlt : ‖trinomialDiscriminant 2 p q‖ < ‖p‖ ^ 2) :
    2 * q / (-p + s) = -(2 * q / p) * ∑' k : ℕ, (s / p) ^ k := by
  have hnorm : ‖s / p‖ < 1 := (quadratic_norm_div_lt_one_iff hp hs).mpr hlt
  rw [(hasSum_geometric_of_norm_lt_one hnorm).tsum_eq, quadratic_geom_sum_eq_div_pos hp hq hs]

end QuadraticRemark

/-! ### Discriminant parameters, Section 6 identities, and `q ^ n / p ^ n` conversions -/

section DiscriminantParameters

/-- The rational discriminant coefficient `(n - 1) ^ (n - 1) / n ^ n` over a field `K`. -/
def discCoeff {K : Type*} [Field K] (n : ℕ) : K :=
  ((n - 1 : ℕ) : K) ^ (n - 1) / (n : K) ^ n

/-- Definitional expansion of `discCoeff`. -/
theorem discCoeff_def {K : Type*} [Field K] (n : ℕ) :
    discCoeff (K := K) n = ((n - 1 : ℕ) : K) ^ (n - 1) / (n : K) ^ n := by
  unfold discCoeff
  rfl

/-- Evaluation of `discCoeff` at `n = 2`. -/
@[simp] theorem discCoeff_two {K : Type*} [Field K] : discCoeff (K := K) 2 = 1 / 4 := by
  rw [discCoeff_def]
  norm_num

/-- Evaluation of `discCoeff` at `n = 3`. -/
@[simp] theorem discCoeff_three {K : Type*} [Field K] : discCoeff (K := K) 3 = 4 / 27 := by
  rw [discCoeff_def]
  norm_num

/-- Over `ℝ`, `discCoeff n` is strictly positive for all `2 ≤ n`. -/
theorem discCoeff_pos {n : ℕ} (hn : 2 ≤ n) : 0 < discCoeff (K := ℝ) n := by
  rw [discCoeff_def]
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

/-- Over any characteristic-zero field `K`, `discCoeff n ≠ 0` for `2 ≤ n`. -/
theorem discCoeff_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    discCoeff (K := K) n ≠ 0 := by
  rw [discCoeff_def]
  have hn1 : ((n - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  positivity

/-- Parameter `η = -(n ^ n * q ^ (n - 1)) / D` from Section 3.1. -/
def etaParam {K : Type*} [Field K] (n : ℕ) (p q : K) : K :=
  -((n : K) ^ n * q ^ (n - 1)) / trinomialDiscriminant n p q

/-- Definitional expansion of `etaParam`. -/
theorem etaParam_def {K : Type*} [Field K] (n : ℕ) (p q : K) :
    etaParam n p q = -((n : K) ^ n * q ^ (n - 1)) / trinomialDiscriminant n p q := by
  unfold etaParam
  rfl

/-- Parameter `χ = -D / (n ^ n * q ^ (n - 1))` from Section 3.2. -/
def chiParam {K : Type*} [Field K] (n : ℕ) (p q : K) : K :=
  -trinomialDiscriminant n p q / ((n : K) ^ n * q ^ (n - 1))

/-- Definitional expansion of `chiParam`. -/
theorem chiParam_def {K : Type*} [Field K] (n : ℕ) (p q : K) :
    chiParam n p q = -trinomialDiscriminant n p q / ((n : K) ^ n * q ^ (n - 1)) := by
  unfold chiParam
  rfl

/-- Parameter `η̂ = (-1) ^ n * (n - 1) ^ (n - 1) * p ^ n / D` from Section 4.2. -/
def etaHatParam {K : Type*} [Field K] (n : ℕ) (p q : K) : K :=
  (-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n / trinomialDiscriminant n p q

/-- Definitional expansion of `etaHatParam`. -/
theorem etaHatParam_def {K : Type*} [Field K] (n : ℕ) (p q : K) :
    etaHatParam n p q =
      (-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n / trinomialDiscriminant n p q := by
  unfold etaHatParam
  rfl

/-- Parameter `χ̂ = D / ((-1) ^ n * (n - 1) ^ (n - 1) * p ^ n)` from Section 4.1. -/
def chiHatParam {K : Type*} [Field K] (n : ℕ) (p q : K) : K :=
  trinomialDiscriminant n p q / ((-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n)

/-- Definitional expansion of `chiHatParam`. -/
theorem chiHatParam_def {K : Type*} [Field K] (n : ℕ) (p q : K) :
    chiHatParam n p q =
      trinomialDiscriminant n p q / ((-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n) := by
  unfold chiHatParam
  rfl

/-- Fuss-Catalan argument `z = (-1) ^ n * (n ^ n * q ^ (n - 1)) / ((n - 1) ^ (n - 1) * p ^ n)`
from Sections 5 and 6. -/
def fcParam {K : Type*} [Field K] (n : ℕ) (p q : K) : K :=
  (-1 : K) ^ n * ((n : K) ^ n * q ^ (n - 1)) / (((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n)

/-- Definitional expansion of `fcParam`. -/
theorem fcParam_def {K : Type*} [Field K] (n : ℕ) (p q : K) :
    fcParam n p q =
      (-1 : K) ^ n * ((n : K) ^ n * q ^ (n - 1)) / (((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n) := by
  unfold fcParam
  rfl

/-- Inverse relation `(etaParam n p q)⁻¹ = chiParam n p q`. -/
theorem inv_etaParam {K : Type*} [Field K] (n : ℕ) (p q : K) :
    (etaParam n p q)⁻¹ = chiParam n p q := by
  rw [etaParam_def, chiParam_def, inv_div, div_neg, neg_div]

/-- Inverse relation `(chiParam n p q)⁻¹ = etaParam n p q`. -/
theorem inv_chiParam {K : Type*} [Field K] (n : ℕ) (p q : K) :
    (chiParam n p q)⁻¹ = etaParam n p q := by
  rw [← inv_etaParam, inv_inv]

/-- Inverse relation `(etaHatParam n p q)⁻¹ = chiHatParam n p q`. -/
theorem inv_etaHatParam {K : Type*} [Field K] (n : ℕ) (p q : K) :
    (etaHatParam n p q)⁻¹ = chiHatParam n p q := by
  rw [etaHatParam_def, chiHatParam_def, inv_div]

/-- Inverse relation `(chiHatParam n p q)⁻¹ = etaHatParam n p q`. -/
theorem inv_chiHatParam {K : Type*} [Field K] (n : ℕ) (p q : K) :
    (chiHatParam n p q)⁻¹ = etaHatParam n p q := by
  rw [← inv_etaHatParam, inv_inv]

/-- Even-degree invariance of `etaParam` under `p ↦ -p`. -/
theorem etaParam_even_neg_p {K : Type*} [Field K] {n : ℕ} (hn : Even n) (p q : K) :
    etaParam n (-p) q = etaParam n p q := by
  rw [etaParam_def, etaParam_def, trinomialDiscriminant_even_neg_p hn]

/-- Odd-degree invariance of `etaParam` under `q ↦ -q`. -/
theorem etaParam_odd_neg_q {K : Type*} [Field K] {n : ℕ} (hn : Odd n) (p q : K) :
    etaParam n p (-q) = etaParam n p q := by
  rcases hn with ⟨k, rfl⟩
  have heven : Even (2 * k + 1 - 1) := by simp
  rw [etaParam_def, etaParam_def, heven.neg_pow q,
    trinomialDiscriminant_odd_neg_q ⟨k, rfl⟩]

/-- Even-degree invariance of `chiParam` under `p ↦ -p`. -/
theorem chiParam_even_neg_p {K : Type*} [Field K] {n : ℕ} (hn : Even n) (p q : K) :
    chiParam n (-p) q = chiParam n p q := by
  rw [← inv_etaParam, ← inv_etaParam, etaParam_even_neg_p hn]

/-- Odd-degree invariance of `chiParam` under `q ↦ -q`. -/
theorem chiParam_odd_neg_q {K : Type*} [Field K] {n : ℕ} (hn : Odd n) (p q : K) :
    chiParam n p (-q) = chiParam n p q := by
  rw [← inv_etaParam, ← inv_etaParam, etaParam_odd_neg_q hn]

/-- Even-degree invariance of `etaHatParam` under `p ↦ -p`. -/
theorem etaHatParam_even_neg_p {K : Type*} [Field K] {n : ℕ} (hn : Even n) (p q : K) :
    etaHatParam n (-p) q = etaHatParam n p q := by
  rw [etaHatParam_def, etaHatParam_def, hn.neg_pow p, trinomialDiscriminant_even_neg_p hn]

/-- Odd-degree invariance of `etaHatParam` under `q ↦ -q`. -/
theorem etaHatParam_odd_neg_q {K : Type*} [Field K] {n : ℕ} (hn : Odd n) (p q : K) :
    etaHatParam n p (-q) = etaHatParam n p q := by
  rw [etaHatParam_def, etaHatParam_def, trinomialDiscriminant_odd_neg_q hn]

/-- Even-degree invariance of `chiHatParam` under `p ↦ -p`. -/
theorem chiHatParam_even_neg_p {K : Type*} [Field K] {n : ℕ} (hn : Even n) (p q : K) :
    chiHatParam n (-p) q = chiHatParam n p q := by
  rw [← inv_etaHatParam, ← inv_etaHatParam, etaHatParam_even_neg_p hn]

/-- Odd-degree invariance of `chiHatParam` under `q ↦ -q`. -/
theorem chiHatParam_odd_neg_q {K : Type*} [Field K] {n : ℕ} (hn : Odd n) (p q : K) :
    chiHatParam n p (-q) = chiHatParam n p q := by
  rw [← inv_etaHatParam, ← inv_etaHatParam, etaHatParam_odd_neg_q hn]

/-- Even-degree invariance of `fcParam` under `p ↦ -p`. -/
theorem fcParam_even_neg_p {K : Type*} [Field K] {n : ℕ} (hn : Even n) (p q : K) :
    fcParam n (-p) q = fcParam n p q := by
  rw [fcParam_def, fcParam_def, hn.neg_pow p]

/-- Odd-degree invariance of `fcParam` under `q ↦ -q`. -/
theorem fcParam_odd_neg_q {K : Type*} [Field K] {n : ℕ} (hn : Odd n) (p q : K) :
    fcParam n p (-q) = fcParam n p q := by
  rcases hn with ⟨k, rfl⟩
  have heven : Even (2 * k + 1 - 1) := by simp
  rw [fcParam_def, fcParam_def, heven.neg_pow q]

private lemma neg_one_pow_sq {K : Type*} [CommRing K] (n : ℕ) :
    (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma fcParam_eq_div_signed {K : Type*} [Field K] (n : ℕ) (p q : K) :
    fcParam n p q =
      ((n : K) ^ n * q ^ (n - 1)) / ((-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n) := by
  have hinv : ((-1 : K) ^ n)⁻¹ = (-1 : K) ^ n := inv_eq_of_mul_eq_one_right (neg_one_pow_sq n)
  have hdiv : ∀ x y : K, x / ((-1 : K) ^ n * y) = (-1 : K) ^ n * x / y := fun x y ↦ by
    rw [div_eq_mul_inv, mul_inv_rev, hinv, div_eq_mul_inv]
    ring
  rw [fcParam_def, mul_assoc ((-1 : K) ^ n), hdiv]

private lemma signed_term_ne_zero {K : Type*} [Field K] {n : ℕ} {p : K}
    (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0) :
    (-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0 := by
  rw [mul_assoc]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) hden

private lemma one_sub_div_eq_sub_div {K : Type*} [Field K] {A B : K} (hA : A ≠ 0) :
    1 - B / A = (A - B) / A := by
  field_simp [hA]

private lemma div_div_sub_one_eq_neg_div {K : Type*} [Field K] {A B : K}
    (hA : A ≠ 0) (hD : A - B ≠ 0) :
    (B / A) / (B / A - 1) = -B / (A - B) := by
  have hD' : B - A ≠ 0 := fun h ↦ hD (by linear_combination -h)
  field_simp [hA, hD, hD']
  ring

private lemma neg_sub_div_sub_one_eq {K : Type*} [Field K] {A B : K}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    (-(A - B) / B) / (-(A - B) / B - 1) = (A - B) / A := by
  field_simp [hA, hB]
  ring

private lemma one_sub_neg_div_eq {K : Type*} [Field K] {A B : K} (hD : A - B ≠ 0) :
    1 - (-B) / (A - B) = A / (A - B) := by
  field_simp [hD]
  ring

private lemma one_sub_chiParam_aux {K : Type*} [Field K] {A B : K} (hB : B ≠ 0) :
    1 - (-(A - B)) / B = A / B := by
  field_simp [hB]
  ring

/-- Section 6 identity (eq. 6.1): `1 - fcParam n p q = chiHatParam n p q`. -/
theorem one_sub_fcParam_eq_chiHatParam {K : Type*} [Field K] {n : ℕ} {p q : K}
    (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0) :
    1 - fcParam n p q = chiHatParam n p q := by
  rw [fcParam_eq_div_signed, chiHatParam_def, trinomialDiscriminant_def]
  exact one_sub_div_eq_sub_div (signed_term_ne_zero hden)

/-- Section 6 identity (eq. 6.2): `fcParam n p q / (fcParam n p q - 1) = etaParam n p q`. -/
theorem fcParam_div_sub_one_eq_etaParam {K : Type*} [Field K] {n : ℕ} {p q : K}
    (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0)
    (hD : trinomialDiscriminant n p q ≠ 0) :
    fcParam n p q / (fcParam n p q - 1) = etaParam n p q := by
  rw [trinomialDiscriminant_def] at hD
  rw [fcParam_eq_div_signed, etaParam_def, trinomialDiscriminant_def]
  exact div_div_sub_one_eq_neg_div (signed_term_ne_zero hden) hD

/-- Section 6 identity (eq. 6.3): `chiParam n p q / (chiParam n p q - 1) = chiHatParam n p q`. -/
theorem chiParam_div_sub_one_eq_chiHatParam {K : Type*} [Field K] {n : ℕ} {p q : K}
    (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0)
    (hB : (n : K) ^ n * q ^ (n - 1) ≠ 0) :
    chiParam n p q / (chiParam n p q - 1) = chiHatParam n p q := by
  rw [chiParam_def, chiHatParam_def, trinomialDiscriminant_def]
  exact neg_sub_div_sub_one_eq (signed_term_ne_zero hden) hB

/-- Section 6 identity (eq. 6.4): `1 - etaParam n p q = etaHatParam n p q`. -/
theorem one_sub_etaParam_eq_etaHatParam {K : Type*} [Field K] {n : ℕ} {p q : K}
    (hD : trinomialDiscriminant n p q ≠ 0) :
    1 - etaParam n p q = etaHatParam n p q := by
  rw [trinomialDiscriminant_def] at hD
  rw [etaParam_def, etaHatParam_def, trinomialDiscriminant_def]
  exact one_sub_neg_div_eq hD

/-- Conversion identity in terms of `fcParam`:
`(-1) ^ n * q ^ n / p ^ n = q * discCoeff n * fcParam n p q`. -/
theorem signed_q_pow_div_p_pow_eq_fcParam {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hn0 : (n : K) ≠ 0) {p q : K} (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0) :
    (-1 : K) ^ n * q ^ n / p ^ n = q * discCoeff n * fcParam n p q := by
  have hc1 : ((n - 1 : ℕ) : K) ^ (n - 1) ≠ 0 := left_ne_zero_of_mul hden
  have hpp : p ^ n ≠ 0 := right_ne_zero_of_mul hden
  have hnn : (n : K) ^ n ≠ 0 := pow_ne_zero n hn0
  have hqpow : q ^ n = q * q ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, pow_succ']
  rw [discCoeff_def, fcParam_def, hqpow]
  field_simp [hc1, hpp, hnn]

/-- Conversion identity (`eq:qnpn5`, `eq:qnpn6`):
`(-1) ^ n * q ^ n / p ^ n = q * discCoeff n * (1 - chiHatParam n p q)`. -/
theorem signed_q_pow_div_p_pow_eq_chiHatParam {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hn0 : (n : K) ≠ 0) {p q : K} (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0) :
    (-1 : K) ^ n * q ^ n / p ^ n =
      q * discCoeff n * (1 - chiHatParam n p q) := by
  rw [← one_sub_fcParam_eq_chiHatParam hden, sub_sub_cancel]
  exact signed_q_pow_div_p_pow_eq_fcParam hn hn0 hden

/-- Conversion identity (`eq:qnpn7`, `eq:qnpn8`):
`(-1) ^ n * q ^ n / p ^ n = q * discCoeff n * (1 - 1 / etaHatParam n p q)`. -/
theorem signed_q_pow_div_p_pow_eq_etaHatParam {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hn0 : (n : K) ≠ 0) {p q : K} (hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0) :
    (-1 : K) ^ n * q ^ n / p ^ n =
      q * discCoeff n * (1 - 1 / etaHatParam n p q) := by
  rw [one_div, inv_etaHatParam]
  exact signed_q_pow_div_p_pow_eq_chiHatParam hn hn0 hden

/-- Conversion identity (`eq:qnpn1`, `eq:qnpn2`):
`(-1) ^ n * q ^ n / p ^ n = -q * discCoeff n * (etaParam n p q / (1 - etaParam n p q))`. -/
theorem signed_q_pow_div_p_pow_eq_etaParam {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hn0 : (n : K) ≠ 0) {p q : K} (hD : trinomialDiscriminant n p q ≠ 0)
    (h1 : 1 - etaParam n p q ≠ 0) :
    (-1 : K) ^ n * q ^ n / p ^ n =
      -q * discCoeff n * (etaParam n p q / (1 - etaParam n p q)) := by
  have hA : (-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0 := by
    intro h0
    apply h1
    rw [one_sub_etaParam_eq_etaHatParam hD, etaHatParam_def, h0, zero_div]
  have hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0 := by
    rw [mul_assoc] at hA
    exact right_ne_zero_of_mul hA
  have hrat : -(etaParam n p q / (1 - etaParam n p q)) = fcParam n p q := by
    rw [one_sub_etaParam_eq_etaHatParam hD, etaParam_def, etaHatParam_def, fcParam_eq_div_signed]
    field_simp [hD, hA]
  calc
    (-1 : K) ^ n * q ^ n / p ^ n = q * discCoeff n * fcParam n p q :=
      signed_q_pow_div_p_pow_eq_fcParam hn hn0 hden
    _ = q * discCoeff n * -(etaParam n p q / (1 - etaParam n p q)) := by rw [hrat]
    _ = -q * discCoeff n * (etaParam n p q / (1 - etaParam n p q)) := by ring

/-- Conversion identity (`eq:qnpn3`, `eq:qnpn4`):
`(-1) ^ n * q ^ n / p ^ n = q * discCoeff n * (1 / (1 - chiParam n p q))`. -/
theorem signed_q_pow_div_p_pow_eq_chiParam {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {p q : K} (hB : (n : K) ^ n * q ^ (n - 1) ≠ 0) (h1 : 1 - chiParam n p q ≠ 0) :
    (-1 : K) ^ n * q ^ n / p ^ n =
      q * discCoeff n * (1 / (1 - chiParam n p q)) := by
  have hsub : 1 - chiParam n p q =
      (-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n / ((n : K) ^ n * q ^ (n - 1)) := by
    rw [chiParam_def, trinomialDiscriminant_def]
    exact one_sub_chiParam_aux hB
  have hA : (-1 : K) ^ n * ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0 := by
    intro h0
    apply h1
    rw [hsub, h0, zero_div]
  have hden : ((n - 1 : ℕ) : K) ^ (n - 1) * p ^ n ≠ 0 := by
    rw [mul_assoc] at hA
    exact right_ne_zero_of_mul hA
  have hn0 : (n : K) ≠ 0 := by
    intro hn0'
    apply hB
    rw [hn0', zero_pow (by omega), zero_mul]
  have hrat : 1 / (1 - chiParam n p q) = fcParam n p q := by
    rw [hsub, fcParam_eq_div_signed]
    field_simp [hB, hA]
  rw [hrat]
  exact signed_q_pow_div_p_pow_eq_fcParam hn hn0 hden

end DiscriminantParameters

/-! ### Cubic discriminant rational identities and regime equivalences -/

section CubicRegimes

/-- Fundamental cubic discriminant relation `4 * p ^ 3 + 27 * q ^ 2 = -D`. -/
theorem cubic_four_mul_p_cube_add_sq {R : Type*} [CommRing R] (p q : R) :
    4 * p ^ 3 + 27 * q ^ 2 = -trinomialDiscriminant 3 p q := by
  rw [trinomialDiscriminant_three_eq]
  ring

/-- Cubic Kummer shift identity `1 + D / (27 * q ^ 2) = -4 * p ^ 3 / (27 * q ^ 2)`. -/
theorem one_add_discriminant_three_div_q_sq {K : Type*} [Field K] [CharZero K] {p q : K}
    (hq : q ≠ 0) :
    1 + trinomialDiscriminant 3 p q / (27 * q ^ 2) = -4 * p ^ 3 / (27 * q ^ 2) := by
  have hden : (27 : K) * q ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)
  rw [trinomialDiscriminant_three_eq]
  field_simp [hden]
  ring

/-- Cubic Kummer shift identity `1 + D / (4 * p ^ 3) = -27 * q ^ 2 / (4 * p ^ 3)`. -/
theorem one_add_discriminant_three_div_p_cube {K : Type*} [Field K] [CharZero K] {p q : K}
    (hp : p ≠ 0) :
    1 + trinomialDiscriminant 3 p q / (4 * p ^ 3) = -27 * q ^ 2 / (4 * p ^ 3) := by
  have hden : (4 : K) * p ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)
  rw [trinomialDiscriminant_three_eq]
  field_simp [hden]
  ring

/-- Cubic Kummer shift identity `1 + 27 * q ^ 2 / D = -4 * p ^ 3 / D`. -/
theorem one_add_q_sq_div_discriminant_three {K : Type*} [Field K] {p q : K}
    (hD : trinomialDiscriminant 3 p q ≠ 0) :
    1 + 27 * q ^ 2 / trinomialDiscriminant 3 p q = -4 * p ^ 3 / trinomialDiscriminant 3 p q := by
  field_simp [hD]
  rw [trinomialDiscriminant_three_eq]
  ring

/-- Cubic Kummer shift identity `1 + 4 * p ^ 3 / D = -27 * q ^ 2 / D`. -/
theorem one_add_p_cube_div_discriminant_three {K : Type*} [Field K] {p q : K}
    (hD : trinomialDiscriminant 3 p q ≠ 0) :
    1 + 4 * p ^ 3 / trinomialDiscriminant 3 p q = -27 * q ^ 2 / trinomialDiscriminant 3 p q := by
  field_simp [hD]
  rw [trinomialDiscriminant_three_eq]
  ring

/-- Exact equivalence for the cubic regime `|D| < 27 * q ^ 2` (Section 2, item 3). -/
theorem abs_discriminant_three_lt_q_sq_iff (p q : ℝ) :
    |trinomialDiscriminant 3 p q| < 27 * q ^ 2 ↔ p < 0 ∧ -54 * q ^ 2 < 4 * p ^ 3 := by
  rw [trinomialDiscriminant_three_eq, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have hp3 : p ^ 3 < 0 := by linarith
    have hp : p < 0 := by
      by_contra hge
      push Not at hge
      linarith [pow_nonneg hge 3]
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hlow⟩
    have hp3 : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp
    constructor <;> linarith

/-- Necessity of `p < 0` in the regime `|D| < |4 * p ^ 3|` (Appendix B). -/
theorem p_neg_of_abs_discriminant_three_lt_p_cube {p q : ℝ}
    (hlt : |trinomialDiscriminant 3 p q| < |4 * p ^ 3|) : p < 0 := by
  by_contra hge
  push Not at hge
  have hp3 : 0 ≤ 4 * p ^ 3 := by positivity
  have hD : 0 ≤ 4 * p ^ 3 + 27 * q ^ 2 := by positivity
  rw [trinomialDiscriminant_three_eq, abs_neg, abs_of_nonneg hD, abs_of_nonneg hp3] at hlt
  linarith [sq_nonneg q]

/-- Exact equivalence for the cubic regime `|D| < |4 * p ^ 3|` when `q ≠ 0`
(repairing the claim in Section 2, item 3). -/
theorem abs_discriminant_three_lt_p_cube_iff {p q : ℝ} (hq : q ≠ 0) :
    |trinomialDiscriminant 3 p q| < |4 * p ^ 3| ↔ p < 0 ∧ 8 * p ^ 3 < -27 * q ^ 2 := by
  have hq2 : 0 < 27 * q ^ 2 := by positivity
  constructor
  · intro hlt
    have hp : p < 0 := p_neg_of_abs_discriminant_three_lt_p_cube hlt
    have hp3 : 4 * p ^ 3 < 0 := by
      have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp
      linarith
    rw [trinomialDiscriminant_three_eq, abs_of_neg hp3, abs_lt] at hlt
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, h8⟩
    have hp3 : 4 * p ^ 3 < 0 := by
      have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp
      linarith
    rw [trinomialDiscriminant_three_eq, abs_of_neg hp3, abs_lt]
    constructor <;> linarith

/-- Necessity of `D < 0` in the regime `|D| > |4 * p ^ 3|` (Section 2, item 2). -/
theorem discriminant_three_neg_of_p_cube_lt_abs {p q : ℝ}
    (hlt : |4 * p ^ 3| < |trinomialDiscriminant 3 p q|) :
    trinomialDiscriminant 3 p q < 0 := by
  by_contra hge
  push Not at hge
  have hDeq : trinomialDiscriminant 3 p q = -(4 * p ^ 3 + 27 * q ^ 2) :=
    trinomialDiscriminant_three_eq p q
  have hsum : 4 * p ^ 3 + 27 * q ^ 2 ≤ 0 := by linarith
  have hp3 : 4 * p ^ 3 ≤ 0 := by linarith [sq_nonneg q]
  have hAbsD : |trinomialDiscriminant 3 p q| = -(4 * p ^ 3 + 27 * q ^ 2) := by
    rw [abs_of_nonneg hge, hDeq]
  have hAbsP : |4 * p ^ 3| = -(4 * p ^ 3) := abs_of_nonpos hp3
  linarith [sq_nonneg q]

/-- Exact equivalence for the cubic regime `|D| > |4 * p ^ 3|` when `q ≠ 0`
(Section 2, items 2 and 3). -/
theorem p_cube_lt_abs_discriminant_three_iff {p q : ℝ} (hq : q ≠ 0) :
    |4 * p ^ 3| < |trinomialDiscriminant 3 p q| ↔
      trinomialDiscriminant 3 p q < 0 ∧ -27 * q ^ 2 < 8 * p ^ 3 := by
  have hq2 : 0 < 27 * q ^ 2 := by positivity
  have hDeq := trinomialDiscriminant_three_eq p q
  constructor
  · intro hlt
    have hD := discriminant_three_neg_of_p_cube_lt_abs hlt
    have hAbsD : |trinomialDiscriminant 3 p q| = 4 * p ^ 3 + 27 * q ^ 2 := by
      rw [abs_of_neg hD, hDeq]; ring
    refine ⟨hD, ?_⟩
    rcases le_or_gt 0 p with hp | hp
    · have : 0 ≤ p ^ 3 := pow_nonneg hp 3
      linarith
    · have hp3 : 4 * p ^ 3 < 0 := by
        have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp
        linarith
      have hAbsP : |4 * p ^ 3| = -(4 * p ^ 3) := abs_of_neg hp3
      linarith
  · rintro ⟨hD, h8⟩
    have hAbsD : |trinomialDiscriminant 3 p q| = 4 * p ^ 3 + 27 * q ^ 2 := by
      rw [abs_of_neg hD, hDeq]; ring
    rcases le_or_gt 0 p with hp | hp
    · have hAbsP : |4 * p ^ 3| = 4 * p ^ 3 := abs_of_nonneg (by positivity)
      linarith
    · have hp3 : 4 * p ^ 3 < 0 := by
        have : p ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hp
        linarith
      have hAbsP : |4 * p ^ 3| = -(4 * p ^ 3) := abs_of_neg hp3
      linarith

/-- When `0 < p` and `q ≠ 0`, `D < 0` and `|D|` strictly exceeds both `27 * q ^ 2` and
`|4 * p ^ 3|` (so neither small-discriminant series converges, Section 2, item 3). -/
theorem cubic_regime_of_p_pos {p q : ℝ} (hp : 0 < p) (hq : q ≠ 0) :
    ¬(|trinomialDiscriminant 3 p q| < 27 * q ^ 2) ∧
      ¬(|trinomialDiscriminant 3 p q| < |4 * p ^ 3|) ∧
      27 * q ^ 2 < |trinomialDiscriminant 3 p q| ∧
      |4 * p ^ 3| < |trinomialDiscriminant 3 p q| ∧
      trinomialDiscriminant 3 p q < 0 := by
  have hp3 : 0 < 4 * p ^ 3 := by positivity
  have hq2 : 0 < 27 * q ^ 2 := by positivity
  have hD : trinomialDiscriminant 3 p q < 0 := by
    rw [trinomialDiscriminant_three_eq]
    linarith
  have hAbs : |trinomialDiscriminant 3 p q| = 4 * p ^ 3 + 27 * q ^ 2 := by
    rw [trinomialDiscriminant_three_eq, abs_neg, abs_of_pos (by linarith)]
  have hPabs : |4 * p ^ 3| = 4 * p ^ 3 := abs_of_pos hp3
  refine ⟨?_, ?_, ?_, ?_, hD⟩ <;> linarith

end CubicRegimes

end Papers.arxiv_2606_23750
