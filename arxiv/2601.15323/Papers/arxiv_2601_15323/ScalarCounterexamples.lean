module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.OrderSixConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Scalar 6th-Order Error-Polynomial Counterexamples for `arXiv:2601.15323v1`

This module formalizes two explicit polynomial counterexamples demonstrating the discrepancy in
the leading 6th-order error-equation coefficient printed in Section 3, Theorem 1 of
`arXiv:2601.15323v1` (lines 169 and 350):

* `paperStatedScalarCoeff6 a₂ a₃ a₄`: the scalar specialization of the paper's stated coefficient
  `(9 a₃ a₂ + (4 / 3) a₂^3 - (34 / 3) a₂ a₃ - (3 / 4) a₂^3 a₃ - (2 / 3) a₄ - 6 a₃) *`
  `(a₃ + (3 / 4) a₂^2 a₃)`.
* `not_hasErrorEquation_six_zero_counterexample1DQuad`: for `f(x) = x + x^2`
  (`a₂ = 1, a₃ = 0, a₄ = 0`), `paperStatedScalarCoeff6 1 0 0 = 0`, whereas `scalarParhiGuptaIter`
  starting at `1 / 8` converges to `0` with non-vanishing 6th-order error
  (`¬ HasErrorEquation ... 0 6 0`), matching the true coefficient
  `a₂^5 - 2 * a₂^3 * a₃ - (5 / 4) * a₂ * a₃^2 = 1 ≠ 0`.
* `not_hasErrorEquation_paperStated_counterexample1DCubic`: for `f(x) = x + x^3`
  (`a₂ = 0, a₃ = 1, a₄ = 0`), `paperStatedScalarCoeff6 0 1 0 = -6`, whereas `scalarParhiGuptaIter`
  starting at `1 / 8` satisfies the 6th-order error equation with `L = 0` (order `7`, matching the
  true coefficient `0`) and therefore does **not** satisfy the error equation with `-6`.
-/

@[expose] public section

namespace Papers.arxiv_2601_15323

open Filter Topology

noncomputable section

section Counterexample1D

/-- The scalar specialization of the 6th-order leading error coefficient stated in Theorem 1
(`arXiv:2601.15323v1`, lines 169 and 350):
$$(9 a_3 a_2 + \tfrac{4}{3} a_2^3 - \tfrac{34}{3} a_2 a_3 - \tfrac{3}{4} a_2^3 a_3
    - \tfrac{2}{3} a_4 - 6 a_3)(a_3 + \tfrac{3}{4} a_2^2 a_3).$$ -/
def paperStatedScalarCoeff6 (a₂ a₃ a₄ : ℝ) : ℝ :=
  (9 * a₃ * a₂ + (4 / 3 : ℝ) * a₂ ^ 3 - (34 / 3 : ℝ) * a₂ * a₃ -
      (3 / 4 : ℝ) * a₂ ^ 3 * a₃ - (2 / 3 : ℝ) * a₄ - 6 * a₃) *
    (a₃ + (3 / 4 : ℝ) * a₂ ^ 2 * a₃)

/-- Unfolding lemma for `paperStatedScalarCoeff6`. -/
theorem paperStatedScalarCoeff6_def (a₂ a₃ a₄ : ℝ) :
    paperStatedScalarCoeff6 a₂ a₃ a₄ =
      (9 * a₃ * a₂ + (4 / 3 : ℝ) * a₂ ^ 3 - (34 / 3 : ℝ) * a₂ * a₃ -
          (3 / 4 : ℝ) * a₂ ^ 3 * a₃ - (2 / 3 : ℝ) * a₄ - 6 * a₃) *
        (a₃ + (3 / 4 : ℝ) * a₂ ^ 2 * a₃) := rfl

/-- For `f(x) = x + x^2` (`a₂ = 1, a₃ = 0, a₄ = 0`), `paperStatedScalarCoeff6` vanishes. -/
theorem paperStatedScalarCoeff6_quad : paperStatedScalarCoeff6 1 0 0 = 0 := by
  norm_num [paperStatedScalarCoeff6]

/-- For `f(x) = x + x^3` (`a₂ = 0, a₃ = 1, a₄ = 0`), `paperStatedScalarCoeff6` equals `-6`. -/
theorem paperStatedScalarCoeff6_cubic : paperStatedScalarCoeff6 0 1 0 = -6 := by
  norm_num [paperStatedScalarCoeff6]

/-- Quadratic scalar test function `f(x) = x + x^2` (`a₂ = 1, a₃ = 0, a₄ = 0`). -/
def counterexample1DQuad (x : ℝ) : ℝ := x + x ^ 2

/-- Unfolding lemma for `counterexample1DQuad`. -/
theorem counterexample1DQuad_def (x : ℝ) : counterexample1DQuad x = x + x ^ 2 := rfl

private lemma deriv_counterexample1DQuad (x : ℝ) : deriv counterexample1DQuad x = 1 + 2 * x := by
  have hd := (hasDerivAt_id x).add (hasDerivAt_pow 2 x)
  rw [show counterexample1DQuad = id + fun z : ℝ ↦ z ^ 2 from rfl, hd.deriv]; ring

/-- Exact rational expression for `scalarParhiGuptaStep counterexample1DQuad t` whenever
`1 + 2 * t ≠ 0`:
`scalarParhiGuptaStep counterexample1DQuad t =
  t ^ 6 / ((1 + 2 * t) * (1 + 3 * t + 3 * t ^ 2) * (1 + t + t ^ 2))`. -/
theorem scalarParhiGuptaStep_counterexample1DQuad {t : ℝ} (ht : 1 + 2 * t ≠ 0) :
    scalarParhiGuptaStep counterexample1DQuad t =
      t ^ 6 / ((1 + 2 * t) * (1 + 3 * t + 3 * t ^ 2) * (1 + t + t ^ 2)) := by
  have ht' : 1 + t * 2 ≠ 0 := by rwa [mul_comm t 2]
  have hq1 : 1 + 3 * t + 3 * t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (t + 1 / 2)]
  have hq2 : 1 + t + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (t + 1 / 2)]
  rw [scalarParhiGuptaStep_def]; dsimp only; rw [deriv_counterexample1DQuad]
  have hy : t - counterexample1DQuad t / (1 + 2 * t) = t ^ 2 / (1 + 2 * t) := by
    dsimp only [counterexample1DQuad]
    field_simp [ht, ht']; ring
  rw [hy, deriv_counterexample1DQuad]
  have hd_mid : 1 + 2 * (t ^ 2 / (1 + 2 * t)) = (1 + 2 * t + 2 * t ^ 2) / (1 + 2 * t) := by
    field_simp [ht, ht']
  have h2q : 1 + 2 * t + (1 + 2 * t + 2 * t ^ 2) / (1 + 2 * t) =
      2 * (1 + 3 * t + 3 * t ^ 2) / (1 + 2 * t) := by
    field_simp [ht, ht']; ring
  have hq1' : 1 + t * 3 + t ^ 2 * 3 ≠ 0 := by nlinarith [sq_nonneg (t + 1 / 2)]
  have hz : t - 2 * counterexample1DQuad t /
      (1 + 2 * t + (1 + 2 * (t ^ 2 / (1 + 2 * t)))) =
      t ^ 3 / (1 + 3 * t + 3 * t ^ 2) := by
    rw [hd_mid, h2q]; dsimp only [counterexample1DQuad]
    field_simp [ht, ht', hq1, hq1']; ring
  have hd_last : 3 * ((1 + 2 * t + 2 * t ^ 2) / (1 + 2 * t)) - (1 + 2 * t) =
      2 * (1 + t + t ^ 2) / (1 + 2 * t) := by
    field_simp [ht, ht']; ring
  have hprod_eq : (1 + 2 * t + (1 + 2 * t + 2 * t ^ 2) / (1 + 2 * t)) /
      (2 * (1 + t + t ^ 2) / (1 + 2 * t)) =
      (1 + 3 * t + 3 * t ^ 2) / (1 + t + t ^ 2) := by
    rw [h2q]; field_simp [ht, ht', hq2]
  rw [hz, hd_mid, hd_last, hprod_eq]
  dsimp only [counterexample1DQuad]
  field_simp [ht, ht', hq1, hq1', hq2]; ring

/-- Lower bound `scalarParhiGuptaStep counterexample1DQuad t ≥ (1 / 4) * t ^ 6` for
`0 < t ≤ 1 / 4`. -/
theorem scalarParhiGuptaStep_counterexample1DQuad_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    scalarParhiGuptaStep counterexample1DQuad t ≥ (1 / 4) * t ^ 6 := by
  rw [scalarParhiGuptaStep_counterexample1DQuad (by linarith)]
  have hden_pos : 0 < (1 + 2 * t) * (1 + 3 * t + 3 * t ^ 2) * (1 + t + t ^ 2) := by positivity
  have g1 : 1 + 2 * t ≤ 3 / 2 := by linarith
  have g2 : 1 + 3 * t + 3 * t ^ 2 ≤ 2 := by nlinarith [sq_nonneg t]
  have g3 : 1 + t + t ^ 2 ≤ 4 / 3 := by nlinarith [sq_nonneg t]
  have g12 : (1 + 2 * t) * (1 + 3 * t + 3 * t ^ 2) ≤ 3 := by nlinarith
  have hden_le : (1 + 2 * t) * (1 + 3 * t + 3 * t ^ 2) * (1 + t + t ^ 2) ≤ 4 := by nlinarith
  rw [ge_iff_le, le_div_iff₀ hden_pos]; nlinarith [pow_pos ht0 6]

/-- Starting from `x₀ = 1 / 8`, `scalarParhiGuptaIter counterexample1DQuad (1 / 8)` converges to
`0`, yet does **not** satisfy the 6th-order error equation with `L = 0` (even though
`paperStatedScalarCoeff6 1 0 0 = 0`). -/
theorem not_hasErrorEquation_six_zero_counterexample1DQuad :
    Tendsto (scalarParhiGuptaIter counterexample1DQuad (1 / 8)) atTop (𝓝 0) ∧
      ¬ HasErrorEquation (scalarParhiGuptaIter counterexample1DQuad (1 / 8)) 0 6 0 := by
  have hstep_bounds : ∀ t : ℝ, 0 < t → t ≤ 1 / 8 →
      0 < scalarParhiGuptaStep counterexample1DQuad t ∧
        scalarParhiGuptaStep counterexample1DQuad t ≤ (1 / 2) * t := by
    intro t ht0 ht1; rw [scalarParhiGuptaStep_counterexample1DQuad (by linarith)]
    have f12 : 1 ≤ (1 + 2 * t) * (1 + 3 * t + 3 * t ^ 2) := by nlinarith [sq_nonneg t]
    have hden_ge : 1 ≤ (1 + 2 * t) * (1 + 3 * t + 3 * t ^ 2) * (1 + t + t ^ 2) := by
      nlinarith [sq_nonneg t]
    refine ⟨div_pos (pow_pos ht0 6) (by linarith), ?_⟩; rw [div_le_iff₀ (by linarith)]
    have ht6 : t ^ 6 ≤ (1 / 2) * t := by nlinarith [pow_pos ht0 5]
    nlinarith [pow_pos ht0 6]
  have hinv : ∀ k : ℕ,
      0 < scalarParhiGuptaIter counterexample1DQuad (1 / 8) k ∧
        scalarParhiGuptaIter counterexample1DQuad (1 / 8) k ≤ (1 / 2 : ℝ) ^ k * (1 / 8) := by
    intro k; induction k with
    | zero => simp only [scalarParhiGuptaIter_zero, pow_zero, one_mul]; norm_num
    | succ k ih =>
      have hk_le8 : scalarParhiGuptaIter counterexample1DQuad (1 / 8) k ≤ 1 / 8 := by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
      obtain ⟨hpos, hle⟩ := hstep_bounds _ ih.1 hk_le8
      rw [scalarParhiGuptaIter_succ]
      refine ⟨hpos, hle.trans (by rw [pow_succ]; nlinarith [ih.2])⟩
  have hlim : Tendsto (scalarParhiGuptaIter counterexample1DQuad (1 / 8)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hinv k).1.le) (fun k ↦ (hinv k).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (1 / 8 : ℝ)
  refine ⟨hlim, ?_⟩
  intro herr; obtain ⟨C, _, hC⟩ := herr.2.exists_nonneg
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (hC.bound.and ((hlim.const_mul C).eventually
      (Iio_mem_nhds (by norm_num : C * 0 < 1 / 4))))
  obtain ⟨hk_bigO, hkC⟩ := hk k le_rfl
  set xk := scalarParhiGuptaIter counterexample1DQuad (1 / 8) k
  have hk_pos : 0 < xk := (hinv k).1
  have hk1_pos : 0 < scalarParhiGuptaIter counterexample1DQuad (1 / 8) (k + 1) := (hinv (k + 1)).1
  have hk_le4 : xk ≤ 1 / 4 := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith [(hinv k).2]
  have hge := scalarParhiGuptaStep_counterexample1DQuad_ge hk_pos hk_le4
  rw [← scalarParhiGuptaIter_succ] at hge
  simp only [approxError_apply, sub_zero, zero_apply] at hk_bigO
  change ‖scalarParhiGuptaIter counterexample1DQuad (1 / 8) (k + 1)‖ ≤
    C * ‖‖xk‖ ^ (6 + 1)‖ at hk_bigO
  simp only [Real.norm_eq_abs, abs_of_pos hk1_pos, abs_of_pos hk_pos] at hk_bigO
  rw [pow_succ, abs_of_pos (mul_pos (pow_pos hk_pos 6) hk_pos)] at hk_bigO
  have h14 : (1 / 4) * xk ^ 6 ≤ (C * xk) * xk ^ 6 := by nlinarith
  have hcontra : 1 / 4 ≤ C * xk := le_of_mul_le_mul_right h14 (pow_pos hk_pos 6)
  linarith

/-- Cubic scalar test function `f(x) = x + x^3` (`a₂ = 0, a₃ = 1, a₄ = 0`). -/
def counterexample1DCubic (x : ℝ) : ℝ := x + x ^ 3

/-- Unfolding lemma for `counterexample1DCubic`. -/
theorem counterexample1DCubic_def (x : ℝ) : counterexample1DCubic x = x + x ^ 3 := rfl

private lemma deriv_counterexample1DCubic (x : ℝ) :
    deriv counterexample1DCubic x = 1 + 3 * x ^ 2 := by
  have hd := (hasDerivAt_id x).add (hasDerivAt_pow 3 x)
  rw [show counterexample1DCubic = id + fun z : ℝ ↦ z ^ 3 from rfl, hd.deriv]; ring

/-- Exact rational expression for `scalarParhiGuptaStep counterexample1DCubic t` for every
`t : ℝ`. -/
theorem scalarParhiGuptaStep_counterexample1DCubic (t : ℝ) :
    scalarParhiGuptaStep counterexample1DCubic t =
      t ^ 7 * (-18 - 304 * t ^ 2 - 2286 * t ^ 4 - 9612 * t ^ 6 - 22446 * t ^ 8 -
          25272 * t ^ 10 - 5778 * t ^ 12 + 12852 * t ^ 14) /
        ((2 + 15 * t ^ 2 + 36 * t ^ 4 + 39 * t ^ 6) ^ 2 * (1 + 3 * t ^ 2) *
          (2 + 9 * t ^ 2 + 9 * t ^ 6)) := by
  have hd0 : 1 + 3 * t ^ 2 ≠ 0 := by positivity
  have hq1 : (2 + 15 * t ^ 2 + 36 * t ^ 4 + 39 * t ^ 6) ^ 2 ≠ 0 := by positivity
  have hq2 : 2 + 9 * t ^ 2 + 9 * t ^ 6 ≠ 0 := by positivity
  rw [scalarParhiGuptaStep_def]; dsimp only; rw [deriv_counterexample1DCubic]
  have hy : t - counterexample1DCubic t / (1 + 3 * t ^ 2) = 2 * t ^ 3 / (1 + 3 * t ^ 2) := by
    dsimp only [counterexample1DCubic]
    field_simp [hd0]; ring
  rw [hy, deriv_counterexample1DCubic]
  have hd_mid : 1 + 3 * (2 * t ^ 3 / (1 + 3 * t ^ 2)) ^ 2 =
      (1 + 6 * t ^ 2 + 9 * t ^ 4 + 12 * t ^ 6) / (1 + 3 * t ^ 2) ^ 2 := by
    field_simp [hd0]; ring
  have hz : t - 2 * counterexample1DCubic t /
      (1 + 3 * t ^ 2 + (1 + 3 * (2 * t ^ 3 / (1 + 3 * t ^ 2)) ^ 2)) =
      t ^ 3 * (1 + 6 * t ^ 2 + 21 * t ^ 4) / (2 + 15 * t ^ 2 + 36 * t ^ 4 + 39 * t ^ 6) := by
    rw [hd_mid]; dsimp only [counterexample1DCubic]
    field_simp [hd0, hq1]; ring
  rw [hz, hd_mid]
  dsimp only [counterexample1DCubic]
  have hd_last : 3 * ((1 + 6 * t ^ 2 + 9 * t ^ 4 + 12 * t ^ 6) / (1 + 3 * t ^ 2) ^ 2) -
      (1 + 3 * t ^ 2) =
      (2 + 9 * t ^ 2 + 9 * t ^ 6) / (1 + 3 * t ^ 2) ^ 2 := by
    field_simp [hd0]; ring
  rw [hd_last]
  field_simp [hd0, hq1, hq2]; ring

private lemma counterexample1DCubic_num_neg {t : ℝ} (ht : |t| ≤ 1 / 4) :
    t ^ 2 ≤ 1 / 16 ∧
      -18 - 304 * t ^ 2 - 2286 * t ^ 4 - 9612 * t ^ 6 - 22446 * t ^ 8 -
        25272 * t ^ 10 - 5778 * t ^ 12 + 12852 * t ^ 14 < 0 := by
  have ht2 : t ^ 2 ≤ 1 / 16 := by
    have : |t| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at this; linarith
  have ht14 : t ^ 14 ≤ t ^ 2 := by
    have : (t ^ 2) ^ 7 ≤ (t ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg t) (by linarith) (by omega)
    linarith [show (t ^ 2) ^ 7 = t ^ 14 by ring, show (t ^ 2) ^ 1 = t ^ 2 by ring]
  refine ⟨ht2, ?_⟩
  nlinarith only [sq_nonneg t, ht14, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3),
    sq_nonneg (t ^ 4), sq_nonneg (t ^ 5), sq_nonneg (t ^ 6)]

/-- Upper bound `|scalarParhiGuptaStep counterexample1DCubic t| ≤ 4 * |t| ^ 7` for all
`|t| ≤ 1 / 4`. -/
theorem abs_scalarParhiGuptaStep_counterexample1DCubic_le {t : ℝ} (ht : |t| ≤ 1 / 4) :
    |scalarParhiGuptaStep counterexample1DCubic t| ≤ 4 * |t| ^ 7 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [scalarParhiGuptaStep_counterexample1DCubic]
  obtain ⟨ht2, hnum_neg⟩ := counterexample1DCubic_num_neg ht
  rw [scalarParhiGuptaStep_counterexample1DCubic, abs_div, abs_mul, abs_pow]
  set num := -18 - 304 * t ^ 2 - 2286 * t ^ 4 - 9612 * t ^ 6 - 22446 * t ^ 8 -
    25272 * t ^ 10 - 5778 * t ^ 12 + 12852 * t ^ 14
  set den := (2 + 15 * t ^ 2 + 36 * t ^ 4 + 39 * t ^ 6) ^ 2 * (1 + 3 * t ^ 2) *
    (2 + 9 * t ^ 2 + 9 * t ^ 6)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hden_ge : 8 + 180 * t ^ 2 ≤ den := by
    dsimp only [den]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3),
      sq_nonneg (t ^ 4), sq_nonneg (t ^ 5), sq_nonneg (t ^ 6)]
  have hnum_le : |num| ≤ 32 + 720 * t ^ 2 := by
    rw [abs_of_neg hnum_neg]; dsimp only [num]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3), sq_nonneg (t ^ 4),
      sq_nonneg (t ^ 5), sq_nonneg (t ^ 6), sq_nonneg (t ^ 7)]
  have hnum_le_den : |num| ≤ 4 * den := by linarith
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc |t| ^ 7 * |num|
      ≤ |t| ^ 7 * (4 * den) := mul_le_mul_of_nonneg_left hnum_le_den (by positivity)
    _ = 4 * |t| ^ 7 * den := by ring

private lemma scalarParhiGuptaStep_counterexample1DCubic_ne_zero {t : ℝ}
    (ht0 : t ≠ 0) (ht1 : |t| ≤ 1 / 4) :
    scalarParhiGuptaStep counterexample1DCubic t ≠ 0 := by
  rw [scalarParhiGuptaStep_counterexample1DCubic]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 7 ht0) (counterexample1DCubic_num_neg ht1).2.ne)
    (by positivity)

private lemma iter_counterexample1DCubic_eighth_bounds (k : ℕ) :
    scalarParhiGuptaIter counterexample1DCubic (1 / 8) k ≠ 0 ∧
      |scalarParhiGuptaIter counterexample1DCubic (1 / 8) k| ≤ (1 / 2 : ℝ) ^ k * (1 / 8) := by
  induction k with
  | zero => simp [scalarParhiGuptaIter_zero]
  | succ k ih =>
    set xk := scalarParhiGuptaIter counterexample1DCubic (1 / 8) k
    have hk4 : |xk| ≤ 1 / 4 := by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith [ih.2]
    have hstep := abs_scalarParhiGuptaStep_counterexample1DCubic_le hk4
    rw [scalarParhiGuptaIter_succ]
    refine ⟨scalarParhiGuptaStep_counterexample1DCubic_ne_zero ih.1 hk4, ?_⟩
    have hsmall : 4 * |xk| ^ 6 ≤ 1 / 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hk4 6; linarith
    rw [show |xk| ^ 7 = |xk| ^ 6 * |xk| by ring] at hstep
    rw [pow_succ]; nlinarith only [hstep, hsmall, ih.2, abs_nonneg xk]

/-- Starting from `x₀ = 1 / 8`, `scalarParhiGuptaIter counterexample1DCubic (1 / 8)` satisfies the
6th-order error equation with vanishing 6th-order operator `L = 0`. -/
theorem hasErrorEquation_six_zero_counterexample1DCubic :
    HasErrorEquation (scalarParhiGuptaIter counterexample1DCubic (1 / 8)) 0 6 0 := by
  refine ⟨?_, Asymptotics.IsBigO.of_bound 4 (Eventually.of_forall fun k ↦ ?_)⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using (iter_counterexample1DCubic_eighth_bounds k).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (1 / 8 : ℝ)
  · have hk4 : |scalarParhiGuptaIter counterexample1DCubic (1 / 8) k| ≤ 1 / 4 := by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [(iter_counterexample1DCubic_eighth_bounds k).2]
    simpa [approxError_apply, sub_zero, scalarParhiGuptaIter_succ, Real.norm_eq_abs] using
      abs_scalarParhiGuptaStep_counterexample1DCubic_le hk4

/-- Starting from `x₀ = 1 / 8`, `scalarParhiGuptaIter counterexample1DCubic (1 / 8)` does **not**
satisfy the 6th-order error equation with the paper's stated coefficient
`paperStatedScalarCoeff6 0 1 0 = -6`. -/
theorem not_hasErrorEquation_paperStated_counterexample1DCubic :
    ¬ HasErrorEquation (scalarParhiGuptaIter counterexample1DCubic (1 / 8)) 0 6
      ((paperStatedScalarCoeff6 0 1 0) • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 6) ℝ) := by
  intro hpaper
  have hord7 : ConvergesOfOrder (scalarParhiGuptaIter counterexample1DCubic (1 / 8)) 0 7 := by
    obtain ⟨C, _, hC⟩ := hasErrorEquation_six_zero_counterexample1DCubic.2.exists_nonneg
    refine convergesOfOrder_of_eventually_norm_le (C := C)
      hasErrorEquation_six_zero_counterexample1DCubic.1 ?_
    filter_upwards [hC.bound] with k hk
    simpa [approxError_apply, sub_zero, zero_apply] using hk
  have hval := congrArg (fun L ↦ L (fun _ ↦ (1 : ℝ))) (hpaper.eq_zero_of_convergesOfOrder_succ
    hord7
    (Eventually.of_forall fun k ↦ (iter_counterexample1DCubic_eighth_bounds k).1))
  simp [paperStatedScalarCoeff6_cubic] at hval

end Counterexample1D
end
end Papers.arxiv_2601_15323
