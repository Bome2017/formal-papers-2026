module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Separable Critical Points of the Dirichlet Energy: Example 1

This module formalizes the first explicit doubly periodic harmonic graph `Σ₁` of Rafael López's
paper *Separable surfaces that are critical points of the Dirichlet energy* (`arXiv:2605.13033`).

## Main declarations

* `Papers.arxiv_2605_13033.x₀` (`x₀_def`, `x₀_mem_Ioo`): the fundamental quarter-period
  `(1 / √2) * K(1 / √2) ∈ (1, 2)`.
* `Papers.arxiv_2605_13033.f₁` (`f₁_def`), `Papers.arxiv_2605_13033.g₁` (`g₁_def`): the smooth
  periodic solutions `f₁(x) = g₁(x) = arcsin ((1 / √2) * sn(√2 x, 1 / √2))` of
  `(f')² = cos (2 f)` with `f(0) = 0`.
* `Papers.arxiv_2605_13033.h₁` (`h₁_def`, `sin_h₁`): `h₁(z) = arcsin (tanh (√2 z))`, solving
  `(h')² = 1 + cos (2 h)`.
* `Papers.arxiv_2605_13033.poleSet₁` (`mem_poleSet₁_iff`): the discrete closed singular lattice
  of points where `|f₁(x) + f₁(y)| = π / 2`.
* `Papers.arxiv_2605_13033.z₁` (`z₁_def`): the explicit height function
  `z₁(x, y) = -(1 / √2) * artanh (sin (f₁(x) + f₁(y)))`, satisfying
  `f₁(x) + f₁(y) + h₁(z₁(x, y)) = 0` and `HarmonicOnNhd z₁ poleSet₁ᶜ`.
* Doubly periodic invariance (`z₁_add_period_x`, `z₁_add_period_y`, `linearIndependent_periods₁`),
  `180°` rotational symmetries about the corrected horizontal lines `L_m` and `L^m`, reflection
  symmetries across the vertical planes `{x = (2m - 1)x₀}` and `{y = (2m - 1)x₀}`
  (`z₁_reflect_x`, `z₁_reflect_y`), and the explicit counterexample `not_mem_sigma₁_literal_L0`.

## Source correspondence

* Section 5.1, lines 488–544 (equations `\eqref{ex1}` and Proposition on lines 536–538).

## Formalization Notes

* On line 520, the paper writes the two families of horizontal lines as
  `L_m := {(x, -x + 4m, 0)}` and `L^m := {(x, x + 4m - 2, 0)}`, omitting the quarter-period factor
  `x₀`. The true horizontal lines contained in `Σ₁` are `L_m : x + y = 4 m x₀, z = 0` and
  `L^m : y - x = (4 m - 2) x₀, z = 0`. Theorem `not_mem_sigma₁_literal_L0` proves that at
  `(11 / 10, -9 / 10, 0)` on the literal line `{(x, x - 2, 0)}`, both coordinates lie in
  `(-x₀, x₀)` yet `f₁(11 / 10) + f₁(-9 / 10) + h₁(0) ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_13033

open Real TauCeti.Real Filter Set
open scoped ContDiff Topology

/-! ### Auxiliary lemmas for `1 / √2` and Jacobi elliptic smoothness -/

private lemma one_div_sqrt_two_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  simp

private lemma one_div_sqrt_two_sq_lt_one : (1 / √2 : ℝ) ^ 2 < 1 := by
  rw [one_div_sqrt_two_sq]
  norm_num

private lemma one_div_sqrt_two_pos : (0 : ℝ) < 1 / √2 := by
  positivity

private lemma one_div_sqrt_two_lt_one : (1 / √2 : ℝ) < 1 := by
  rw [div_lt_one (by positivity)]
  calc
    (1 : ℝ) = √1 := sqrt_one.symm
    _ < √2 := sqrt_lt_sqrt zero_le_one (by norm_num)

private lemma contDiff_jacobiElliptic_nat {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) :
    ContDiff ℝ n (jacobiSn k) ∧ ContDiff ℝ n (jacobiCn k) ∧ ContDiff ℝ n (jacobiDn k) := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.2 (continuous_jacobiSn k),
      contDiff_zero.2 (continuous_jacobiCn k),
      contDiff_zero.2 (continuous_jacobiDn k)⟩
  | succ n ih =>
    rcases ih with ⟨hsn, hcn, hdn⟩
    have hdsn : deriv (jacobiSn k) = fun u ↦ jacobiCn k u * jacobiDn k u :=
      funext fun u ↦ (hasDerivAt_jacobiSn hk u).deriv
    have hdcn : deriv (jacobiCn k) = fun u ↦ -jacobiSn k u * jacobiDn k u :=
      funext fun u ↦ (hasDerivAt_jacobiCn hk u).deriv
    have hddn : deriv (jacobiDn k) = fun u ↦ -k ^ 2 * jacobiSn k u * jacobiCn k u :=
      funext fun u ↦ (hasDerivAt_jacobiDn hk u).deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (hasDerivAt_jacobiSn hk u).differentiableAt,
        fun h ↦ absurd h (by simp), ?_⟩
      rw [hdsn]
      exact hcn.mul hdn
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (hasDerivAt_jacobiCn hk u).differentiableAt,
        fun h ↦ absurd h (by simp), ?_⟩
      rw [hdcn]
      exact hsn.neg.mul hdn
    · rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (hasDerivAt_jacobiDn hk u).differentiableAt,
        fun h ↦ absurd h (by simp), ?_⟩
      rw [hddn]
      exact ((contDiff_const.mul hsn).mul hcn)

private lemma contDiff_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ ∞ (jacobiSn k) :=
  contDiff_infty.2 fun n ↦ (contDiff_jacobiElliptic_nat hk n).1

private lemma contDiff_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ ∞ (jacobiCn k) :=
  contDiff_infty.2 fun n ↦ (contDiff_jacobiElliptic_nat hk n).2.1

/-! ### The quarter-period constant `x₀` -/

/-- The quarter-period constant `x₀ = (1 / √2) * K(1 / √2) ≈ 1.311`, the first positive zero
of `f₁'`. -/
def x₀ : ℝ := (1 / √2) * legendreK (1 / √2)

theorem x₀_def : x₀ = (1 / √2) * legendreK (1 / √2) := by rfl

theorem x₀_pos : 0 < x₀ :=
  mul_pos one_div_sqrt_two_pos (legendreK_pos one_div_sqrt_two_sq_lt_one)

theorem pi_div_two_sqrt_two_lt_x₀ : Real.pi / (2 * √2) < x₀ := by
  have hK : Real.pi / 2 < legendreK (1 / √2) := by
    simpa [legendreK_zero] using
      legendreK_lt_of_sq_lt (k := 0) (l := 1 / √2)
        (by rw [zero_pow two_ne_zero]; positivity) one_div_sqrt_two_sq_lt_one
  calc
    Real.pi / (2 * √2) = (1 / √2) * (Real.pi / 2) := by ring
    _ < (1 / √2) * legendreK (1 / √2) := mul_lt_mul_of_pos_left hK one_div_sqrt_two_pos
    _ = x₀ := rfl

theorem eleven_div_ten_lt_x₀ : (11 / 10 : ℝ) < x₀ := by
  have hsq : ((11 / 10 : ℝ)) ^ 2 < (Real.pi / (2 * √2)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    norm_num at hpi2 ⊢
    linarith
  have hlt : (11 / 10 : ℝ) < Real.pi / (2 * √2) :=
    (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq
  exact hlt.trans pi_div_two_sqrt_two_lt_x₀

theorem x₀_le_pi_div_two : x₀ ≤ Real.pi / 2 := by
  have hK := legendreK_le_pi_div_two_div_sqrt one_div_sqrt_two_sq_lt_one
  have hsqrt : √(1 - (1 / √2 : ℝ) ^ 2) = 1 / √2 := by
    rw [one_div_sqrt_two_sq, show (1 : ℝ) - 1 / 2 = (1 / √2) ^ 2 by simp; norm_num,
      sqrt_sq one_div_sqrt_two_pos.le]
  rw [hsqrt] at hK
  calc
    x₀ = (1 / √2) * legendreK (1 / √2) := rfl
    _ ≤ (1 / √2) * (Real.pi / 2 / (1 / √2)) := mul_le_mul_of_nonneg_left hK
      one_div_sqrt_two_pos.le
    _ = Real.pi / 2 := mul_div_cancel₀ _ one_div_sqrt_two_pos.ne'

theorem x₀_mem_Ioo : x₀ ∈ Set.Ioo (1 : ℝ) 2 :=
  ⟨by linarith [eleven_div_ten_lt_x₀], by linarith [x₀_le_pi_div_two, Real.pi_lt_four]⟩

/-! ### The functions `f₁` and `g₁` -/

/-- The separation profile `f₁(x) = arcsin ((1 / √2) * sn(√2 x, 1 / √2))`. -/
def f₁ (x : ℝ) : ℝ := Real.arcsin ((1 / √2) * jacobiSn (1 / √2) (√2 * x))

/-- The separation profile `g₁(y) = f₁(y)` for the second coordinate. -/
def g₁ (y : ℝ) : ℝ := f₁ y

theorem f₁_def (x : ℝ) :
    f₁ x = Real.arcsin ((1 / √2) * jacobiSn (1 / √2) (√2 * x)) := by rfl

theorem g₁_def (y : ℝ) : g₁ y = f₁ y := by rfl

private lemma abs_one_div_sqrt_two_mul_jacobiSn_le (u : ℝ) :
    |(1 / √2 : ℝ) * jacobiSn (1 / √2) u| ≤ 1 / √2 := by
  rw [abs_mul, abs_of_pos one_div_sqrt_two_pos, jacobiSn_def]
  exact mul_le_of_le_one_right one_div_sqrt_two_pos.le (abs_sin_le_one _)

private lemma abs_one_div_sqrt_two_mul_jacobiSn_lt_one (u : ℝ) :
    |(1 / √2 : ℝ) * jacobiSn (1 / √2) u| < 1 :=
  (abs_one_div_sqrt_two_mul_jacobiSn_le u).trans_lt one_div_sqrt_two_lt_one

theorem sin_f₁ (x : ℝ) :
    Real.sin (f₁ x) = (1 / √2) * jacobiSn (1 / √2) (√2 * x) := by
  have h := (abs_one_div_sqrt_two_mul_jacobiSn_lt_one (√2 * x)).le
  rw [f₁_def, Real.sin_arcsin (neg_le_of_abs_le h) (le_of_abs_le h)]

theorem cos_f₁ (x : ℝ) :
    Real.cos (f₁ x) = jacobiDn (1 / √2) (√2 * x) := by
  rw [f₁_def, Real.cos_arcsin, mul_pow, jacobiDn_def]

theorem f₁_mem_Icc (x : ℝ) : f₁ x ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := by
  have hle := abs_le.1 (abs_one_div_sqrt_two_mul_jacobiSn_le (√2 * x))
  have hpi4 : Real.arcsin (1 / √2) = Real.pi / 4 := by
    refine Real.arcsin_eq_of_sin_eq ?_ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.sin_pi_div_four, one_div, sqrt_div_self']
    simp
  have hneg : Real.arcsin (-(1 / √2)) = -(Real.pi / 4) := by
    rw [Real.arcsin_neg, hpi4]
  refine ⟨?_, ?_⟩
  · rw [← hneg, f₁_def]
    exact Real.arcsin_le_arcsin hle.1
  · rw [← hpi4, f₁_def]
    exact Real.arcsin_le_arcsin hle.2

theorem hasDerivAt_f₁ (x : ℝ) :
    HasDerivAt f₁ (jacobiCn (1 / √2) (√2 * x)) x := by
  have hu : HasDerivAt (fun t ↦ √2 * t) √2 x := by
    simpa using (hasDerivAt_id x).const_mul √2
  have hsn : HasDerivAt (fun t ↦ (1 / √2) * jacobiSn (1 / √2) (√2 * t))
      ((1 / √2) * (jacobiCn (1 / √2) (√2 * x) * jacobiDn (1 / √2) (√2 * x) * √2)) x :=
    ((hasDerivAt_jacobiSn one_div_sqrt_two_sq_lt_one (√2 * x)).comp x hu).const_mul (1 / √2)
  have hlt := abs_lt.1 (abs_one_div_sqrt_two_mul_jacobiSn_lt_one (√2 * x))
  refine ((Real.hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp x hsn).congr_deriv ?_
  rw [mul_pow, ← jacobiDn_def]
  have hdn : jacobiDn (1 / √2) (√2 * x) ≠ 0 :=
    (jacobiDn_pos one_div_sqrt_two_sq_lt_one (√2 * x)).ne'
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  field_simp

theorem deriv_f₁ (x : ℝ) : deriv f₁ x = jacobiCn (1 / √2) (√2 * x) :=
  (hasDerivAt_f₁ x).deriv

theorem contDiff_f₁ : ContDiff ℝ ∞ f₁ := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_f₁ x).continuousAt)
  | succ n =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_f₁ x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    have hd : deriv f₁ = fun x ↦ jacobiCn (1 / √2) (√2 * x) := funext deriv_f₁
    rw [hd]
    exact ((contDiff_jacobiCn one_div_sqrt_two_sq_lt_one).of_le
      (WithTop.coe_le_coe.2 le_top)).comp (contDiff_const.mul contDiff_id)

theorem hasDerivAt_deriv_f₁ (x : ℝ) :
    HasDerivAt (deriv f₁) (-Real.sin (2 * f₁ x)) x := by
  have hd : deriv f₁ = fun t ↦ jacobiCn (1 / √2) (√2 * t) := funext deriv_f₁
  rw [hd]
  have hu : HasDerivAt (fun t ↦ √2 * t) √2 x := by
    simpa using (hasDerivAt_id x).const_mul √2
  refine ((hasDerivAt_jacobiCn one_div_sqrt_two_sq_lt_one (√2 * x)).comp x hu).congr_deriv ?_
  rw [Real.sin_two_mul, sin_f₁, cos_f₁]
  have hsqrt : √2 ≠ 0 := by positivity
  field_simp
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem deriv_deriv_f₁ (x : ℝ) : deriv (deriv f₁) x = -Real.sin (2 * f₁ x) :=
  (hasDerivAt_deriv_f₁ x).deriv

theorem sq_deriv_f₁ (x : ℝ) : deriv f₁ x ^ 2 = Real.cos (2 * f₁ x) := by
  rw [deriv_f₁, Real.cos_two_mul', cos_f₁, sin_f₁, jacobiDn_sq one_div_sqrt_two_sq_lt_one.le,
    mul_pow, one_div_sqrt_two_sq]
  linear_combination jacobiSn_sq_add_jacobiCn_sq (1 / √2) (√2 * x)

@[simp]
theorem f₁_zero : f₁ 0 = 0 := by
  simp [f₁_def]

@[simp]
theorem f₁_neg (x : ℝ) : f₁ (-x) = -f₁ x := by
  simp [f₁_def, mul_neg]

theorem f₁_add_four_mul_x₀ (x : ℝ) : f₁ (x + 4 * x₀) = f₁ x := by
  rw [f₁_def, f₁_def, mul_add,
    show √2 * (4 * x₀) = 4 * legendreK (1 / √2) by rw [x₀_def]; field_simp,
    jacobiSn_periodic one_div_sqrt_two_sq_lt_one]

theorem f₁_periodic : Function.Periodic f₁ (4 * x₀) :=
  f₁_add_four_mul_x₀

private lemma f₁_add_four_int_mul_x₀ (x : ℝ) (m : ℤ) : f₁ (x + 4 * m * x₀) = f₁ x := by
  simpa [mul_assoc, mul_left_comm] using f₁_periodic.int_mul m x

theorem f₁_add_two_mul_x₀ (x : ℝ) : f₁ (x + 2 * x₀) = -f₁ x := by
  rw [f₁_def, f₁_def, mul_add,
    show √2 * (2 * x₀) = 2 * legendreK (1 / √2) by rw [x₀_def]; field_simp,
    jacobiSn_antiperiodic one_div_sqrt_two_sq_lt_one, mul_neg, Real.arcsin_neg]

private lemma f₁_reflect_x₀ (x : ℝ) : f₁ (2 * x₀ - x) = f₁ x := by
  rw [show 2 * x₀ - x = -x + 2 * x₀ by ring, f₁_add_two_mul_x₀, f₁_neg, neg_neg]

theorem f₁_reflect_odd_x₀ (m : ℤ) (x : ℝ) :
    f₁ (2 * ((2 * m - 1 : ℝ) * x₀) - x) = f₁ x := by
  rw [show 2 * ((2 * m - 1 : ℝ) * x₀) - x = (2 * x₀ - x) + 4 * (m - 1 : ℤ) * x₀ by
    push_cast; ring]
  rw [f₁_add_four_int_mul_x₀, f₁_reflect_x₀]

@[simp]
theorem f₁_x₀ : f₁ x₀ = Real.pi / 4 := by
  rw [f₁_def, show √2 * x₀ = legendreK (1 / √2) by rw [x₀_def]; field_simp,
    jacobiSn_legendreK one_div_sqrt_two_sq_lt_one, mul_one]
  refine Real.arcsin_eq_of_sin_eq ?_ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.sin_pi_div_four, one_div, sqrt_div_self']
  simp

private lemma f₁_neg_x₀ : f₁ (-x₀) = -(Real.pi / 4) := by
  rw [f₁_neg, f₁_x₀]

@[simp]
theorem deriv_f₁_x₀ : deriv f₁ x₀ = 0 := by
  rw [deriv_f₁, show √2 * x₀ = legendreK (1 / √2) by rw [x₀_def]; field_simp,
    jacobiCn_legendreK one_div_sqrt_two_sq_lt_one]

theorem deriv_f₁_odd_x₀ (m : ℤ) : deriv f₁ ((2 * m - 1 : ℝ) * x₀) = 0 := by
  have hanti := jacobiCn_antiperiodic one_div_sqrt_two_sq_lt_one
  have hper := jacobiCn_periodic one_div_sqrt_two_sq_lt_one
  rw [deriv_f₁]
  rcases Int.even_or_odd (m - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : m = 2 * k + 1 := by omega
    rw [show √2 * ((2 * (m : ℝ) - 1) * x₀) =
        legendreK (1 / √2) + (k : ℤ) * (4 * legendreK (1 / √2)) by
      rw [hm, x₀_def]; push_cast; field_simp; ring]
    rw [hper.int_mul k, jacobiCn_legendreK one_div_sqrt_two_sq_lt_one]
  · have hm : m = 2 * k + 2 := by omega
    rw [show √2 * ((2 * (m : ℝ) - 1) * x₀) =
        (legendreK (1 / √2) + 2 * legendreK (1 / √2)) + (k : ℤ) * (4 * legendreK (1 / √2)) by
      rw [hm, x₀_def]; push_cast; field_simp; ring]
    rw [hper.int_mul k, hanti, jacobiCn_legendreK one_div_sqrt_two_sq_lt_one, neg_zero]

theorem deriv_f₁_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) : 0 < deriv f₁ x := by
  rw [deriv_f₁, jacobiCn_def]
  apply Real.cos_pos_of_mem_Ioo
  have hlt1 : -legendreK (1 / √2) < √2 * x := by
    have : √2 * (-x₀) = -legendreK (1 / √2) := by rw [x₀_def]; field_simp
    rw [← this]
    exact mul_lt_mul_of_pos_left hx.1 (by positivity)
  have hlt2 : √2 * x < legendreK (1 / √2) := by
    have : √2 * x₀ = legendreK (1 / √2) := by rw [x₀_def]; field_simp
    rw [← this]
    exact mul_lt_mul_of_pos_left hx.2 (by positivity)
  have hmono := strictMono_jacobiAm (1 / √2)
  have hK := jacobiAm_legendreK one_div_sqrt_two_sq_lt_one
  refine ⟨?_, ?_⟩
  · have h1 := hmono hlt1
    rwa [jacobiAm_neg, hK] at h1
  · have h2 := hmono hlt2
    rwa [hK] at h2

theorem strictMonoOn_f₁ : StrictMonoOn f₁ (Set.Icc (-x₀) x₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-x₀) x₀) contDiff_f₁.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_f₁_pos_of_mem_Ioo hx

theorem f₁_mem_Ioo_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    f₁ x ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
  refine ⟨?_, ?_⟩
  · rw [← f₁_neg_x₀]
    exact strictMonoOn_f₁ ⟨le_rfl, by linarith [x₀_pos]⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  · rw [← f₁_x₀]
    exact strictMonoOn_f₁ ⟨hx.1.le, hx.2.le⟩ ⟨by linarith [x₀_pos], le_rfl⟩ hx.2

theorem f₁_eq_pi_div_four_iff {x : ℝ} :
    f₁ x = Real.pi / 4 ↔ ∃ m : ℤ, x = (4 * m + 1 : ℝ) * x₀ := by
  have hpi4 : Real.pi / 4 = Real.arcsin (1 / √2) := by
    refine (Real.arcsin_eq_of_sin_eq ?_
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).symm
    rw [Real.sin_pi_div_four, one_div, sqrt_div_self']
    simp
  have hlt1 := (abs_one_div_sqrt_two_mul_jacobiSn_lt_one (√2 * x)).le
  have hlt2_lo : (-1 : ℝ) ≤ 1 / √2 := by linarith [one_div_sqrt_two_pos]
  have hlt2_hi : (1 / √2 : ℝ) ≤ 1 := one_div_sqrt_two_lt_one.le
  rw [f₁_def, hpi4, Real.arcsin_inj (neg_le_of_abs_le hlt1) (le_of_abs_le hlt1) hlt2_lo hlt2_hi]
  have hmul : (1 / √2) * jacobiSn (1 / √2) (√2 * x) = 1 / √2 ↔ jacobiSn (1 / √2) (√2 * x) = 1 := by
    nth_rw 3 [← mul_one (1 / √2)]
    exact mul_right_inj' one_div_sqrt_two_pos.ne'
  rw [hmul, jacobiSn_eq_one_iff one_div_sqrt_two_sq_lt_one]
  refine exists_congr fun m ↦ ?_
  have hx0 : legendreK (1 / √2) = √2 * x₀ := by rw [x₀_def]; field_simp
  rw [hx0]
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ hsqrt
    linarith
  · rintro rfl
    ring

theorem f₁_eq_neg_pi_div_four_iff {x : ℝ} :
    f₁ x = -(Real.pi / 4) ↔ ∃ m : ℤ, x = (4 * m - 1 : ℝ) * x₀ := by
  rw [← neg_eq_iff_eq_neg, ← f₁_neg, f₁_eq_pi_div_four_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    push_cast
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    push_cast
    linarith

theorem legendreF_arcsin_sqrt_two_mul_sin_f₁ {x : ℝ} (hx : x ∈ Set.Icc (-x₀) x₀) :
    legendreF (Real.arcsin (√2 * Real.sin (f₁ x))) (1 / √2) = √2 * x := by
  have hK : √2 * x₀ = legendreK (1 / √2) := by rw [x₀_def]; field_simp
  have hle1 : -legendreK (1 / √2) ≤ √2 * x := by
    rw [← hK, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hx.1 (by positivity)
  have hle2 : √2 * x ≤ legendreK (1 / √2) := by
    rw [← hK]
    exact mul_le_mul_of_nonneg_left hx.2 (by positivity)
  have hmono := strictMono_jacobiAm (1 / √2)
  have hamK := jacobiAm_legendreK one_div_sqrt_two_sq_lt_one
  have ham1 : -(Real.pi / 2) ≤ jacobiAm (1 / √2) (√2 * x) := by
    have h := hmono.monotone hle1
    rwa [jacobiAm_neg, hamK] at h
  have ham2 : jacobiAm (1 / √2) (√2 * x) ≤ Real.pi / 2 := by
    have h := hmono.monotone hle2
    rwa [hamK] at h
  rw [sin_f₁, show √2 * ((1 / √2) * jacobiSn (1 / √2) (√2 * x)) =
      Real.sin (jacobiAm (1 / √2) (√2 * x)) by
    rw [jacobiSn_def]; field_simp]
  rw [Real.arcsin_sin ham1 ham2, legendreF_jacobiAm one_div_sqrt_two_sq_lt_one]

theorem integral_cos_two_mul_rpow_neg_half_f₁ {x : ℝ} (hx : x ∈ Set.Ioo (-x₀) x₀) :
    ∫ t in (0 : ℝ)..f₁ x, (Real.cos (2 * t)) ^ (-1 / 2 : ℝ) = x := by
  let g : ℝ → ℝ := fun t ↦ (Real.cos (2 * t)) ^ (-1 / 2 : ℝ)
  let H : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, g t
  have hg_cont : ContinuousOn g (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) := by
    refine (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (2 * t)).continuousOn.rpow_const
      fun t ht ↦ Or.inl ?_
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have hH_deriv : ∀ u ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4),
      HasDerivAt H (g u) u := by
    intro u hu
    have hi : IntervalIntegrable g MeasureTheory.volume 0 u := by
      refine (hg_cont.mono ?_).intervalIntegrable
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · exact ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      · exact ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    have hca : ContinuousAt g u := hg_cont.continuousAt (isOpen_Ioo.mem_nhds hu)
    have hsm : StronglyMeasurableAtFilter g (𝓝 u) MeasureTheory.volume := by
      have h1 := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume)
        measurableSet_Ioo u
      rwa [isOpen_Ioo.nhdsWithin_eq hu] at h1
    exact intervalIntegral.integral_hasDerivAt_right hi hsm hca
  have hG_deriv : ∀ y ∈ Set.Ioo (-x₀) x₀, HasDerivAt (fun y ↦ H (f₁ y) - y) 0 y := by
    intro y hy
    have hfy := f₁_mem_Ioo_of_mem_Ioo hy
    have hcomp := (hH_deriv (f₁ y) hfy).comp y (hasDerivAt_f₁ y)
    have hsub := hcomp.sub (hasDerivAt_id y)
    refine hsub.congr_deriv ?_
    have hdpos : 0 < deriv f₁ y := deriv_f₁_pos_of_mem_Ioo hy
    have hsq : Real.cos (2 * f₁ y) = deriv f₁ y ^ 2 := (sq_deriv_f₁ y).symm
    dsimp only [g]
    rw [hsq, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hdpos.le,
      ← deriv_f₁, inv_mul_cancel₀ hdpos.ne', sub_self]
  have hconst : ∀ y ∈ Set.Ioo (-x₀) x₀, H (f₁ y) - y = H (f₁ 0) - 0 := by
    intro y hy
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-x₀) x₀).isPreconnected
      (fun t ht ↦ (hG_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hG_deriv t ht).deriv) hy ⟨neg_lt_zero.mpr x₀_pos, x₀_pos⟩
  have h0 := hconst x hx
  simp only [H, f₁_zero, intervalIntegral.integral_same, sub_zero] at h0
  dsimp only [g] at h0
  linarith

/-! ### The function `h₁` -/

/-- The height profile `h₁(z) = arcsin (tanh (√2 z))`. -/
def h₁ (z : ℝ) : ℝ := Real.arcsin (Real.tanh (√2 * z))

theorem h₁_def (z : ℝ) : h₁ z = Real.arcsin (Real.tanh (√2 * z)) := by rfl

theorem sin_h₁ (z : ℝ) : Real.sin (h₁ z) = Real.tanh (√2 * z) :=
  Real.sin_arcsin (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le

theorem cos_h₁ (z : ℝ) : Real.cos (h₁ z) = 1 / Real.cosh (√2 * z) := by
  rw [h₁_def, Real.cos_arcsin, Real.tanh_eq_sinh_div_cosh]
  have hpos : 0 < Real.cosh (√2 * z) := Real.cosh_pos _
  have hid : 1 - (Real.sinh (√2 * z) / Real.cosh (√2 * z)) ^ 2 =
      (1 / Real.cosh (√2 * z)) ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq (√2 * z)
    field_simp
    linarith
  rw [hid, sqrt_sq (by positivity)]

private lemma hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
    (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  have heq : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
  rw [heq] at hdiv
  refine hdiv.congr_deriv ?_
  have h := Real.cosh_sq_sub_sinh_sq u
  field_simp
  linear_combination h

private lemma contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have heq : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'

theorem hasDerivAt_h₁ (z : ℝ) : HasDerivAt h₁ (√2 / Real.cosh (√2 * z)) z := by
  have hu : HasDerivAt (fun t ↦ √2 * t) √2 z := by
    simpa using (hasDerivAt_id z).const_mul √2
  have htanh : HasDerivAt (fun t ↦ Real.tanh (√2 * t))
      (1 / Real.cosh (√2 * z) ^ 2 * √2) z :=
    (hasDerivAt_tanh (√2 * z)).comp z hu
  have h1 := Real.neg_one_lt_tanh (√2 * z)
  have h2 := Real.tanh_lt_one (√2 * z)
  refine ((Real.hasDerivAt_arcsin h1.ne' h2.ne).comp z htanh).congr_deriv ?_
  have hsqrt : √(1 - Real.tanh (√2 * z) ^ 2) = 1 / Real.cosh (√2 * z) := by
    have hcos := cos_h₁ z
    rwa [h₁_def, Real.cos_arcsin] at hcos
  rw [hsqrt]
  have hcosh : Real.cosh (√2 * z) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp

theorem deriv_h₁ (z : ℝ) : deriv h₁ z = √2 / Real.cosh (√2 * z) :=
  (hasDerivAt_h₁ z).deriv

theorem contDiff_h₁ : ContDiff ℝ ∞ h₁ := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  have h1 := Real.neg_one_lt_tanh (√2 * z)
  have h2 := Real.tanh_lt_one (√2 * z)
  have hinner : ContDiff ℝ ∞ fun t ↦ Real.tanh (√2 * t) :=
    contDiff_tanh.comp (contDiff_const.mul contDiff_id)
  exact (Real.contDiffAt_arcsin h1.ne' h2.ne).comp z hinner.contDiffAt

theorem sq_deriv_h₁ (z : ℝ) : deriv h₁ z ^ 2 = 1 + Real.cos (2 * h₁ z) := by
  rw [deriv_h₁, Real.cos_two_mul, cos_h₁, div_pow, div_pow, one_pow,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem hasDerivAt_deriv_h₁ (z : ℝ) :
    HasDerivAt (deriv h₁) (-Real.sin (2 * h₁ z)) z := by
  have hd : deriv h₁ = fun t ↦ √2 / Real.cosh (√2 * t) := funext deriv_h₁
  rw [hd]
  have hu : HasDerivAt (fun t ↦ √2 * t) √2 z := by
    simpa using (hasDerivAt_id z).const_mul √2
  have hcosh : HasDerivAt (fun t ↦ Real.cosh (√2 * t)) (Real.sinh (√2 * z) * √2) z :=
    (Real.hasDerivAt_cosh (√2 * z)).comp z hu
  have hdiv : HasDerivAt (fun t ↦ √2 / Real.cosh (√2 * t))
      ((0 * Real.cosh (√2 * z) - √2 * (Real.sinh (√2 * z) * √2)) / Real.cosh (√2 * z) ^ 2) z :=
    (hasDerivAt_const z √2).div hcosh (Real.cosh_pos _).ne'
  refine hdiv.congr_deriv ?_
  rw [Real.sin_two_mul, sin_h₁, cos_h₁, Real.tanh_eq_sinh_div_cosh]
  have hne : Real.cosh (√2 * z) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem deriv_deriv_h₁ (z : ℝ) : deriv (deriv h₁) z = -Real.sin (2 * h₁ z) :=
  (hasDerivAt_deriv_h₁ z).deriv

theorem strictMono_h₁ : StrictMono h₁ := by
  refine strictMono_of_hasDerivAt_pos hasDerivAt_h₁ fun z ↦ ?_
  exact div_pos (by positivity) (Real.cosh_pos _)

@[simp]
theorem h₁_zero : h₁ 0 = 0 := by
  simp [h₁_def]

@[simp]
theorem h₁_neg (z : ℝ) : h₁ (-z) = -h₁ z := by
  simp [h₁_def, mul_neg]

@[simp]
theorem h₁_eq_zero_iff {z : ℝ} : h₁ z = 0 ↔ z = 0 := by
  simpa [h₁_zero] using strictMono_h₁.injective.eq_iff (b := 0)

private lemma sin_mem_Ioo_of_abs_lt {θ : ℝ}
    (h : -(Real.pi / 2) < θ ∧ θ < Real.pi / 2) : Real.sin θ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hneg : (-1 : ℝ) = Real.sin (-(Real.pi / 2)) := by simp
  refine ⟨?_, ?_⟩
  · rw [hneg]
    exact Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h.1.le, h.2.le⟩ h.1
  · rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨h.1.le, h.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ h.2

theorem range_h₁ : Set.range h₁ = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    rw [h₁_def]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.2 (Real.neg_one_lt_tanh _),
      Real.arcsin_lt_pi_div_two.2 (Real.tanh_lt_one _)⟩
  · intro hw
    refine ⟨(1 / √2) * Real.artanh (Real.sin w), ?_⟩
    have hsin : Real.sin w ∈ Set.Ioo (-1 : ℝ) 1 := sin_mem_Ioo_of_abs_lt hw
    rw [h₁_def, show √2 * ((1 / √2) * Real.artanh (Real.sin w)) = Real.artanh (Real.sin w) by
      field_simp, Real.tanh_artanh hsin, Real.arcsin_sin hw.1.le hw.2.le]

/-- On the implicit locus `f₁ x + f₁ y + h₁ z = 0`, the separation PDE for `Λ = 0` holds
identically. -/
theorem separation_pde_example1 {x y z : ℝ} (h : f₁ x + f₁ y + h₁ z = 0) :
    (deriv (deriv f₁) x + deriv (deriv g₁) y) * deriv h₁ z ^ 2 +
      (deriv f₁ x ^ 2 + deriv g₁ y ^ 2) * deriv (deriv h₁) z = 0 := by
  have hz : h₁ z = -(f₁ x + f₁ y) := by linarith
  have hg : g₁ = f₁ := funext g₁_def
  rw [hg, deriv_deriv_f₁, deriv_deriv_f₁, sq_deriv_f₁, sq_deriv_f₁, sq_deriv_h₁,
    deriv_deriv_h₁, hz]
  have hsin_neg : Real.sin (2 * -(f₁ x + f₁ y)) = -Real.sin (2 * (f₁ x + f₁ y)) := by
    rw [mul_neg, Real.sin_neg]
  have hcos_neg : Real.cos (2 * -(f₁ x + f₁ y)) = Real.cos (2 * (f₁ x + f₁ y)) := by
    rw [mul_neg, Real.cos_neg]
  rw [hsin_neg, hcos_neg]
  have h1 : Real.cos (2 * f₁ x) * Real.sin (2 * (f₁ x + f₁ y)) -
      Real.sin (2 * f₁ x) * Real.cos (2 * (f₁ x + f₁ y)) = Real.sin (2 * f₁ y) := by
    rw [show Real.cos (2 * f₁ x) * Real.sin (2 * (f₁ x + f₁ y)) -
        Real.sin (2 * f₁ x) * Real.cos (2 * (f₁ x + f₁ y)) =
        Real.sin (2 * (f₁ x + f₁ y)) * Real.cos (2 * f₁ x) -
        Real.cos (2 * (f₁ x + f₁ y)) * Real.sin (2 * f₁ x) by ring, ← Real.sin_sub]
    congr 1
    ring
  have h2 : Real.cos (2 * f₁ y) * Real.sin (2 * (f₁ x + f₁ y)) -
      Real.sin (2 * f₁ y) * Real.cos (2 * (f₁ x + f₁ y)) = Real.sin (2 * f₁ x) := by
    rw [show Real.cos (2 * f₁ y) * Real.sin (2 * (f₁ x + f₁ y)) -
        Real.sin (2 * f₁ y) * Real.cos (2 * (f₁ x + f₁ y)) =
        Real.sin (2 * (f₁ x + f₁ y)) * Real.cos (2 * f₁ y) -
        Real.cos (2 * (f₁ x + f₁ y)) * Real.sin (2 * f₁ y) by ring, ← Real.sin_sub]
    congr 1
    ring
  linear_combination h1 + h2

/-! ### The singular lattice `poleSet₁` and the harmonic graph `z₁` -/

/-- The discrete lattice of points in `ℝ²` where `f₁(x) + f₁(y) = ±π / 2`. -/
def poleSet₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ m n : ℤ,
    (p 0 = (4 * m + 1 : ℝ) * x₀ ∧ p 1 = (4 * n + 1 : ℝ) * x₀) ∨
    (p 0 = (4 * m - 1 : ℝ) * x₀ ∧ p 1 = (4 * n - 1 : ℝ) * x₀)}

theorem mem_poleSet₁_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ poleSet₁ ↔ ∃ m n : ℤ,
      (p 0 = (4 * m + 1 : ℝ) * x₀ ∧ p 1 = (4 * n + 1 : ℝ) * x₀) ∨
      (p 0 = (4 * m - 1 : ℝ) * x₀ ∧ p 1 = (4 * n - 1 : ℝ) * x₀) := by
  rfl

private lemma poleSet₁_coord_eq_of_dist_lt {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ poleSet₁) (hb : b ∈ poleSet₁) (hd : dist a b < 2 * x₀) : a = b := by
  have hcoord : ∀ {u v : ℝ},
      (∃ m : ℤ, u = (4 * m + 1 : ℝ) * x₀ ∨ u = (4 * m - 1 : ℝ) * x₀) →
      (∃ k : ℤ, v = (4 * k + 1 : ℝ) * x₀ ∨ v = (4 * k - 1 : ℝ) * x₀) →
      |u - v| < 2 * x₀ → u = v := by
    intro u v ⟨m, hm⟩ ⟨k, hk⟩ huv
    rcases hm with rfl | rfl <;> rcases hk with rfl | rfl
    · have hlt : |(m - k : ℤ)| < 1 := by
        have : |(4 * m + 1 : ℝ) - (4 * k + 1 : ℝ)| * x₀ < 2 * x₀ := by
          simpa [← sub_mul, abs_mul, abs_of_pos x₀_pos] using huv
        have h1 : |((m - k : ℤ) : ℝ)| < 1 := by
          have : 4 * |((m - k : ℤ) : ℝ)| < 2 := by
            have := lt_of_mul_lt_mul_right this x₀_pos.le
            simpa [show (4 * (m : ℝ) + 1) - (4 * (k : ℝ) + 1) = 4 * ((m - k : ℤ) : ℝ) by
              push_cast; ring, abs_mul] using this
          linarith
        exact_mod_cast h1
      have hmk : m = k := by rw [abs_lt] at hlt; omega
      rw [hmk]
    · exfalso
      have hlt : |(2 * (m - k : ℤ) + 1 : ℝ)| < 1 := by
        have : |(4 * m + 1 : ℝ) - (4 * k - 1 : ℝ)| * x₀ < 2 * x₀ := by
          simpa [← sub_mul, abs_mul, abs_of_pos x₀_pos] using huv
        have := lt_of_mul_lt_mul_right this x₀_pos.le
        simpa [show (4 * (m : ℝ) + 1) - (4 * (k : ℝ) - 1) = 2 * (2 * ((m - k : ℤ) : ℝ) + 1) by
          push_cast; ring, abs_mul] using this
      have hint : |2 * (m - k) + 1| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at hint
      omega
    · exfalso
      have hlt : |(2 * (m - k : ℤ) - 1 : ℝ)| < 1 := by
        have : |(4 * m - 1 : ℝ) - (4 * k + 1 : ℝ)| * x₀ < 2 * x₀ := by
          simpa [← sub_mul, abs_mul, abs_of_pos x₀_pos] using huv
        have := lt_of_mul_lt_mul_right this x₀_pos.le
        simpa [show (4 * (m : ℝ) - 1) - (4 * (k : ℝ) + 1) = 2 * (2 * ((m - k : ℤ) : ℝ) - 1) by
          push_cast; ring, abs_mul] using this
      have hint : |2 * (m - k) - 1| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at hint
      omega
    · have hlt : |(m - k : ℤ)| < 1 := by
        have : |(4 * m - 1 : ℝ) - (4 * k - 1 : ℝ)| * x₀ < 2 * x₀ := by
          simpa [← sub_mul, abs_mul, abs_of_pos x₀_pos] using huv
        have h1 : |((m - k : ℤ) : ℝ)| < 1 := by
          have : 4 * |((m - k : ℤ) : ℝ)| < 2 := by
            have := lt_of_mul_lt_mul_right this x₀_pos.le
            simpa [show (4 * (m : ℝ) - 1) - (4 * (k : ℝ) - 1) = 4 * ((m - k : ℤ) : ℝ) by
              push_cast; ring, abs_mul] using this
          linarith
        exact_mod_cast h1
      have hmk : m = k := by rw [abs_lt] at hlt; omega
      rw [hmk]
  have ha0 : ∃ m : ℤ, a 0 = (4 * m + 1 : ℝ) * x₀ ∨ a 0 = (4 * m - 1 : ℝ) * x₀ := by
    rcases ha with ⟨m, n, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> [exact ⟨m, Or.inl h⟩; exact ⟨m, Or.inr h⟩]
  have ha1 : ∃ m : ℤ, a 1 = (4 * m + 1 : ℝ) * x₀ ∨ a 1 = (4 * m - 1 : ℝ) * x₀ := by
    rcases ha with ⟨m, n, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> [exact ⟨n, Or.inl h⟩; exact ⟨n, Or.inr h⟩]
  have hb0 : ∃ k : ℤ, b 0 = (4 * k + 1 : ℝ) * x₀ ∨ b 0 = (4 * k - 1 : ℝ) * x₀ := by
    rcases hb with ⟨k, l, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> [exact ⟨k, Or.inl h⟩; exact ⟨k, Or.inr h⟩]
  have hb1 : ∃ k : ℤ, b 1 = (4 * k + 1 : ℝ) * x₀ ∨ b 1 = (4 * k - 1 : ℝ) * x₀ := by
    rcases hb with ⟨k, l, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> [exact ⟨l, Or.inl h⟩; exact ⟨l, Or.inr h⟩]
  have hd0 : |a 0 - b 0| < 2 * x₀ :=
    (PiLp.dist_apply_le a b 0).trans_lt hd
  have hd1 : |a 1 - b 1| < 2 * x₀ :=
    (PiLp.dist_apply_le a b 1).trans_lt hd
  ext i
  fin_cases i
  · exact hcoord ha0 hb0 hd0
  · exact hcoord ha1 hb1 hd1

theorem isClosed_and_isDiscrete_poleSet₁ : IsClosed poleSet₁ ∧ IsDiscrete poleSet₁ := by
  rw [isClosed_and_discrete_iff]
  intro p
  rw [Filter.disjoint_principal_right, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  classical
  by_cases hne : (Metric.ball p x₀ ∩ poleSet₁).Nonempty
  · obtain ⟨q, hqp, hq⟩ := hne
    by_cases hpq : p = q
    · subst hpq
      refine ⟨Metric.ball p x₀, Metric.ball_mem_nhds p x₀_pos, fun x ⟨hx, hxne⟩ hxp ↦ ?_⟩
      exact hxne (poleSet₁_coord_eq_of_dist_lt hxp hq
        (by linarith [Metric.mem_ball.1 hx, x₀_pos]))
    · have hpos : 0 < min x₀ (dist p q) := lt_min x₀_pos (dist_pos.2 hpq)
      refine ⟨Metric.ball p (min x₀ (dist p q)), Metric.ball_mem_nhds p hpos,
        fun x ⟨hx, _⟩ hxp ↦ ?_⟩
      have hxd : dist x p < x₀ := (Metric.mem_ball.1 hx).trans_le (min_le_left _ _)
      have hxq : dist x q < 2 * x₀ :=
        (dist_triangle x p q).trans_lt
          ((add_lt_add hxd (Metric.mem_ball'.1 hqp)).trans_eq (by ring))
      have hxeq : x = q := poleSet₁_coord_eq_of_dist_lt hxp hq hxq
      subst hxeq
      exact (lt_min_iff.1 (Metric.mem_ball.1 hx)).2.ne (dist_comm _ _)
  · refine ⟨Metric.ball p x₀, Metric.ball_mem_nhds p x₀_pos, fun x ⟨hx, _⟩ hxp ↦ ?_⟩
    exact hne ⟨x, hx, hxp⟩

theorem isClosed_poleSet₁ : IsClosed poleSet₁ :=
  isClosed_and_isDiscrete_poleSet₁.1

theorem isDiscrete_poleSet₁ : IsDiscrete poleSet₁ :=
  isClosed_and_isDiscrete_poleSet₁.2

theorem isOpen_poleSet₁_compl : IsOpen poleSet₁ᶜ :=
  isClosed_poleSet₁.isOpen_compl

theorem abs_f₁_add_f₁_lt_pi_div_two_iff (p : EuclideanSpace ℝ (Fin 2)) :
    |f₁ (p 0) + f₁ (p 1)| < Real.pi / 2 ↔ p ∉ poleSet₁ := by
  have ha := f₁_mem_Icc (p 0)
  have hb := f₁_mem_Icc (p 1)
  have hle : -(Real.pi / 2) ≤ f₁ (p 0) + f₁ (p 1) ∧ f₁ (p 0) + f₁ (p 1) ≤ Real.pi / 2 :=
    ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  rw [abs_lt]
  have htop : f₁ (p 0) + f₁ (p 1) = Real.pi / 2 ↔ f₁ (p 0) = Real.pi / 4 ∧ f₁ (p 1) = Real.pi / 4 :=
    ⟨fun h ↦ ⟨by linarith [ha.2, hb.2], by linarith [ha.2, hb.2]⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  have hbot : f₁ (p 0) + f₁ (p 1) = -(Real.pi / 2) ↔
      f₁ (p 0) = -(Real.pi / 4) ∧ f₁ (p 1) = -(Real.pi / 4) :=
    ⟨fun h ↦ ⟨by linarith [ha.1, hb.1], by linarith [ha.1, hb.1]⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  have hlt_iff : (-(Real.pi / 2) < f₁ (p 0) + f₁ (p 1) ∧ f₁ (p 0) + f₁ (p 1) < Real.pi / 2) ↔
      ¬((f₁ (p 0) = Real.pi / 4 ∧ f₁ (p 1) = Real.pi / 4) ∨
        (f₁ (p 0) = -(Real.pi / 4) ∧ f₁ (p 1) = -(Real.pi / 4))) := by
    rw [← htop, ← hbot]
    constructor
    · intro ⟨h1, h2⟩ h3
      rcases h3 with h3 | h3 <;> linarith
    · intro h
      refine ⟨lt_of_le_of_ne hle.1 fun h1 ↦ h (Or.inr h1.symm),
        lt_of_le_of_ne hle.2 fun h2 ↦ h (Or.inl h2)⟩
  rw [hlt_iff, f₁_eq_pi_div_four_iff, f₁_eq_pi_div_four_iff, f₁_eq_neg_pi_div_four_iff,
    f₁_eq_neg_pi_div_four_iff]
  apply not_congr
  rw [mem_poleSet₁_iff]
  constructor
  · rintro (⟨⟨m, hm⟩, ⟨n, hn⟩⟩ | ⟨⟨m, hm⟩, ⟨n, hn⟩⟩)
    · exact ⟨m, n, Or.inl ⟨hm, hn⟩⟩
    · exact ⟨m, n, Or.inr ⟨hm, hn⟩⟩
  · rintro ⟨m, n, ⟨hm, hn⟩ | ⟨hm, hn⟩⟩
    · exact Or.inl ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    · exact Or.inr ⟨⟨m, hm⟩, ⟨n, hn⟩⟩

/-- The explicit height function `z₁(x, y) = -(1 / √2) * artanh (sin (f₁(x) + f₁(y)))` defining
the harmonic graph `Σ₁` on `poleSet₁ᶜ`. -/
def z₁ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / √2) * Real.artanh (Real.sin (f₁ (p 0) + f₁ (p 1)))

theorem z₁_def (p : EuclideanSpace ℝ (Fin 2)) :
    z₁ p = -(1 / √2) * Real.artanh (Real.sin (f₁ (p 0) + f₁ (p 1))) := by
  rfl

private lemma artanh_neg (u : ℝ) : Real.artanh (-u) = -Real.artanh u := by
  by_cases h1 : 1 + u = 0
  · have hu : u = -1 := by linarith
    subst hu
    simp [Real.artanh]
  · by_cases h2 : 1 - u = 0
    · have hu : u = 1 := by linarith
      subst hu
      simp [Real.artanh]
    · rw [Real.artanh, Real.artanh]
      have h1' : 1 - -u ≠ 0 := by intro h; apply h1; linarith
      have hid : (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ := by
        rw [inv_div]
        field_simp [h1, h1']
        ring
      rw [hid, Real.sqrt_inv, Real.log_inv]

theorem sigma₁_implicit {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ poleSet₁) :
    f₁ (p 0) + f₁ (p 1) + h₁ (z₁ p) = 0 := by
  have hlt := abs_lt.1 ((abs_f₁_add_f₁_lt_pi_div_two_iff p).2 hp)
  have hsin : Real.sin (f₁ (p 0) + f₁ (p 1)) ∈ Set.Ioo (-1 : ℝ) 1 :=
    sin_mem_Ioo_of_abs_lt hlt
  rw [h₁_def, z₁_def]
  have hmul : √2 * (-(1 / √2) * Real.artanh (Real.sin (f₁ (p 0) + f₁ (p 1)))) =
      -Real.artanh (Real.sin (f₁ (p 0) + f₁ (p 1))) := by
    field_simp
  rw [hmul, Real.tanh_neg, Real.tanh_artanh hsin, ← Real.sin_neg,
    Real.arcsin_sin (by linarith) (by linarith)]
  ring

theorem sigma₁_iff (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    f₁ (p 0) + f₁ (p 1) + h₁ z = 0 ↔ p ∉ poleSet₁ ∧ z = z₁ p := by
  constructor
  · intro h
    have hsum : f₁ (p 0) + f₁ (p 1) = -h₁ z := by linarith
    have hh1 : -(Real.pi / 2) < h₁ z ∧ h₁ z < Real.pi / 2 := by
      have hr : h₁ z ∈ Set.range h₁ := ⟨z, rfl⟩
      rwa [range_h₁] at hr
    have hp : p ∉ poleSet₁ := by
      rw [← abs_f₁_add_f₁_lt_pi_div_two_iff, hsum, abs_neg, abs_lt]
      exact hh1
    refine ⟨hp, ?_⟩
    have hsin : Real.sin (f₁ (p 0) + f₁ (p 1)) = -Real.tanh (√2 * z) := by
      rw [hsum, Real.sin_neg, sin_h₁]
    rw [z₁_def, hsin, artanh_neg, Real.artanh_tanh]
    field_simp
  · rintro ⟨hp, rfl⟩
    exact sigma₁_implicit hp

private lemma hasDerivAt_artanh {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - t ^ 2)) t := by
  have hev : Real.artanh =ᶠ[𝓝 t] fun s ↦ 1 / 2 * Real.log ((1 + s) / (1 - s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hs)
  have h1 : HasDerivAt (fun s ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun s ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hnum : 1 + t ≠ 0 := by linarith [ht.1]
  have hden : 1 - t ≠ 0 := by linarith [ht.2]
  have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have hdiv : HasDerivAt (fun s ↦ (1 + s) / (1 - s))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    h1.fun_div h2 hden
  have hlog := (hdiv.log (div_ne_zero hnum hden)).const_mul (1 / 2 : ℝ)
  refine (hlog.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp
  ring

private lemma contDiffAt_artanh {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) {n : ℕ∞ω} :
    ContDiffAt ℝ n Real.artanh t := by
  have hev : (fun s ↦ 1 / 2 * Real.log ((1 + s) / (1 - s))) =ᶠ[𝓝 t] Real.artanh := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hs)).symm
  have hnum : 1 + t ≠ 0 := by linarith [ht.1]
  have hden : 1 - t ≠ 0 := by linarith [ht.2]
  have hdiv : ContDiffAt ℝ n (fun s ↦ (1 + s) / (1 - s)) t :=
    (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) hden
  exact (contDiffAt_const.mul (hdiv.log (div_ne_zero hnum hden))).congr_of_eventuallyEq hev.symm

theorem contDiffAt_z₁ {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ poleSet₁) :
    ContDiffAt ℝ ∞ z₁ p := by
  have hlt := abs_lt.1 ((abs_f₁_add_f₁_lt_pi_div_two_iff p).2 hp)
  have hsin : Real.sin (f₁ (p 0) + f₁ (p 1)) ∈ Set.Ioo (-1 : ℝ) 1 :=
    sin_mem_Ioo_of_abs_lt hlt
  have hu : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (f₁ (q 0) + f₁ (q 1)) := by
    have hp0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).contDiff
    have hp1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff
    exact ((contDiff_f₁.comp hp0).add (contDiff_f₁.comp hp1)).sin
  have hz : z₁ = fun q ↦ -(1 / √2) * Real.artanh (Real.sin (f₁ (q 0) + f₁ (q 1))) :=
    funext z₁_def
  rw [hz]
  exact contDiffAt_const.mul (ContDiffAt.comp p (g := Real.artanh)
    (contDiffAt_artanh hsin) hu.contDiffAt)

theorem contDiffOn_z₁ : ContDiffOn ℝ ∞ z₁ poleSet₁ᶜ :=
  fun _ hp ↦ (contDiffAt_z₁ hp).contDiffWithinAt

private lemma hasFDerivAt_f₁_coord (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ f₁ (q i))
      (deriv f₁ (p i) • EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i) p := by
  simpa [Function.comp_def, deriv_f₁] using
    (hasDerivAt_f₁ (p i)).comp_hasFDerivAt p
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_z₁ {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ poleSet₁) :
    HasFDerivAt z₁
      ((-(deriv f₁ (p 0) / (√2 * Real.cos (f₁ (p 0) + f₁ (p 1))))) •
          EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0 +
        (-(deriv f₁ (p 1) / (√2 * Real.cos (f₁ (p 0) + f₁ (p 1))))) •
          EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1) p := by
  have hlt := abs_lt.1 ((abs_f₁_add_f₁_lt_pi_div_two_iff p).2 hp)
  have hcos : 0 < Real.cos (f₁ (p 0) + f₁ (p 1)) := Real.cos_pos_of_mem_Ioo hlt
  have hsin : Real.sin (f₁ (p 0) + f₁ (p 1)) ∈ Set.Ioo (-1 : ℝ) 1 :=
    sin_mem_Ioo_of_abs_lt hlt
  have hu : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ f₁ (q 0) + f₁ (q 1))
      (deriv f₁ (p 0) • EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0 +
        deriv f₁ (p 1) • EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1) p :=
    (hasFDerivAt_f₁_coord 0 p).fun_add (hasFDerivAt_f₁_coord 1 p)
  have hpsi : HasDerivAt (fun t ↦ -(1 / √2) * Real.artanh (Real.sin t))
      (-(1 / (√2 * Real.cos (f₁ (p 0) + f₁ (p 1))))) (f₁ (p 0) + f₁ (p 1)) := by
    have hcomp := ((hasDerivAt_artanh hsin).comp (f₁ (p 0) + f₁ (p 1))
      (Real.hasDerivAt_sin _)).const_mul (-(1 / √2))
    refine hcomp.congr_deriv ?_
    have h1 : 1 - Real.sin (f₁ (p 0) + f₁ (p 1)) ^ 2 = Real.cos (f₁ (p 0) + f₁ (p 1)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (f₁ (p 0) + f₁ (p 1))]
    rw [h1]
    have hne : Real.cos (f₁ (p 0) + f₁ (p 1)) ≠ 0 := hcos.ne'
    have hsqrt : √2 ≠ 0 := by positivity
    field_simp
  have hz : z₁ = fun q ↦ -(1 / √2) * Real.artanh (Real.sin (f₁ (q 0) + f₁ (q 1))) :=
    funext z₁_def
  rw [hz]
  refine (hpsi.comp_hasFDerivAt p hu).congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  ring

theorem fderiv_z₁ {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ poleSet₁) :
    fderiv ℝ z₁ p =
      (-(deriv f₁ (p 0) / (√2 * Real.cos (f₁ (p 0) + f₁ (p 1))))) •
          EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0 +
        (-(deriv f₁ (p 1) / (√2 * Real.cos (f₁ (p 0) + f₁ (p 1))))) •
          EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1 :=
  (hasFDerivAt_z₁ hp).fderiv

theorem laplacian_z₁_eq_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ poleSet₁) :
    Laplacian.laplacian z₁ p = 0 := by
  have hlt := abs_lt.1 ((abs_f₁_add_f₁_lt_pi_div_two_iff p).2 hp)
  have hcos : 0 < Real.cos (f₁ (p 0) + f₁ (p 1)) := Real.cos_pos_of_mem_Ioo hlt
  have hden_ne : √2 * Real.cos (f₁ (p 0) + f₁ (p 1)) ≠ 0 :=
    mul_ne_zero (by positivity) hcos.ne'
  have hdf : DifferentiableAt ℝ (fderiv ℝ z₁) p :=
    ((contDiffAt_z₁ hp).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ z₁ (p + t • v) v)
        (iteratedFDeriv ℝ 2 z₁ p ![v, v]) 0 := by
    intro v
    have hg : HasFDerivAt (fun q ↦ fderiv ℝ z₁ q v)
        ((fderiv ℝ (fderiv ℝ z₁) p).flip v) (p + (0 : ℝ) • v) := by
      simpa using hdf.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    have hγ : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    simpa [Function.comp_def, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
      bilinearIteratedFDerivTwo] using hg.comp_hasDerivAt 0 hγ
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have he₀ : iteratedFDeriv ℝ 2 z₁ p ![e₀, e₀] =
      -Real.sin (f₁ (p 1) - f₁ (p 0)) / (√2 * Real.cos (f₁ (p 0) + f₁ (p 1)) ^ 2) := by
    let ψ₀ : ℝ → ℝ := fun t ↦
      -(deriv f₁ (p 0 + t) / (√2 * Real.cos (f₁ (p 0 + t) + f₁ (p 1))))
    have hev0 : (fun t : ℝ ↦ fderiv ℝ z₁ (p + t • e₀) e₀) =ᶠ[𝓝 0] ψ₀ := by
      have hmem : ∀ᶠ t : ℝ in 𝓝 0, p + t • e₀ ∉ poleSet₁ :=
        (isOpen_poleSet₁_compl.preimage
          (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
          (by simpa using hp)
      filter_upwards [hmem] with t ht
      rw [fderiv_z₁ ht]
      simp [e₀, EuclideanSpace.basisFun_apply, ψ₀]
    have hadd0 : HasDerivAt (fun t : ℝ ↦ p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have hnum0 : HasDerivAt (fun t ↦ deriv f₁ (p 0 + t)) (-Real.sin (2 * f₁ (p 0))) 0 := by
      simpa [Function.comp_def] using (hasDerivAt_deriv_f₁ (p 0 + 0)).comp 0 hadd0
    have hf0_add : HasDerivAt (fun t ↦ f₁ (p 0 + t) + f₁ (p 1)) (deriv f₁ (p 0)) 0 := by
      have h1 : HasDerivAt (fun t ↦ f₁ (p 0 + t)) (deriv f₁ (p 0)) 0 := by
        simpa [Function.comp_def, deriv_f₁] using (hasDerivAt_f₁ (p 0 + 0)).comp 0 hadd0
      exact h1.add_const (f₁ (p 1))
    have hden0 : HasDerivAt (fun t ↦ √2 * Real.cos (f₁ (p 0 + t) + f₁ (p 1)))
        (√2 * (-Real.sin (f₁ (p 0) + f₁ (p 1)) * deriv f₁ (p 0))) 0 := by
      have hcos0 : HasDerivAt (fun t ↦ Real.cos (f₁ (p 0 + t) + f₁ (p 1)))
          (-Real.sin (f₁ (p 0) + f₁ (p 1)) * deriv f₁ (p 0)) 0 := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cos (f₁ (p 0 + 0) + f₁ (p 1))).comp 0 hf0_add
      simpa using hcos0.const_mul √2
    have hden_ne0 : √2 * Real.cos (f₁ (p 0 + 0) + f₁ (p 1)) ≠ 0 := by simpa using hden_ne
    have hψ0 : HasDerivAt ψ₀ _ 0 := (hnum0.fun_div hden0 hden_ne0).fun_neg
    have heq := (hdir e₀).unique (hψ0.congr_of_eventuallyEq hev0)
    rw [heq]
    have hf0' := sq_deriv_f₁ (p 0)
    have hsin0 : Real.sin (f₁ (p 0) + f₁ (p 1)) * Real.cos (2 * f₁ (p 0)) -
        Real.cos (f₁ (p 0) + f₁ (p 1)) * Real.sin (2 * f₁ (p 0)) =
        Real.sin (f₁ (p 1) - f₁ (p 0)) := by
      rw [← Real.sin_sub]
      congr 1
      ring
    simp only [add_zero]
    rw [← hf0'] at hsin0
    have hnum_eq : -Real.sin (2 * f₁ (p 0)) * (√2 * Real.cos (f₁ (p 0) + f₁ (p 1))) -
        deriv f₁ (p 0) * (√2 * (-Real.sin (f₁ (p 0) + f₁ (p 1)) * deriv f₁ (p 0))) =
        √2 * Real.sin (f₁ (p 1) - f₁ (p 0)) := by
      rw [← hsin0]
      ring
    have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
    rw [hnum_eq]
    field_simp [hcos.ne', hsqrt]
  have he₁ : iteratedFDeriv ℝ 2 z₁ p ![e₁, e₁] =
      -Real.sin (f₁ (p 0) - f₁ (p 1)) / (√2 * Real.cos (f₁ (p 0) + f₁ (p 1)) ^ 2) := by
    let ψ₁ : ℝ → ℝ := fun t ↦
      -(deriv f₁ (p 1 + t) / (√2 * Real.cos (f₁ (p 0) + f₁ (p 1 + t))))
    have hev1 : (fun t : ℝ ↦ fderiv ℝ z₁ (p + t • e₁) e₁) =ᶠ[𝓝 0] ψ₁ := by
      have hmem : ∀ᶠ t : ℝ in 𝓝 0, p + t • e₁ ∉ poleSet₁ :=
        (isOpen_poleSet₁_compl.preimage
          (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
          (by simpa using hp)
      filter_upwards [hmem] with t ht
      rw [fderiv_z₁ ht]
      simp [e₁, EuclideanSpace.basisFun_apply, ψ₁]
    have hadd1 : HasDerivAt (fun t : ℝ ↦ p 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have hnum1 : HasDerivAt (fun t ↦ deriv f₁ (p 1 + t)) (-Real.sin (2 * f₁ (p 1))) 0 := by
      simpa [Function.comp_def] using (hasDerivAt_deriv_f₁ (p 1 + 0)).comp 0 hadd1
    have hf1_add : HasDerivAt (fun t ↦ f₁ (p 0) + f₁ (p 1 + t)) (deriv f₁ (p 1)) 0 := by
      have h1 : HasDerivAt (fun t ↦ f₁ (p 1 + t)) (deriv f₁ (p 1)) 0 := by
        simpa [Function.comp_def, deriv_f₁] using (hasDerivAt_f₁ (p 1 + 0)).comp 0 hadd1
      exact h1.const_add (f₁ (p 0))
    have hden1 : HasDerivAt (fun t ↦ √2 * Real.cos (f₁ (p 0) + f₁ (p 1 + t)))
        (√2 * (-Real.sin (f₁ (p 0) + f₁ (p 1)) * deriv f₁ (p 1))) 0 := by
      have hcos1 : HasDerivAt (fun t ↦ Real.cos (f₁ (p 0) + f₁ (p 1 + t)))
          (-Real.sin (f₁ (p 0) + f₁ (p 1)) * deriv f₁ (p 1)) 0 := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cos (f₁ (p 0) + f₁ (p 1 + 0))).comp 0 hf1_add
      simpa using hcos1.const_mul √2
    have hden_ne1 : √2 * Real.cos (f₁ (p 0) + f₁ (p 1 + 0)) ≠ 0 := by simpa using hden_ne
    have hψ1 : HasDerivAt ψ₁ _ 0 := (hnum1.fun_div hden1 hden_ne1).fun_neg
    have heq := (hdir e₁).unique (hψ1.congr_of_eventuallyEq hev1)
    rw [heq]
    have hf1' := sq_deriv_f₁ (p 1)
    have hsin1 : Real.sin (f₁ (p 0) + f₁ (p 1)) * Real.cos (2 * f₁ (p 1)) -
        Real.cos (f₁ (p 0) + f₁ (p 1)) * Real.sin (2 * f₁ (p 1)) =
        Real.sin (f₁ (p 0) - f₁ (p 1)) := by
      rw [← Real.sin_sub]
      congr 1
      ring
    simp only [add_zero]
    rw [← hf1'] at hsin1
    have hnum_eq : -Real.sin (2 * f₁ (p 1)) * (√2 * Real.cos (f₁ (p 0) + f₁ (p 1))) -
        deriv f₁ (p 1) * (√2 * (-Real.sin (f₁ (p 0) + f₁ (p 1)) * deriv f₁ (p 1))) =
        √2 * Real.sin (f₁ (p 0) - f₁ (p 1)) := by
      rw [← hsin1]
      ring
    have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
    rw [hnum_eq]
    field_simp [hcos.ne', hsqrt]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis z₁
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  rw [Fin.sum_univ_two]
  change iteratedFDeriv ℝ 2 z₁ p ![e₀, e₀] + iteratedFDeriv ℝ 2 z₁ p ![e₁, e₁] = 0
  rw [he₀, he₁, ← add_div, ← neg_add,
    show f₁ (p 1) - f₁ (p 0) = -(f₁ (p 0) - f₁ (p 1)) by ring,
    Real.sin_neg, neg_add_cancel, neg_zero, zero_div]

theorem harmonicOnNhd_z₁ : InnerProductSpace.HarmonicOnNhd z₁ poleSet₁ᶜ := by
  intro p hp
  refine ⟨(contDiffAt_z₁ hp).of_le (by norm_num), ?_⟩
  filter_upwards [isOpen_poleSet₁_compl.mem_nhds hp] with q hq
  exact laplacian_z₁_eq_zero hq

/-! ### Periodicity, symmetries, and literal-line erratum -/

theorem poleSet₁_add_period_x (p : EuclideanSpace ℝ (Fin 2)) :
    p + WithLp.toLp 2 ![4 * x₀, 0] ∈ poleSet₁ ↔ p ∈ poleSet₁ := by
  rw [← not_iff_not, ← abs_f₁_add_f₁_lt_pi_div_two_iff, ← abs_f₁_add_f₁_lt_pi_div_two_iff]
  simp [f₁_add_four_mul_x₀]

theorem poleSet₁_add_period_y (p : EuclideanSpace ℝ (Fin 2)) :
    p + WithLp.toLp 2 ![0, 4 * x₀] ∈ poleSet₁ ↔ p ∈ poleSet₁ := by
  rw [← not_iff_not, ← abs_f₁_add_f₁_lt_pi_div_two_iff, ← abs_f₁_add_f₁_lt_pi_div_two_iff]
  simp [f₁_add_four_mul_x₀]

theorem z₁_add_period_x (p : EuclideanSpace ℝ (Fin 2)) :
    z₁ (p + WithLp.toLp 2 ![4 * x₀, 0]) = z₁ p := by
  simp [z₁_def, f₁_add_four_mul_x₀]

theorem z₁_add_period_y (p : EuclideanSpace ℝ (Fin 2)) :
    z₁ (p + WithLp.toLp 2 ![0, 4 * x₀]) = z₁ p := by
  simp [z₁_def, f₁_add_four_mul_x₀]

theorem linearIndependent_periods₁ :
    LinearIndependent ℝ ![WithLp.toLp 2 ![4 * x₀, 0], WithLp.toLp 2 ![0, 4 * x₀]] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, add_zero, zero_add] at h0 h1
  have hx : (4 * x₀ : ℝ) ≠ 0 := (mul_pos (by norm_num) x₀_pos).ne'
  fin_cases i
  · exact mul_eq_zero.mp h0 |>.resolve_right hx
  · exact mul_eq_zero.mp h1 |>.resolve_right hx

theorem poleSet₁_rot_Lm (m : ℤ) (x y : ℝ) :
    WithLp.toLp 2 ![4 * m * x₀ - y, 4 * m * x₀ - x] ∈ poleSet₁ ↔
      WithLp.toLp 2 ![x, y] ∈ poleSet₁ := by
  rw [← not_iff_not, ← abs_f₁_add_f₁_lt_pi_div_two_iff, ← abs_f₁_add_f₁_lt_pi_div_two_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show 4 * (m : ℝ) * x₀ - y = -y + 4 * m * x₀ by ring,
    show 4 * (m : ℝ) * x₀ - x = -x + 4 * m * x₀ by ring,
    f₁_add_four_int_mul_x₀, f₁_add_four_int_mul_x₀, f₁_neg, f₁_neg,
    show -f₁ y + -f₁ x = -(f₁ x + f₁ y) by ring, abs_neg]

theorem z₁_rot_Lm (m : ℤ) (x y : ℝ) :
    z₁ (WithLp.toLp 2 ![4 * m * x₀ - y, 4 * m * x₀ - x]) =
      -z₁ (WithLp.toLp 2 ![x, y]) := by
  simp only [z₁_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show 4 * (m : ℝ) * x₀ - y = -y + 4 * m * x₀ by ring,
    show 4 * (m : ℝ) * x₀ - x = -x + 4 * m * x₀ by ring,
    f₁_add_four_int_mul_x₀, f₁_add_four_int_mul_x₀, f₁_neg, f₁_neg,
    show -f₁ y + -f₁ x = -(f₁ x + f₁ y) by ring, Real.sin_neg, artanh_neg, mul_neg, neg_mul]

theorem mem_sigma₁_line_Lm (m : ℤ) (x : ℝ) :
    WithLp.toLp 2 ![x, -x + 4 * m * x₀] ∉ poleSet₁ ∧
      z₁ (WithLp.toLp 2 ![x, -x + 4 * m * x₀]) = 0 := by
  have hsum : f₁ x + f₁ (-x + 4 * m * x₀) = 0 := by
    rw [f₁_add_four_int_mul_x₀, f₁_neg, add_neg_cancel]
  refine ⟨?_, ?_⟩
  · rw [← abs_f₁_add_f₁_lt_pi_div_two_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsum, abs_zero]
    exact Real.pi_div_two_pos
  · simp [z₁_def, hsum]

theorem poleSet₁_rot_Lpowm (m : ℤ) (x y : ℝ) :
    WithLp.toLp 2 ![y - (4 * m - 2) * x₀, x + (4 * m - 2) * x₀] ∈ poleSet₁ ↔
      WithLp.toLp 2 ![x, y] ∈ poleSet₁ := by
  rw [← not_iff_not, ← abs_f₁_add_f₁_lt_pi_div_two_iff, ← abs_f₁_add_f₁_lt_pi_div_two_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show y - (4 * (m : ℝ) - 2) * x₀ = (y + 2 * x₀) + 4 * (-m : ℤ) * x₀ by push_cast; ring,
    show x + (4 * (m : ℝ) - 2) * x₀ = (x + 2 * x₀) + 4 * (m - 1 : ℤ) * x₀ by push_cast; ring,
    f₁_add_four_int_mul_x₀, f₁_add_four_int_mul_x₀, f₁_add_two_mul_x₀, f₁_add_two_mul_x₀,
    show -f₁ y + -f₁ x = -(f₁ x + f₁ y) by ring, abs_neg]

theorem z₁_rot_Lpowm (m : ℤ) (x y : ℝ) :
    z₁ (WithLp.toLp 2 ![y - (4 * m - 2) * x₀, x + (4 * m - 2) * x₀]) =
      -z₁ (WithLp.toLp 2 ![x, y]) := by
  simp only [z₁_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show y - (4 * (m : ℝ) - 2) * x₀ = (y + 2 * x₀) + 4 * (-m : ℤ) * x₀ by push_cast; ring,
    show x + (4 * (m : ℝ) - 2) * x₀ = (x + 2 * x₀) + 4 * (m - 1 : ℤ) * x₀ by push_cast; ring,
    f₁_add_four_int_mul_x₀, f₁_add_four_int_mul_x₀, f₁_add_two_mul_x₀, f₁_add_two_mul_x₀,
    show -f₁ y + -f₁ x = -(f₁ x + f₁ y) by ring, Real.sin_neg, artanh_neg, mul_neg, neg_mul]

theorem mem_sigma₁_line_Lpowm (m : ℤ) (x : ℝ) :
    WithLp.toLp 2 ![x, x + (4 * m - 2) * x₀] ∉ poleSet₁ ∧
      z₁ (WithLp.toLp 2 ![x, x + (4 * m - 2) * x₀]) = 0 := by
  have hsum : f₁ x + f₁ (x + (4 * m - 2) * x₀) = 0 := by
    rw [show x + (4 * (m : ℝ) - 2) * x₀ = (x + 2 * x₀) + 4 * (m - 1 : ℤ) * x₀ by push_cast; ring,
      f₁_add_four_int_mul_x₀, f₁_add_two_mul_x₀, add_neg_cancel]
  refine ⟨?_, ?_⟩
  · rw [← abs_f₁_add_f₁_lt_pi_div_two_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsum, abs_zero]
    exact Real.pi_div_two_pos
  · simp [z₁_def, hsum]

theorem poleSet₁_reflect_x (m : ℤ) (x y : ℝ) :
    WithLp.toLp 2 ![2 * ((2 * m - 1 : ℝ) * x₀) - x, y] ∈ poleSet₁ ↔
      WithLp.toLp 2 ![x, y] ∈ poleSet₁ := by
  rw [← not_iff_not, ← abs_f₁_add_f₁_lt_pi_div_two_iff, ← abs_f₁_add_f₁_lt_pi_div_two_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f₁_reflect_odd_x₀]

theorem poleSet₁_reflect_y (m : ℤ) (x y : ℝ) :
    WithLp.toLp 2 ![x, 2 * ((2 * m - 1 : ℝ) * x₀) - y] ∈ poleSet₁ ↔
      WithLp.toLp 2 ![x, y] ∈ poleSet₁ := by
  rw [← not_iff_not, ← abs_f₁_add_f₁_lt_pi_div_two_iff, ← abs_f₁_add_f₁_lt_pi_div_two_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f₁_reflect_odd_x₀]

theorem z₁_reflect_x (m : ℤ) (x y : ℝ) :
    z₁ (WithLp.toLp 2 ![2 * ((2 * m - 1 : ℝ) * x₀) - x, y]) =
      z₁ (WithLp.toLp 2 ![x, y]) := by
  simp only [z₁_def, Matrix.cons_val_zero, Matrix.cons_val_one, f₁_reflect_odd_x₀]

theorem z₁_reflect_y (m : ℤ) (x y : ℝ) :
    z₁ (WithLp.toLp 2 ![x, 2 * ((2 * m - 1 : ℝ) * x₀) - y]) =
      z₁ (WithLp.toLp 2 ![x, y]) := by
  simp only [z₁_def, Matrix.cons_val_zero, Matrix.cons_val_one, f₁_reflect_odd_x₀]

theorem z₁_orthogonal_vertical_x (m : ℤ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ poleSet₁)
    (hx : p 0 = (2 * m - 1 : ℝ) * x₀) :
    fderiv ℝ z₁ p (EuclideanSpace.single 0 1) = 0 := by
  rw [fderiv_z₁ hp]
  simp [hx, deriv_f₁_odd_x₀]

theorem z₁_orthogonal_vertical_y (m : ℤ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ poleSet₁)
    (hy : p 1 = (2 * m - 1 : ℝ) * x₀) :
    fderiv ℝ z₁ p (EuclideanSpace.single 1 1) = 0 := by
  rw [fderiv_z₁ hp]
  simp [hy, deriv_f₁_odd_x₀]

/-- Counterexample refuting the unscaled shifted-diagonal formula `L^0 = {(x, x - 2, 0)}` (where
the quarter-period factor `x₀` was omitted): at `(11 / 10, -9 / 10, 0)` both coordinates lie in
`(-x₀, x₀)`, yet the point does not lie on `Σ₁`. -/
theorem not_mem_sigma₁_literal_L0 :
    (11 / 10 : ℝ) ∈ Set.Ioo (-x₀) x₀ ∧
      (-9 / 10 : ℝ) ∈ Set.Ioo (-x₀) x₀ ∧
      f₁ (11 / 10) + f₁ (-9 / 10) + h₁ 0 ≠ 0 := by
  have hx0 := eleven_div_ten_lt_x₀
  have h1 : (11 / 10 : ℝ) ∈ Set.Ioo (-x₀) x₀ := ⟨by linarith, hx0⟩
  have h2 : (-9 / 10 : ℝ) ∈ Set.Ioo (-x₀) x₀ := ⟨by linarith, by linarith⟩
  refine ⟨h1, h2, ?_⟩
  have hlt : f₁ (9 / 10) < f₁ (11 / 10) :=
    strictMonoOn_f₁ ⟨by linarith, by linarith⟩ ⟨by linarith, hx0.le⟩ (by norm_num)
  have hneg : f₁ (-9 / 10) = -f₁ (9 / 10) := by
    rw [show (-9 / 10 : ℝ) = -(9 / 10) by norm_num, f₁_neg]
  rw [hneg, h₁_zero, add_zero]
  linarith

end Papers.arxiv_2605_13033
