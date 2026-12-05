module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Vitaly
   Khamitov, Alexander Stokolos, "Analytic summation of series involving higher-order
   derivatives of Chebyshev polynomials of the second kind and their applications to convolved
   linear recurrent sequences", arXiv:2605.03200, https://arxiv.org/abs/2605.03200. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03200.BoundarySpecializations
public import Papers.arxiv_2605_03200.ConvolvedSequences
public import Papers.arxiv_2605_03200.Defs
public import Papers.arxiv_2605_03200.GammaAndGegenbauer
public import Papers.arxiv_2605_03200.MainSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Formula Discrepancies

This module establishes concrete counterexamples on canonical carriers for five formula
discrepancies observed in `arXiv:2605.03200`:

1. Explicit closed forms for convolved `k`-section Fibonacci numbers at `N = 3` (sign of the
   `(-1)^k` term) and `N = 4` (leading coefficient `1 / 2` versus `1 / 6`), evaluated at
   `k = 1, s = 0` on canonical `Nat.lucas`.
2. The outer series Chebyshev representation on `{‖z‖ > 1}` with radicand `z / (1 - z)` instead
   of `z / (z - 1)`, refuted at `N = 2, z = 2` for every square-root branch as well as for the
   principal complex power.
3. The principal-branch square-root evaluation of the convolved Fibonacci series at `z = I / 2`
   for even index `N = 2`, where collapsing `(I / 2) / (1 - I / 2)^(1/2)` into
   `(-(2 + I) / 10)^(1/2)` reverses the sign under the principal branch.
4. The unit-circle analytic continuation and radial Abel limit for convolved Pell numbers
   `convolvedPell σ N` at `w = I` (`t = π / 2`), where the phase exponent `(3 N - 5) π / 8`
   differs in sign from `(5 - 3 N) π / 8` at `N = 1`.
5. The Gamma-quotient series without the alternating factor `(-1)^σ`, shown to converge
   absolutely at `z = -1 / 2` to a value distinct from `Γ(z) 2^(-z / 2) sin(z π / 4)`.

All results are proved under standard Lean axioms.

## Main declarations

- `counterexample_convolvedFibSection_three_printed`,
  `counterexample_convolvedFibSection_four_printed`: small-index `Φ_{3,k}^{(s)}` and `Φ_{4,k}^{(s)}`
  counterexamples at `k = 1, s = 0`.
- `outer_series_at_two`, `counterexample_outer_series_printed_any_branch`,
  `counterexample_outer_series_printed_cpow`: branch-independent and principal-branch refutations
  of radicand `z / (1 - z)` in `\label{eq11}` at `N = 2, z = 2`.
- `convolvedFib_half_I_two_tsum`, `counterexample_convolvedFib_half_I_principal_branch`:
  principal-branch sign refutation for `\label{cor1}` at `N = 2`.
- `convolvedPell_analyticCont_I_one_eq`, `convolvedPell_analyticCont_I_one_printed_eq`,
  `counterexample_convolvedPell_analyticCont_I_printed`,
  `not_tendsto_convolvedPell_abel_I_one_printed`: analytic-continuation and radial Abel limit
  refutations of phase exponent `(3 N - 5) π / 8` on `convolvedPell σ 1` at `w = I`.
- `gamma_series_non_alternating_neg_half_tsum`, `counterexample_gamma_series_non_alternating`:
  refutation of non-alternating `\label{eq15}` at `z = -1 / 2`.

## Source correspondence

- `main.tex` (arXiv:2605.03200): lines 142–143, 281,
  353, 427, and 527.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and cross-references to the
repaired theorems proved in `ConvolvedSequences.lean`, `MainSeries.lean`, `Applications.lean`,
`BoundarySpecializations.lean`, and `GammaAndGegenbauer.lean`.
-/

public section

namespace Papers.arxiv_2605_03200

/-! ### Private complex-power and trigonometric helpers -/

private lemma cpow_half_sq_of_ne_zero {u : ℂ} (hu : u ≠ 0) :
    (u ^ ((1 : ℂ) / 2)) ^ 2 = u := by
  rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log u * ((1 : ℂ) / 2)) = Complex.log u by push_cast; ring,
    Complex.exp_log hu]

private lemma cpow_half_pow_three_inv {u : ℂ} (hu : u ≠ 0) :
    u ^ (-(((2 : ℂ) + 1) / 2)) = ((u ^ ((1 : ℂ) / 2)) ^ 3)⁻¹ := by
  rw [Complex.cpow_def_of_ne_zero hu, Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
    ← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma cpow_half_re_pos_and_im_neg {z : ℂ} (hz : z.im < 0) :
    0 < (z ^ ((1 : ℂ) / 2)).re ∧ (z ^ ((1 : ℂ) / 2)).im < 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr hz
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hhalf_neg : z.arg / 2 < 0 := by linarith
  have hhalf_gt : -(Real.pi / 2) < z.arg / 2 := by linarith
  have hcos : 0 < Real.cos (z.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨hhalf_gt, by linarith [Real.pi_pos]⟩
  have hsin : Real.sin (z.arg / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt hhalf_neg (by linarith [Real.pi_pos])
  rw [Complex.cpow_def_of_ne_zero hz0]
  have hre : (Complex.log z * ((1 : ℂ) / 2)).re = Real.log ‖z‖ / 2 := by
    simp [Complex.log_re]
    ring
  have him : (Complex.log z * ((1 : ℂ) / 2)).im = z.arg / 2 := by
    simp [Complex.log_im]
    ring
  rw [Complex.exp_re, Complex.exp_im, hre, him]
  exact ⟨mul_pos (Real.exp_pos _) hcos, mul_neg_of_pos_of_neg (Real.exp_pos _) hsin⟩

private lemma two_cpow_three_halves_sq :
    ((2 : ℂ) ^ (((2 : ℂ) + 1) / 2)) ^ 2 = 8 := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [Complex.cpow_def_of_ne_zero h2, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log 2 * (((2 : ℂ) + 1) / 2)) =
        ((3 : ℕ) : ℂ) * Complex.log 2 by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_log h2]
  norm_num

private lemma two_cpow_neg_half_eq_inv_sqrt :
    (2 : ℂ) ^ (-(((1 : ℂ) + 1) / 4)) = (Real.sqrt 2 : ℂ)⁻¹ := by
  have hexp : -(((1 : ℂ) + 1) / 4) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  simp

private lemma exp_neg_pi_div_four_mul_I :
    Complex.exp (((3 * (1 : ℂ) - 5) * Real.pi / 8) * Complex.I) =
      (Real.sqrt 2 / 2 : ℂ) - (Real.sqrt 2 / 2 : ℂ) * Complex.I := by
  have hexp : ((3 * (1 : ℂ) - 5) * Real.pi / 8) * Complex.I =
      ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-! ### Convolved `k`-section Fibonacci formulas at `N = 3` and `N = 4` -/

/-- At `k = 1, s = 0`, the convolved `k`-section Fibonacci number `convolvedFibSection 1 0 3`
equals `2`, whereas the expression with `+ (s + 1) (-1)^k` evaluates to `0`. -/
theorem counterexample_convolvedFibSection_three_printed :
    (convolvedFibSection 1 0 3 : ℚ) ≠
      (1 / 2 : ℚ) * ((0 : ℚ) + 1) * ((0 : ℚ) + 2) * (Nat.lucas 1 : ℚ) ^ 2 +
        ((0 : ℚ) + 1) * (-1 : ℚ) ^ (1 : ℕ) := by
  rw [convolvedFibSection_zero, fibSection_k_one, show Nat.fib 3 = 2 by decide, Nat.lucas_one]
  norm_num

/-- At `k = 1, s = 0`, the convolved `k`-section Fibonacci number `convolvedFibSection 1 0 4`
equals `3`, whereas the expression with leading coefficient `1 / 2` instead of `1 / 6`
evaluates to `5`. -/
theorem counterexample_convolvedFibSection_four_printed :
    (convolvedFibSection 1 0 4 : ℚ) ≠
      (1 / 2 : ℚ) * ((0 : ℚ) + 1) * ((0 : ℚ) + 2) * ((0 : ℚ) + 3) * (Nat.lucas 1 : ℚ) ^ 3 -
        ((0 : ℚ) + 1) * ((0 : ℚ) + 2) * (-1 : ℚ) ^ (1 : ℕ) * (Nat.lucas 1 : ℚ) := by
  rw [convolvedFibSection_zero, fibSection_k_one, show Nat.fib 4 = 3 by decide, Nat.lucas_one]
  norm_num

/-! ### Outer Chebyshev derivative series with radicand `z / (1 - z)` -/

/-- Exact evaluation of the outer scaled Chebyshev derivative series at `N = 2` and `z = 2`
(satisfying `1 < ‖(2 : ℂ)‖`): the series sums to `16`. -/
theorem outer_series_at_two :
    (∑' σ : ℕ, ((2 : ℂ)⁻¹) ^ σ * chebyshevUDerivScaled 2 σ 2) = 16 := by
  have hz : 1 < ‖(2 : ℂ)‖ := by norm_num
  rw [tsum_inv_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 2) hz, outerRationalSum_two]
  norm_num

/-- Branch-independent refutation of the outer Chebyshev series formula with radicand
`z / (1 - z)` at `N = 2` and `z = 2`: for every square root `w` of `2 / (1 - 2) = -2`, the
square of the left-hand side is `256`, whereas the square of the right-hand side is `-256`. -/
theorem counterexample_outer_series_printed_any_branch :
    ∀ w : ℂ, w ^ 2 = (2 : ℂ) / (1 - 2) →
      (∑' σ : ℕ, ((2 : ℂ)⁻¹) ^ σ * chebyshevUDerivScaled 2 σ 2) ≠
        ((2 : ℂ) / (2 - 1)) ^ (((2 : ℂ) + 1) / 2) *
          (Polynomial.Chebyshev.U ℂ ((2 : ℤ) - 1)).eval (2 * w) := by
  intro w hw hEq
  rw [outer_series_at_two] at hEq
  have hsq := congrArg (fun x : ℂ ↦ x ^ 2) hEq
  have hU : (Polynomial.Chebyshev.U ℂ ((2 : ℤ) - 1)).eval (2 * w) = 4 * w := by
    rw [show ((2 : ℤ) - 1) = 1 by decide, Polynomial.Chebyshev.U_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  have hbase : (2 : ℂ) / (2 - 1) = 2 := by norm_num
  have hw' : w ^ 2 = -2 := by rw [hw]; norm_num
  rw [hbase, hU, mul_pow, two_cpow_three_halves_sq, mul_pow, hw'] at hsq
  norm_num at hsq

/-- Principal-branch specialization of `counterexample_outer_series_printed_any_branch` at
`N = 2` and `z = 2`. -/
theorem counterexample_outer_series_printed_cpow :
    (∑' σ : ℕ, ((2 : ℂ)⁻¹) ^ σ * chebyshevUDerivScaled 2 σ 2) ≠
      ((2 : ℂ) / (2 - 1)) ^ (((2 : ℂ) + 1) / 2) *
        (Polynomial.Chebyshev.U ℂ ((2 : ℤ) - 1)).eval
          (2 * ((2 : ℂ) / (1 - 2)) ^ ((1 : ℂ) / 2)) := by
  refine counterexample_outer_series_printed_any_branch (((2 : ℂ) / (1 - 2)) ^ ((1 : ℂ) / 2)) ?_
  exact cpow_half_sq_of_ne_zero (by norm_num)

/-! ### Principal square-root branch sign for convolved Fibonacci series at `z = I / 2` -/

/-- Exact evaluation of the convolved Fibonacci series at `z = I / 2` and `N = 2`: the sum
equals `1 / (1 - I / 2) ^ 2 = 4 / 25 * (3 + 4 * I)`. -/
theorem convolvedFib_half_I_two_tsum :
    (∑' σ : ℕ, (Complex.I / 2) ^ σ * (convolvedFib σ 2 : ℂ)) =
      (1 - Complex.I / 2) ^ (-2 : ℤ) := by
  have hz : ‖Complex.I / 2‖ < 1 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  have hsum := (hasSum_pow_mul_add_one hz).tsum_eq
  have hcongr :
      (∑' σ : ℕ, (Complex.I / 2) ^ σ * (convolvedFib σ 2 : ℂ)) =
        ∑' σ : ℕ, (Complex.I / 2) ^ σ * ((σ : ℂ) + 1) := by
    refine tsum_congr fun σ ↦ ?_
    rw [convolvedFib_two]
    push_cast
    rfl
  rw [hcongr, hsum, zpow_neg, zpow_two, one_div, sq]

/-- At `N = 2`, evaluating the convolved Fibonacci series at `z = I / 2` using the principal
complex square root of `-(2 + I) / 10` differs from the true sum: both `(1 - I / 2)^(1/2)` and
`(-(2 + I) / 10)^(1/2)` lie in the open fourth quadrant, so their product has strictly negative
imaginary part and cannot equal `I / 2`. -/
theorem counterexample_convolvedFib_half_I_principal_branch :
    (∑' σ : ℕ, (Complex.I / 2) ^ σ * (convolvedFib σ 2 : ℂ)) ≠
      (-Complex.I) ^ (2 - 1) * (1 - Complex.I / 2) ^ (-(((2 : ℂ) + 1) / 2)) *
        (Polynomial.Chebyshev.U ℂ ((2 : ℤ) - 1)).eval
          ((-(2 + Complex.I) / 10 : ℂ) ^ ((1 : ℂ) / 2)) := by
  intro hEq
  set u : ℂ := 1 - Complex.I / 2
  set v : ℂ := -(2 + Complex.I) / 10
  have hu_im : u.im < 0 := by simp [u]
  have hv_im : v.im < 0 := by simp [v]; norm_num
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_im
  have hsu_ne : u ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hu0]
    exact Complex.exp_ne_zero _
  have hsu_sq : (u ^ ((1 : ℂ) / 2)) ^ 2 = u := cpow_half_sq_of_ne_zero hu0
  have hu_quad := cpow_half_re_pos_and_im_neg hu_im
  have hv_quad := cpow_half_re_pos_and_im_neg hv_im
  rw [convolvedFib_half_I_two_tsum] at hEq
  change u ^ (-2 : ℤ) =
    (-Complex.I) ^ (2 - 1) * u ^ (-(((2 : ℂ) + 1) / 2)) *
      (Polynomial.Chebyshev.U ℂ ((2 : ℤ) - 1)).eval (v ^ ((1 : ℂ) / 2)) at hEq
  rw [show (2 - 1 : ℕ) = 1 by decide, pow_one, cpow_half_pow_three_inv hu0,
    show ((2 : ℤ) - 1) = 1 by decide, Polynomial.Chebyshev.U_one] at hEq
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hEq
  have hmul := congrArg (fun x : ℂ ↦ (Complex.I / 2) * (u ^ ((1 : ℂ) / 2)) ^ 4 * x) hEq
  have hlhs : (Complex.I / 2) * (u ^ ((1 : ℂ) / 2)) ^ 4 * u ^ (-2 : ℤ) = Complex.I / 2 := by
    have hpow4 : (u ^ ((1 : ℂ) / 2)) ^ 4 = u ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsu_sq]
    rw [hpow4, zpow_neg, show (u ^ (2 : ℤ)) = u ^ (2 : ℕ) by rfl,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hu0), mul_one]
  have hrhs :
      (Complex.I / 2) * (u ^ ((1 : ℂ) / 2)) ^ 4 *
          ((-Complex.I) * ((u ^ ((1 : ℂ) / 2)) ^ 3)⁻¹ * (2 * v ^ ((1 : ℂ) / 2))) =
        u ^ ((1 : ℂ) / 2) * v ^ ((1 : ℂ) / 2) := by
    have hpow3 : (u ^ ((1 : ℂ) / 2)) ^ 3 ≠ 0 := pow_ne_zero 3 hsu_ne
    have hI : (Complex.I / 2) * (-Complex.I) * 2 = 1 := by
      linear_combination -Complex.I_sq
    calc
      (Complex.I / 2) * (u ^ ((1 : ℂ) / 2)) ^ 4 *
          ((-Complex.I) * ((u ^ ((1 : ℂ) / 2)) ^ 3)⁻¹ * (2 * v ^ ((1 : ℂ) / 2)))
        = ((Complex.I / 2) * (-Complex.I) * 2) *
            (((u ^ ((1 : ℂ) / 2)) ^ 3 * ((u ^ ((1 : ℂ) / 2)) ^ 3)⁻¹) *
              (u ^ ((1 : ℂ) / 2) * v ^ ((1 : ℂ) / 2))) := by ring
      _ = u ^ ((1 : ℂ) / 2) * v ^ ((1 : ℂ) / 2) := by
          rw [hI, mul_inv_cancel₀ hpow3, one_mul, one_mul]
  rw [hlhs, hrhs] at hmul
  have him_eq := congrArg Complex.im hmul
  rw [Complex.mul_im] at him_eq
  have hI_im : (Complex.I / 2).im = 1 / 2 := by simp
  rw [hI_im] at him_eq
  have hneg : (u ^ ((1 : ℂ) / 2)).re * (v ^ ((1 : ℂ) / 2)).im +
      (u ^ ((1 : ℂ) / 2)).im * (v ^ ((1 : ℂ) / 2)).re < 0 :=
    add_neg (mul_neg_of_pos_of_neg hu_quad.1 hv_quad.2)
      (mul_neg_of_neg_of_pos hu_quad.2 hv_quad.1)
  linarith

/-! ### Phase exponent in the analytic continuation for convolved Pell numbers at `z = I` -/

/-- Exact evaluation of the analytic continuation `convolvedPellRational 1 I` of
`∑' σ, w ^ σ * convolvedPell σ 1` at `w = I`: the value is `1 / 2 + I / 2`. -/
theorem convolvedPell_analyticCont_I_one_eq :
    convolvedPellRational 1 Complex.I = 1 / 2 + Complex.I / 2 :=
  convolvedPell_analyticCont_I_one

/-- Evaluation at `N = 1` of the expression with phase exponent `(3 N - 5) π / 8`: the value is
`1 / 2 - I / 2`. -/
theorem convolvedPell_analyticCont_I_one_printed_eq :
    (2 : ℂ) ^ (-(((1 : ℂ) + 1) / 4)) *
        Complex.exp (((3 * (1 : ℂ) - 5) * Real.pi / 8) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((1 : ℤ) - 1)).eval
          ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))) =
      1 / 2 - Complex.I / 2 := by
  rw [show ((1 : ℤ) - 1) = 0 by decide, Polynomial.Chebyshev.U_zero, Polynomial.eval_one,
    mul_one, two_cpow_neg_half_eq_inv_sqrt, exp_neg_pi_div_four_mul_I]
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hsqrt]

/-- At `N = 1`, for every function `f` analytic on `ℂ \ {1}` agreeing with the `convolvedPell`
generating series `∑' σ, w ^ σ * (convolvedPell σ 1 : ℂ)` on `{‖w‖ < 1}` (in particular
`f = convolvedPellRational 1`), `f I = 1 / 2 + I / 2`, whereas the formula with phase exponent
`(3 N - 5) π / 8` evaluates to `1 / 2 - I / 2`. -/
theorem counterexample_convolvedPell_analyticCont_I_printed {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {w : ℂ | w ≠ 1})
    (hagree : ∀ w : ℂ, ‖w‖ < 1 → f w = ∑' σ : ℕ, w ^ σ * (convolvedPell σ 1 : ℂ)) :
    f Complex.I ≠
      (2 : ℂ) ^ (-(((1 : ℂ) + 1) / 4)) *
        Complex.exp (((3 * (1 : ℂ) - 5) * Real.pi / 8) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((1 : ℤ) - 1)).eval
          ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))) := by
  have hI1 : (Complex.I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [eqOn_convolvedPellRational_of_analyticOnNhd (by decide : 1 ≤ 1) hf hagree hI1,
    convolvedPell_analyticCont_I_one_eq, convolvedPell_analyticCont_I_one_printed_eq]
  intro hEq
  have him := congrArg Complex.im hEq
  simp at him
  linarith

/-- Radial Abel limit refutation at `N = 1` directly on `convolvedPell σ 1`:
`lim_{r → 1⁻} ∑' σ, (r I)^σ * convolvedPell σ 1 = 1 / 2 + I / 2`, so the radial Abel limit does
not converge to the printed expression with phase exponent `(3 N - 5) π / 8`. -/
theorem not_tendsto_convolvedPell_abel_I_one_printed :
    ¬ Filter.Tendsto
        (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (convolvedPell σ 1 : ℂ))
        (nhdsWithin 1 (Set.Iio 1))
        (nhds
          ((2 : ℂ) ^ (-(((1 : ℂ) + 1) / 4)) *
            Complex.exp (((3 * (1 : ℂ) - 5) * Real.pi / 8) * Complex.I) *
            (Polynomial.Chebyshev.U ℂ ((1 : ℤ) - 1)).eval
              ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))))) := by
  intro hlim
  have htrue := tendsto_convolvedPell_abel_I_rational (by decide : 1 ≤ 1)
  rw [convolvedPell_analyticCont_I_one_eq] at htrue
  rw [convolvedPell_analyticCont_I_one_printed_eq] at hlim
  have hbot : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Iio 1)) := nhdsLT_neBot (1 : ℝ)
  have hEq : (1 / 2 + Complex.I / 2 : ℂ) = 1 / 2 - Complex.I / 2 :=
    tendsto_nhds_unique htrue hlim
  have him := congrArg Complex.im hEq
  simp at him
  linarith

/-! ### Non-alternating Gamma-quotient series at `z = -1 / 2` -/

private lemma neg_half_ne_neg_nat (n : ℕ) : (-1 / 2 : ℂ) ≠ -(n : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
  have hnat : 2 * n = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
  omega

/-- Exact evaluation of the non-alternating Gamma-quotient series at `z = -1 / 2` (satisfying
`z.re < 0`, `‖z‖ < 1`, and `z ∉ ℤ_{≤ 0}`): the series is summable and sums to
`-Γ(-1 / 2) * 2^(-1 / 2)`. -/
theorem gamma_series_non_alternating_neg_half_tsum :
    (∑' σ : ℕ,
        Complex.Gamma ((-1 / 2 : ℂ) + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))) =
      -Complex.Gamma (-1 / 2 : ℂ) * (2 : ℂ) ^ (-(-1 / 2 : ℂ) - 1) := by
  have hz_re : (-1 / 2 : ℂ).re < 0 := by norm_num
  exact (hasSum_gamma_non_alternating hz_re neg_half_ne_neg_nat).tsum_eq

/-- At `z = -1 / 2`, the non-alternating Gamma-quotient series is summable (in fact absolutely
summable), yet its sum `-Γ(-1 / 2) * 2^(-1 / 2)` differs from
`Γ(-1 / 2) * 2^(1 / 4) * sin(-π / 8) = -Γ(-1 / 2) * 2^(1 / 4) * sin(π / 8)`: squaring the
positive real factors yields `1 / 2 ≠ (√2 - 1) / 2`. -/
theorem counterexample_gamma_series_non_alternating :
    Summable (fun σ : ℕ ↦
      Complex.Gamma ((-1 / 2 : ℂ) + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))) ∧
    (∑' σ : ℕ,
      Complex.Gamma ((-1 / 2 : ℂ) + 2 * σ + 1) / Complex.Gamma (2 + 2 * (σ : ℂ))) ≠
      Complex.Gamma (-1 / 2 : ℂ) * (2 : ℂ) ^ (-(-1 / 2 : ℂ) / 2) *
        Complex.sin ((-1 / 2 : ℂ) * Real.pi / 4) := by
  have hz_re : (-1 / 2 : ℂ).re < 0 := by norm_num
  have hsum := hasSum_gamma_non_alternating hz_re neg_half_ne_neg_nat
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  intro hEq
  have hG_ne : -Complex.Gamma (-1 / 2 : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.Gamma_ne_zero neg_half_ne_neg_nat)
  have hsin :
      Complex.sin ((-1 / 2 : ℂ) * Real.pi / 4) = -((Real.sin (Real.pi / 8) : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) * Real.pi / 4 = -(((Real.pi / 8 : ℝ) : ℂ)) by push_cast; ring,
      Complex.sin_neg, Complex.ofReal_sin]
  have hexp1 : -(-1 / 2 : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hexp2 : -(-1 / 2 : ℂ) / 2 = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [hsin, hexp1, hexp2] at hEq
  have hEq' :
      -Complex.Gamma (-1 / 2 : ℂ) * (2 : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) =
        -Complex.Gamma (-1 / 2 : ℂ) *
          ((2 : ℂ) ^ ((1 / 4 : ℝ) : ℂ) * ((Real.sin (Real.pi / 8) : ℝ) : ℂ)) := by
    linear_combination hEq
  have hcancel := mul_left_cancel₀ hG_ne hEq'
  have hreal_cast :
      (((2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
        ((((2 : ℝ) ^ (1 / 4 : ℝ) * Real.sin (Real.pi / 8) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    simpa using hcancel
  have hreal : (2 : ℝ) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sin (Real.pi / 8) :=
    Complex.ofReal_injective hreal_cast
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hreal
  have h2ge : (0 : ℝ) ≤ 2 := by norm_num
  have hlhs_sq : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2ge]
    norm_num
  have h2q_sq : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2ge, Real.sqrt_eq_rpow]
    norm_num
  have hsin_sq : Real.sin (Real.pi / 8) ^ 2 = (1 - Real.sqrt 2 / 2) / 2 := by
    have hcos := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hcos
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
  rw [hlhs_sq, mul_pow, h2q_sq, hsin_sq] at hsq
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2ge
  nlinarith [hsq, hsqrt_sq]

end Papers.arxiv_2605_03200
