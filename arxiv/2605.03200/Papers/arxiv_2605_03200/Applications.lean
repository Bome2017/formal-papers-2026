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

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2605_03200.BoundarySpecializations
public import Papers.arxiv_2605_03200.ConvolvedSequences
public import Papers.arxiv_2605_03200.Defs
public import Papers.arxiv_2605_03200.GammaAndGegenbauer
public import Papers.arxiv_2605_03200.MainSeries
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Convolved Fibonacci Sequences and Gegenbauer Polynomial Series

This module establishes the concrete series applications of the main Chebyshev derivative summation
formulas to convolved Fibonacci sequences, convolved `k`-section Fibonacci sequences, and
upper-index Gegenbauer polynomial series under standard Lean axioms:

1. **Convolved Fibonacci series at `z = I / 2`**: resolves the principal complex square-root
   branch sign, proves both principal-branch and branch-paired summation formulas for
   `∑' σ, (I / 2) ^ σ * F_N^{(σ)}`, and verifies the explicit evaluations for `N = 1, 2, 3, 4, 5`.
2. **Convolved `k`-section Fibonacci series**: evaluates the outer series for `Φ_{N,k}^{(σ)}` on
   canonical `Nat.lucas` for both even `k ≥ 2` and odd `k ≥ 3`.
3. **Fibonacci series representation at `z₀ = (1 + I √15) / 8`**: expresses `F_N` via the series
   of scaled Chebyshev derivatives at `z₀`.
4. **Gegenbauer polynomial series and special-argument integer sequences**: translates the inner
   and outer summation identities into upper-index Gegenbauer series `∑' σ, z^{±σ} C_N^{(1 + σ)}(z)`
   and derives the special-argument identities for Fibonacci numbers, Pell numbers (via both
   analytic continuation on `ℂ \ {1}` and radial Abel summation at `e^{I π / 3}`),
   `2^{(N + 3)/2} sin((N + 1) π / 4)` at `1 / 2`, natural numbers `N + 1`, and Jacobsthal numbers
   `J_{N + 1}`.

Unit-circle specializations at `t = π / 3, π / 2, π` and Euler's power sums live in
`Papers.arxiv_2605_03200.BoundarySpecializations`.

## Main declarations

- `half_I_div_cpow_one_sub_half_I`, `hasSum_convolvedFib_half_I`,
  `hasSum_convolvedFib_half_I_pos_branch`, `hasSum_convolvedFib_half_I_of_sq`,
  `hasSum_convolvedFib_one_half_I`..`hasSum_convolvedFib_five_half_I`: convolved Fibonacci series
  at `z = I / 2` and explicit `N = 1..5` evaluations.
- `hasSum_convolvedFibSection_even`, `hasSum_convolvedFibSection_odd`: convolved `k`-section
  Fibonacci series on `Nat.lucas`.
- `z0Fib`, `z0Fib_eq_exp`, `norm_z0Fib`, `z0Fib_div_sqrt_one_sub`, `hasSum_z0Fib_eq_fib`,
  `fib_eq_series_z0Fib`: Fibonacci representation at `z₀ = (1 + I √15) / 8`.
- `hasSum_pow_mul_gegenbauerPoly`, `hasSum_inv_pow_mul_gegenbauerPoly`,
  `fib_eq_gegenbauerPoly_series`, `pellNum_eq_gegenbauerPoly_analyticCont`,
  `innerRationalSum_eq_tsum_gegenbauerPoly`, `tendsto_gegenbauerPoly_abel_exp_pi_div_three`,
  `hasSum_half_pow_mul_gegenbauerPoly`, `two_cpow_mul_gegenbauerPoly_inv_sqrt_two`,
  `z0Nat`, `nat_succ_eq_gegenbauerPoly_series`, `z0Jac`,
  `jacobsthalNum_succ_eq_gegenbauerPoly_series`: upper-index Gegenbauer series and integer
  sequence evaluations.

## Source correspondence

- `main.tex` (arXiv:2605.03200): Section 3.2 (`\label{cor1}` at
  lines 350–355, small-index examples at lines 359–366, `\label{cor2}` at lines 377–386,
  `\label{cor3}` at lines 388–395) and Section 4 Conclusion (Gegenbauer upper-index series and
  special-argument identities at lines 538–568).

## Formalization Notes

In `\label{cor1}` (`main.tex:353`), pulling `i / 2` inside the principal square root reverses the
sign of `(i / 2) / √(1 - i / 2)` for even `N`. This module proves the repaired statements in
`hasSum_convolvedFib_half_I`, `hasSum_convolvedFib_half_I_pos_branch`, and
`hasSum_convolvedFib_half_I_of_sq`; see `README.md#formalization-notes` and
`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2605_03200

open Polynomial Polynomial.Chebyshev Finset Filter Topology

/-! ### Private square-root, branch-sign, and Chebyshev helpers -/

private lemma cpow_half_ne_zero' {u : ℂ} (hu : u ≠ 0) : u ^ ((1 : ℂ) / 2) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hu]; exact Complex.exp_ne_zero _

private lemma cpow_half_sq' {u : ℂ} (hu : u ≠ 0) : (u ^ ((1 : ℂ) / 2)) ^ 2 = u := by
  rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log u * (1 / 2)) = Complex.log u by push_cast; ring,
    Complex.exp_log hu]

private lemma cpow_half_re_pos_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    0 < (u ^ ((1 : ℂ) / 2)).re := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.exp_re]
  have hlog_re : (Complex.log u * ((1 : ℂ) / 2)).re = Real.log ‖u‖ / 2 := by
    simp [Complex.log_re]; ring
  have hlog_im : (Complex.log u * ((1 : ℂ) / 2)).im = u.arg / 2 := by
    simp [Complex.log_im]; ring
  rw [hlog_re, hlog_im]
  have habs : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have hcos : 0 < Real.cos (u.arg / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]
  exact mul_pos (Real.exp_pos _) hcos

private lemma cpow_half_re_pos_of_im_neg {u : ℂ} (hu : u.im < 0) :
    0 < (u ^ ((1 : ℂ) / 2)).re := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.exp_re]
  have hlog_re : (Complex.log u * ((1 : ℂ) / 2)).re = Real.log ‖u‖ / 2 := by
    simp [Complex.log_re]; ring
  have hlog_im : (Complex.log u * ((1 : ℂ) / 2)).im = u.arg / 2 := by
    simp [Complex.log_im]; ring
  rw [hlog_re, hlog_im]
  have harg_neg : u.arg < 0 := Complex.arg_neg_iff.mpr hu
  have harg_gt : -Real.pi < u.arg := Complex.neg_pi_lt_arg u
  have hcos : 0 < Real.cos (u.arg / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith
  exact mul_pos (Real.exp_pos _) hcos

private lemma cpow_half_im_neg_of_re_pos_im_neg {u : ℂ} (hre : 0 < u.re) (him : u.im < 0) :
    (u ^ ((1 : ℂ) / 2)).im < 0 := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hre
  have hre_w : 0 < (u ^ ((1 : ℂ) / 2)).re := cpow_half_re_pos_of_re_pos hre
  have hsq : ((u ^ ((1 : ℂ) / 2)) ^ 2).im = u.im := congrArg Complex.im (cpow_half_sq' hu0)
  rw [sq, Complex.mul_im] at hsq
  nlinarith

private lemma chebyshevU_eval_neg' (n : ℕ) (z : ℂ) :
    (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (-z) =
      (-1 : ℂ) ^ n * (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval z := by
  rw [chebyshevU_eq_sum ℂ n]
  simp only [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : 2 * j ≤ n := by have := Finset.mem_range.mp hj; omega
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  have hsign : (-1 : ℂ) ^ (n - 2 * j) = (-1 : ℂ) ^ n := by
    rw [show (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - 2 * j + 2 * j) by congr 1; omega, pow_add, pow_mul]
    norm_num
  rw [show 2 * -z = (-1 : ℂ) * (2 * z) by ring, mul_pow, hsign]; ring

private lemma chebyshevU_eval_one' (n : ℕ) :
    (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval 1 = ((n + 1 : ℕ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hrec := congrArg (Polynomial.eval (1 : ℂ)) (Polynomial.Chebyshev.U_add_two ℂ (n : ℤ))
    push_cast at hrec ih0 ih1 ⊢
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hrec
    rw [ih0, ih1] at hrec
    linear_combination hrec

private lemma one_div_cpow_eq_cpow_neg_of_re_pos {u : ℂ} (hu : 0 < u.re) (a : ℂ) :
    (1 / u) ^ a = u ^ (-a) := by
  have harg : u.arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]
    rintro ⟨hneg, _⟩
    linarith
  rw [one_div, Complex.inv_cpow u a harg, Complex.cpow_neg]

private lemma half_I_norm_lt_one : ‖Complex.I / 2‖ < 1 := by norm_num

private lemma one_sub_half_I_ne_zero : (1 : ℂ) - Complex.I / 2 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

/-! ### Convolved Fibonacci series at `z = I / 2` and small-index examples -/

/-- Principal-branch square-root sign identity at `z = I / 2`:
`(I / 2) / (1 - I / 2)^(1/2) = -((-(2 + I) / 10)^(1/2))`. -/
theorem half_I_div_cpow_one_sub_half_I :
    (Complex.I / 2) / (1 - Complex.I / 2) ^ ((1 : ℂ) / 2) =
      -((-(2 + Complex.I) / 10 : ℂ) ^ ((1 : ℂ) / 2)) := by
  set u : ℂ := 1 - Complex.I / 2
  set v : ℂ := -(2 + Complex.I) / 10
  have hu0 : u ≠ 0 := one_sub_half_I_ne_zero
  have hv0 : v ≠ 0 := by intro h; have := congrArg Complex.re h; simp [v] at this
  set w : ℂ := u ^ ((1 : ℂ) / 2)
  set s : ℂ := v ^ ((1 : ℂ) / 2)
  have hw0 : w ≠ 0 := cpow_half_ne_zero' hu0
  have hwsq : w ^ 2 = u := cpow_half_sq' hu0
  have hssq : s ^ 2 = v := cpow_half_sq' hv0
  have h2I : (2 : ℂ) - Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have hsq_eq : ((Complex.I / 2) / w) ^ 2 = s ^ 2 := by
    rw [div_pow, hwsq, hssq]; simp only [u, v]; field_simp [hu0, h2I]; ring_nf
    simp [Complex.I_sq]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
  · exfalso
    have hw_im : w.im < 0 :=
      cpow_half_im_neg_of_re_pos_im_neg (by simp [u]) (by simp [u])
    have hs_re : 0 < s.re := cpow_half_re_pos_of_im_neg (by simp [v]; norm_num)
    have hnorm_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
    have hlhs_re : ((Complex.I / 2) / w).re = w.im / (2 * Complex.normSq w) := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.mul_re]
      simp [Complex.conj_re, Complex.conj_im]; ring
    have hlhs_neg : ((Complex.I / 2) / w).re < 0 := by
      rw [hlhs_re]; exact div_neg_of_neg_of_pos hw_im (by positivity)
    rw [hpos] at hlhs_neg; linarith
  · exact hneg

/-- Principal-branch summation formula for convolved Fibonacci numbers at `z = I / 2`:
`∑_{σ=0}^∞ (I / 2)^σ F_N^{(σ)} =
(-I)^{N - 1} (1 - I / 2)^{-(N + 1)/2} U_{N - 1}(-((-(2 + I)/10)^{1/2}))`. -/
theorem hasSum_convolvedFib_half_I {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun σ : ℕ ↦ (Complex.I / 2) ^ σ * (convolvedFib σ N : ℂ))
      ((-Complex.I) ^ (N - 1) * (1 - Complex.I / 2) ^ (-(((N : ℂ) + 1) / 2)) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          (-((-(2 + Complex.I) / 10 : ℂ) ^ ((1 : ℂ) / 2)))) := by
  have h := (hasSum_pow_mul_chebyshevUDerivScaled_eq_chebyshevU hN half_I_norm_lt_one).mul_left
    ((-Complex.I) ^ (N - 1))
  rw [half_I_div_cpow_one_sub_half_I, ← mul_assoc] at h
  refine h.congr_fun fun σ ↦ ?_
  rw [convolvedFib_eq_chebyshevUDerivScaled hN σ]; ring

/-- Equivalent positive-branch form of the convolved Fibonacci series at `z = I / 2`:
`∑_{σ=0}^∞ (I / 2)^σ F_N^{(σ)} =
I^{N - 1} (1 - I / 2)^{-(N + 1)/2} U_{N - 1}((-(2 + I)/10)^{1/2})`. -/
theorem hasSum_convolvedFib_half_I_pos_branch {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun σ : ℕ ↦ (Complex.I / 2) ^ σ * (convolvedFib σ N : ℂ))
      (Complex.I ^ (N - 1) * (1 - Complex.I / 2) ^ (-(((N : ℂ) + 1) / 2)) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          ((-(2 + Complex.I) / 10 : ℂ) ^ ((1 : ℂ) / 2))) := by
  have h := hasSum_convolvedFib_half_I hN
  have hint : ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) := by omega
  rw [hint, chebyshevU_eval_neg'] at h
  rw [hint]
  have hsign : (-Complex.I) ^ (N - 1) * (-1 : ℂ) ^ (N - 1) = Complex.I ^ (N - 1) := by
    rw [← mul_pow]; congr 1; ring
  convert h using 1
  linear_combination
    ((1 - Complex.I / 2) ^ (-(((N : ℂ) + 1) / 2)) *
      (Polynomial.Chebyshev.U ℂ ((N - 1 : ℕ) : ℤ)).eval
        ((-(2 + Complex.I) / 10 : ℂ) ^ ((1 : ℂ) / 2))) * hsign.symm

/-- Branch-paired summation formula for convolved Fibonacci numbers at `z = I / 2`: for any complex
square root `w` of `1 - I / 2`, `(I / 2) / w` squares to `-(2 + I) / 10` and the series sums to
`(-I)^{N - 1} w^{-(N + 1)} U_{N - 1}((I / 2) / w)`. -/
theorem hasSum_convolvedFib_half_I_of_sq {N : ℕ} (hN : 1 ≤ N) {w : ℂ}
    (hw : w ^ 2 = 1 - Complex.I / 2) :
    ((Complex.I / 2) / w) ^ 2 = -(2 + Complex.I) / 10 ∧
      HasSum (fun σ : ℕ ↦ (Complex.I / 2) ^ σ * (convolvedFib σ N : ℂ))
        ((-Complex.I) ^ (N - 1) * (w ^ (N + 1))⁻¹ *
          (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval ((Complex.I / 2) / w)) := by
  have hu0 : (1 : ℂ) - Complex.I / 2 ≠ 0 := one_sub_half_I_ne_zero
  have h2I : (2 : ℂ) - Complex.I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have hw0 : w ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at hw; exact hu0 hw.symm
  refine ⟨?_, ?_⟩
  · rw [div_pow, hw]; field_simp [hu0, h2I]; ring_nf; simp [Complex.I_sq]; norm_num
  · have h := (hasSum_pow_mul_chebyshevUDerivScaled hN half_I_norm_lt_one).mul_left
      ((-Complex.I) ^ (N - 1))
    rw [innerRationalSum_eq_of_sq hN hw hw0, ← mul_assoc] at h
    refine h.congr_fun fun σ ↦ ?_
    rw [convolvedFib_eq_chebyshevUDerivScaled hN σ]; ring

/-- Explicit evaluation of the `N = 1` convolved Fibonacci series at `z = I / 2`:
`∑_{σ=0}^∞ (I / 2)^σ = (4 / 5) (1 + I / 2)`. -/
theorem hasSum_convolvedFib_one_half_I :
    HasSum (fun σ : ℕ ↦ (Complex.I / 2) ^ σ) ((4 / 5 : ℂ) * (1 + Complex.I / 2)) := by
  have h := hasSum_pow_one half_I_norm_lt_one
  have hval : 1 / (1 - Complex.I / 2) = (4 / 5 : ℂ) * (1 + Complex.I / 2) := by
    rw [div_eq_iff one_sub_half_I_ne_zero]; ring_nf; simp [Complex.I_sq]; norm_num
  rwa [hval] at h

/-- Explicit evaluation of the `N = 2` convolved Fibonacci series at `z = I / 2`:
`∑_{σ=0}^∞ (I / 2)^σ (σ + 1) = (4 / 5^2) (3 + 4 I)`. -/
theorem hasSum_convolvedFib_two_half_I :
    HasSum (fun σ : ℕ ↦ (Complex.I / 2) ^ σ * ((σ : ℂ) + 1))
      ((4 / 5 ^ 2 : ℂ) * (3 + 4 * Complex.I)) := by
  have h := hasSum_pow_mul_add_one half_I_norm_lt_one
  have hval : 1 / (1 - Complex.I / 2) ^ 2 = (4 / 5 ^ 2 : ℂ) * (3 + 4 * Complex.I) := by
    rw [div_eq_iff (pow_ne_zero 2 one_sub_half_I_ne_zero)]; ring_nf; simp [Complex.I_sq]; ring_nf
  rwa [hval] at h

/-- Explicit evaluation of the `N = 3` convolved Fibonacci series at `z = I / 2`:
`∑_{σ=0}^∞ (I / 2)^σ ((σ + 1)(σ + 4) / 2) = (4 / 5^3) (19 + 42 I)`. -/
theorem hasSum_convolvedFib_three_half_I :
    HasSum (fun σ : ℕ ↦ (Complex.I / 2) ^ σ * (((σ : ℂ) + 1) * ((σ : ℂ) + 4) / 2))
      ((4 / 5 ^ 3 : ℂ) * (19 + 42 * Complex.I)) := by
  have h := (hasSum_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 3) half_I_norm_lt_one).mul_left
    ((-Complex.I) ^ (3 - 1))
  have hval :
      (-Complex.I) ^ (3 - 1) * innerRationalSum 3 (Complex.I / 2) =
        (4 / 5 ^ 3 : ℂ) * (19 + 42 * Complex.I) := by
    have hne1 : Complex.I / 2 ≠ 1 := Ne.symm (sub_ne_zero.mp one_sub_half_I_ne_zero)
    rw [innerRationalSum_three hne1, mul_div_assoc',
      div_eq_iff (pow_ne_zero 3 one_sub_half_I_ne_zero)]
    ring_nf; simp [Complex.I_sq]; ring_nf
  rw [hval] at h
  refine h.congr_fun fun σ ↦ ?_
  have hq : ((convolvedFib σ 3 : ℚ) : ℂ) = (((1 / 2 : ℚ) * (σ + 1) * (σ + 4) : ℚ) : ℂ) :=
    congrArg (fun x : ℚ ↦ (x : ℂ)) (convolvedFib_three σ)
  push_cast at hq
  have hc :
      ((σ : ℂ) + 1) * ((σ : ℂ) + 4) / 2 =
        (-Complex.I) ^ (3 - 1) * chebyshevUDerivScaled 3 σ (Complex.I / 2) := by
    rw [← convolvedFib_eq_chebyshevUDerivScaled (by decide : 1 ≤ 3) σ, hq]; ring
  rw [hc]; ring

/-- Explicit evaluation of the `N = 4` convolved Fibonacci series at `z = I / 2`:
`∑_{σ=0}^∞ (I / 2)^σ ((σ + 1)(σ + 2)(σ + 9) / 6) = (4^2 / 5^4) (3 + 79 I)`. -/
theorem hasSum_convolvedFib_four_half_I :
    HasSum
      (fun σ : ℕ ↦ (Complex.I / 2) ^ σ * (((σ : ℂ) + 1) * ((σ : ℂ) + 2) * ((σ : ℂ) + 9) / 6))
      ((4 ^ 2 / 5 ^ 4 : ℂ) * (3 + 79 * Complex.I)) := by
  have h := (hasSum_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 4) half_I_norm_lt_one).mul_left
    ((-Complex.I) ^ (4 - 1))
  have hval :
      (-Complex.I) ^ (4 - 1) * innerRationalSum 4 (Complex.I / 2) =
        (4 ^ 2 / 5 ^ 4 : ℂ) * (3 + 79 * Complex.I) := by
    have hne1 : Complex.I / 2 ≠ 1 := Ne.symm (sub_ne_zero.mp one_sub_half_I_ne_zero)
    rw [innerRationalSum_four hne1, mul_div_assoc',
      div_eq_iff (pow_ne_zero 4 one_sub_half_I_ne_zero)]
    ring_nf; simp [Complex.I_sq]; ring_nf
  rw [hval] at h
  refine h.congr_fun fun σ ↦ ?_
  have hq :
      ((convolvedFib σ 4 : ℚ) : ℂ) = (((1 / 6 : ℚ) * (σ + 1) * (σ + 2) * (σ + 9) : ℚ) : ℂ) :=
    congrArg (fun x : ℚ ↦ (x : ℂ)) (convolvedFib_four σ)
  push_cast at hq
  have hc :
      ((σ : ℂ) + 1) * ((σ : ℂ) + 2) * ((σ : ℂ) + 9) / 6 =
        (-Complex.I) ^ (4 - 1) * chebyshevUDerivScaled 4 σ (Complex.I / 2) := by
    rw [← convolvedFib_eq_chebyshevUDerivScaled (by decide : 1 ≤ 4) σ, hq]; ring
  rw [hc]; ring

/-- Explicit evaluation of the `N = 5` convolved Fibonacci series at `z = I / 2`:
`∑_{σ=0}^∞ (I / 2)^σ ((σ + 1)(σ + 2)(σ + 4)(σ + 15) / 24) = (4^3 / 5^5) (-39 + (1159 / 8) I)`. -/
theorem hasSum_convolvedFib_five_half_I :
    HasSum
      (fun σ : ℕ ↦
        (Complex.I / 2) ^ σ *
          (((σ : ℂ) + 1) * ((σ : ℂ) + 2) * ((σ : ℂ) + 4) * ((σ : ℂ) + 15) / 24))
      ((4 ^ 3 / 5 ^ 5 : ℂ) * (-39 + (1159 / 8 : ℂ) * Complex.I)) := by
  have h := (hasSum_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 5) half_I_norm_lt_one).mul_left
    ((-Complex.I) ^ (5 - 1))
  have hval :
      (-Complex.I) ^ (5 - 1) * innerRationalSum 5 (Complex.I / 2) =
        (4 ^ 3 / 5 ^ 5 : ℂ) * (-39 + (1159 / 8 : ℂ) * Complex.I) := by
    have hinner5 :
        innerRationalSum 5 (Complex.I / 2) =
          ((2 * (Complex.I / 2)) ^ 4 - 3 * (2 * (Complex.I / 2)) ^ 2 * (1 - Complex.I / 2) +
            (1 - Complex.I / 2) ^ 2) / (1 - Complex.I / 2) ^ 5 := by
      rw [innerRationalSum_def, show (5 - 1) / 2 + 1 = 3 by decide, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      norm_num; field_simp [one_sub_half_I_ne_zero]; ring
    rw [hinner5, mul_div_assoc', div_eq_iff (pow_ne_zero 5 one_sub_half_I_ne_zero)]
    ring_nf; simp [Complex.I_sq]; ring_nf
  rw [hval] at h
  refine h.congr_fun fun σ ↦ ?_
  have hq :
      ((convolvedFib σ 5 : ℚ) : ℂ) =
        (((1 / 24 : ℚ) * (σ + 1) * (σ + 2) * (σ + 4) * (σ + 15) : ℚ) : ℂ) :=
    congrArg (fun x : ℚ ↦ (x : ℂ)) (convolvedFib_five σ)
  push_cast at hq
  have hc :
      ((σ : ℂ) + 1) * ((σ : ℂ) + 2) * ((σ : ℂ) + 4) * ((σ : ℂ) + 15) / 24 =
        (-Complex.I) ^ (5 - 1) * chebyshevUDerivScaled 5 σ (Complex.I / 2) := by
    rw [← convolvedFib_eq_chebyshevUDerivScaled (by decide : 1 ≤ 5) σ, hq]; ring
  rw [hc]; ring

/-! ### Convolved `k`-section Fibonacci series -/

/-- Closed-form series evaluation for convolved `k`-section Fibonacci numbers with even `k ≥ 2`:
`∑_{σ=0}^∞ (2 / L_k)^σ Φ_{N,k}^{(σ)} =
(L_k / (L_k - 2))^{(N + 1)/2} U_{N - 1}((L_k / 2) (L_k / (L_k - 2))^{1/2})`. -/
theorem hasSum_convolvedFibSection_even {k N : ℕ} (hk : Even k) (hk1 : 1 ≤ k) (hN : 1 ≤ N) :
    HasSum (fun σ : ℕ ↦ (2 / (Nat.lucas k : ℂ)) ^ σ * (convolvedFibSection k σ N : ℂ))
      (((Nat.lucas k : ℂ) / ((Nat.lucas k : ℂ) - 2)) ^ (((N : ℂ) + 1) / 2) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          (((Nat.lucas k : ℂ) / 2) *
            ((Nat.lucas k : ℂ) / ((Nat.lucas k : ℂ) - 2)) ^ ((1 : ℂ) / 2))) := by
  have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  have hL3 : 3 ≤ Nat.lucas k := three_le_lucas hk2
  have hL_ge : (3 : ℝ) ≤ (Nat.lucas k : ℝ) := by exact_mod_cast hL3
  set L : ℂ := (Nat.lucas k : ℂ)
  set z : ℂ := L / 2
  have hL_ne : L ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [L] at this; omega
  have hL_sub_ne : L - 2 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [L] at this; linarith
  have hz_norm : 1 < ‖z‖ := by
    have hre : (1 : ℝ) < z.re := by simp [z, L]; linarith
    exact lt_of_lt_of_le hre (Complex.re_le_norm z)
  have h := hasSum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU hN hz_norm
  have hz_inv : z⁻¹ = 2 / L := by simp [z]
  have hz_ratio : z / (z - 1) = L / (L - 2) := by simp only [z]; field_simp [hL_ne, hL_sub_ne]
  rw [hz_ratio] at h
  refine h.congr_fun fun σ ↦ ?_
  rw [hz_inv, convolvedFibSection_eq_chebyshevUDerivScaled_even hk hk1 hN σ]
  congr 2; dsimp [z, L]; ring

/-- Closed-form series evaluation for convolved `k`-section Fibonacci numbers with odd `k ≥ 3`:
`∑_{σ=0}^∞ (-2 I / L_k)^σ Φ_{N,k}^{(σ)} =
(-I)^{N - 1} (L_k / (L_k + 2 I))^{(N + 1)/2} U_{N - 1}(I (L_k / 2) (L_k / (L_k + 2 I))^{1/2})`. -/
theorem hasSum_convolvedFibSection_odd {k N : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hN : 1 ≤ N) :
    HasSum
      (fun σ : ℕ ↦ (-2 * Complex.I / (Nat.lucas k : ℂ)) ^ σ * (convolvedFibSection k σ N : ℂ))
      ((-Complex.I) ^ (N - 1) *
        ((Nat.lucas k : ℂ) / ((Nat.lucas k : ℂ) + 2 * Complex.I)) ^ (((N : ℂ) + 1) / 2) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          (Complex.I * ((Nat.lucas k : ℂ) / 2) *
            ((Nat.lucas k : ℂ) / ((Nat.lucas k : ℂ) + 2 * Complex.I)) ^ ((1 : ℂ) / 2))) := by
  have hL4 : 4 ≤ Nat.lucas k := four_le_lucas hk3
  have hL_ge : (4 : ℝ) ≤ (Nat.lucas k : ℝ) := by exact_mod_cast hL4
  set L : ℂ := (Nat.lucas k : ℂ)
  set z : ℂ := Complex.I / 2 * L
  have hL_ne : L ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp [L] at this; omega
  have hL_add_ne : L + 2 * Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [L] at this; omega
  have hz_norm : 1 < ‖z‖ := by
    have hnormz : ‖z‖ = (Nat.lucas k : ℝ) / 2 := by
      simp only [z, L, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
        Complex.norm_natCast]
      ring
    linarith
  have hz_inv : z⁻¹ = -2 * Complex.I / L := by
    rw [inv_eq_iff_eq_inv]; simp only [z]; field_simp [hL_ne, Complex.I_ne_zero]
    ring_nf; simp [Complex.I_sq]
  have hz_ratio : z / (z - 1) = L / (L + 2 * Complex.I) := by
    have hz1 : z - 1 ≠ 0 := by
      intro h0; have : ‖z‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
      linarith
    rw [div_eq_div_iff hz1 hL_add_ne]; simp only [z]; ring_nf; simp [Complex.I_sq]; ring
  have h := (hasSum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU hN hz_norm).mul_left
    ((-Complex.I) ^ (N - 1))
  rw [hz_ratio, ← mul_assoc] at h
  have harg : z = Complex.I * (L / 2) := by dsimp [z, L]; ring
  rw [harg] at h
  refine h.congr_fun fun σ ↦ ?_
  rw [← harg, hz_inv, convolvedFibSection_eq_chebyshevUDerivScaled_odd hk hN σ]
  dsimp [z, L]; ring

/-! ### Fibonacci series representation at `z₀ = (1 + I √15) / 8` -/

/-- The special point `z₀ = (1 + I √15) / 8 = (1 / 2) exp(I arctan(√15))`. -/
noncomputable def z0Fib : ℂ :=
  (1 + Complex.I * Real.sqrt 15) / 8

/-- Definitional unfolding of `z0Fib`. -/
theorem z0Fib_def : z0Fib = (1 + Complex.I * Real.sqrt 15) / 8 := by rfl

/-- Polar representation `z₀ = (1 / 2) exp(I arctan(√15))`. -/
theorem z0Fib_eq_exp :
    z0Fib = (1 / 2 : ℂ) * Complex.exp (Complex.I * Real.arctan (Real.sqrt 15)) := by
  rw [z0Fib_def, mul_comm Complex.I (Real.arctan (Real.sqrt 15) : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hsq16 : Real.sqrt (1 + Real.sqrt 15 ^ 2) = 4 := by
    rw [hsq15, show (1 : ℝ) + 15 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq16]; push_cast; ring

/-- The modulus of `z0Fib` equals `1 / 2`. -/
theorem norm_z0Fib : ‖z0Fib‖ = 1 / 2 := by
  rw [z0Fib_eq_exp, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]; norm_num

/-- Algebraic square-root identity `z₀ / (1 - z₀)^{1/2} = I / 2`. -/
theorem z0Fib_div_sqrt_one_sub :
    z0Fib / (1 - z0Fib) ^ ((1 : ℂ) / 2) = Complex.I / 2 := by
  have hu_re : 0 < (1 - z0Fib).re := by simp [z0Fib_def]; norm_num
  have hu_im : (1 - z0Fib).im < 0 := by simp [z0Fib_def]
  have hu0 : 1 - z0Fib ≠ 0 := fun h ↦ by simp [h] at hu_re
  set w : ℂ := (1 - z0Fib) ^ ((1 : ℂ) / 2)
  have hw0 : w ≠ 0 := cpow_half_ne_zero' hu0
  have hwsq : w ^ 2 = 1 - z0Fib := cpow_half_sq' hu0
  have hsq15 : (Real.sqrt 15 : ℂ) ^ 2 = 15 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
  have hsq_eq : z0Fib ^ 2 = ((Complex.I / 2) * w) ^ 2 := by
    rw [mul_pow, hwsq]; simp only [z0Fib_def]; ring_nf; simp [Complex.I_sq, hsq15]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
  · rw [hpos, mul_div_cancel_right₀ _ hw0]
  · exfalso
    have hw_im : w.im < 0 := cpow_half_im_neg_of_re_pos_im_neg hu_re hu_im
    have hre1 : z0Fib.re = 1 / 8 := by simp [z0Fib_def]
    have hre2 : (-((Complex.I / 2) * w)).re = w.im / 2 := by simp; ring
    have hre_eq := congrArg Complex.re hneg
    rw [hre1, hre2] at hre_eq; linarith

/-- Convergent series identity (`HasSum`) expressing the Fibonacci number `F_N` via scaled
Chebyshev derivatives at `z₀ = (1 + I √15) / 8`. -/
theorem hasSum_z0Fib_eq_fib {N : ℕ} (hN : 1 ≤ N) :
    HasSum
      (fun σ : ℕ ↦
        (-Complex.I) ^ (N - 1) * (1 - z0Fib) ^ (((N : ℂ) + 1) / 2) *
          (z0Fib ^ σ * chebyshevUDerivScaled N σ z0Fib))
      (Nat.fib N : ℂ) := by
  have hnorm : ‖z0Fib‖ < 1 := by rw [norm_z0Fib]; norm_num
  have hu0 : 1 - z0Fib ≠ 0 := by
    intro h0; have : ‖z0Fib‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith
  have h := (hasSum_pow_mul_chebyshevUDerivScaled_eq_chebyshevU hN hnorm).mul_left
    ((-Complex.I) ^ (N - 1) * (1 - z0Fib) ^ (((N : ℂ) + 1) / 2))
  have hcancel :
      (1 - z0Fib) ^ (((N : ℂ) + 1) / 2) * (1 - z0Fib) ^ (-(((N : ℂ) + 1) / 2)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    rw [Complex.cpow_def_of_ne_zero hu0]; exact Complex.exp_ne_zero _
  have hrhs :
      (-Complex.I) ^ (N - 1) * (1 - z0Fib) ^ (((N : ℂ) + 1) / 2) *
          ((1 - z0Fib) ^ (-(((N : ℂ) + 1) / 2)) *
            (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
              (z0Fib / (1 - z0Fib) ^ ((1 : ℂ) / 2))) =
        (Nat.fib N : ℂ) := by
    rw [z0Fib_div_sqrt_one_sub, ← mul_assoc, mul_assoc ((-Complex.I) ^ (N - 1)), hcancel, mul_one,
      ← fib_eq_chebyshevU hN]
  rwa [hrhs] at h

/-- Series identity expressing the Fibonacci number `F_N` via scaled Chebyshev derivatives at
`z₀ = (1 + I √15) / 8`. -/
theorem fib_eq_series_z0Fib {N : ℕ} (hN : 1 ≤ N) :
    (-Complex.I) ^ (N - 1) * (1 - z0Fib) ^ (((N : ℂ) + 1) / 2) *
        (∑' σ : ℕ, z0Fib ^ σ * chebyshevUDerivScaled N σ z0Fib) =
      (Nat.fib N : ℂ) := by
  rw [← tsum_mul_left]; exact (hasSum_z0Fib_eq_fib hN).tsum_eq

/-! ### Gegenbauer upper-index series and magic-argument integer sequences -/

/-- Upper-index Gegenbauer polynomial series on the open unit disc `‖z‖ < 1`:
`∑_{σ=0}^∞ z^σ C_N^{(1 + σ)}(z) = (1 / (1 - z))^{(N + 2)/2} C_N^{(1)}(z / (1 - z)^{1/2})`. -/
theorem hasSum_pow_mul_gegenbauerPoly (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun σ : ℕ ↦ z ^ σ * (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) N).eval z)
      ((1 / (1 - z)) ^ (((N : ℂ) + 2) / 2) *
        (Polynomial.gegenbauerPoly ℂ 1 N).eval (z / (1 - z) ^ ((1 : ℂ) / 2))) := by
  have hre : 0 < (1 - z).re := by
    have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z; simp; linarith
  have h := hasSum_pow_mul_chebyshevUDerivScaled_eq_chebyshevU (Nat.succ_pos N) hz
  have hcpow :
      (1 / (1 - z)) ^ (((N : ℂ) + 2) / 2) =
        (1 - z) ^ (-((((N + 1 : ℕ) : ℂ) + 1) / 2)) := by
    rw [one_div_cpow_eq_cpow_neg_of_re_pos hre]; congr 1; push_cast; ring
  rw [← hcpow, show (((N + 1 : ℕ) : ℤ) - 1) = (N : ℤ) by omega, ← gegenbauerPoly_one_eval] at h
  refine h.congr_fun fun σ ↦ ?_
  rw [chebyshevUDerivScaled_succ_eq_gegenbauerPoly, add_comm (1 : ℂ) (σ : ℂ)]

/-- Outer upper-index Gegenbauer polynomial series for `1 < ‖z‖`:
`∑_{σ=0}^∞ z^{-σ} C_N^{(1 + σ)}(z) = (z / (z - 1))^{(N + 2)/2} C_N^{(1)}(z (z / (z - 1))^{1/2})`. -/
theorem hasSum_inv_pow_mul_gegenbauerPoly (N : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun σ : ℕ ↦ z⁻¹ ^ σ * (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) N).eval z)
      ((z / (z - 1)) ^ (((N : ℂ) + 2) / 2) *
        (Polynomial.gegenbauerPoly ℂ 1 N).eval (z * (z / (z - 1)) ^ ((1 : ℂ) / 2))) := by
  have h := hasSum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU (Nat.succ_pos N) hz
  rw [show (((N + 1 : ℕ) : ℤ) - 1) = (N : ℤ) by omega,
    show (((N + 1 : ℕ) : ℂ) + 1) / 2 = ((N : ℂ) + 2) / 2 by push_cast; ring,
    ← gegenbauerPoly_one_eval] at h
  refine h.congr_fun fun σ ↦ ?_
  rw [chebyshevUDerivScaled_succ_eq_gegenbauerPoly, add_comm (1 : ℂ) (σ : ℂ)]

/-- Gegenbauer upper-index series representation of the Fibonacci number `F_N`:
`F_N = (-I)^{N - 1} (1 - z₀)^{(N + 1)/2} ∑_{σ=0}^∞ z₀^σ C_{N - 1}^{(1 + σ)}(z₀)`. -/
theorem fib_eq_gegenbauerPoly_series {N : ℕ} (hN : 1 ≤ N) :
    (Nat.fib N : ℂ) =
      (-Complex.I) ^ (N - 1) * (1 - z0Fib) ^ (((N : ℂ) + 1) / 2) *
        (∑' σ : ℕ, z0Fib ^ σ * (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) (N - 1)).eval z0Fib) := by
  rw [← fib_eq_series_z0Fib hN]
  congr 1
  refine tsum_congr fun σ ↦ ?_
  rw [chebyshevUDerivScaled_eq_gegenbauerPoly hN σ z0Fib, add_comm (1 : ℂ) (σ : ℂ)]

/-- Analytic-continuation Gegenbauer upper-index series representation of the Pell number `P_N`:
for any function `f` analytic on `ℂ \ {1}` agreeing on `{‖z‖ < 1}` with the Gegenbauer series
`∑' σ, z ^ σ * C_{N - 1}^{(1 + σ)}(z)` (in particular `f = innerRationalSum N`), evaluating
`e^{-I (2 N - 1) π / 3} f(e^{I π / 3})` recovers `P_N`. -/
theorem pellNum_eq_gegenbauerPoly_analyticCont {N : ℕ} (hN : 1 ≤ N) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | z ≠ 1})
    (hagree : ∀ z : ℂ, ‖z‖ < 1 →
      f z = ∑' σ : ℕ, z ^ σ * (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) (N - 1)).eval z) :
    Complex.exp (-((2 * (N : ℂ) - 1) * Real.pi / 3) * Complex.I) *
      f (Complex.exp (Complex.I * (Real.pi / 3))) = (pellNum N : ℂ) := by
  have heq : Set.EqOn f (innerRationalSum N) {z : ℂ | z ≠ 1} := by
    refine eqOn_innerRationalSum_of_analyticOnNhd hN hf fun z hz ↦ ?_
    rw [hagree z hz]
    refine tsum_congr fun σ ↦ ?_
    rw [chebyshevUDerivScaled_eq_gegenbauerPoly hN σ z, add_comm (1 : ℂ) (σ : ℂ)]
  have hne : Complex.exp (Complex.I * (Real.pi / 3)) ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    have hmul : Complex.I * (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three, Complex.one_re] at hre
    norm_num at hre
  rw [heq hne]
  exact pellNum_eq_innerRationalSum_exp_pi_div_three hN

/-- Existence witness for the analytic continuation in `pellNum_eq_gegenbauerPoly_analyticCont`:
`innerRationalSum N` is analytic on `ℂ \ {1}` and agrees with the upper-index Gegenbauer series
`∑' σ, z ^ σ * C_{N - 1}^{(1 + σ)}(z)` for all `‖z‖ < 1`. -/
theorem innerRationalSum_eq_tsum_gegenbauerPoly {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    innerRationalSum N z =
      ∑' σ : ℕ, z ^ σ * (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) (N - 1)).eval z := by
  rw [← tsum_pow_mul_chebyshevUDerivScaled hN hz]
  refine tsum_congr fun σ ↦ ?_
  rw [chebyshevUDerivScaled_eq_gegenbauerPoly hN σ z, add_comm (1 : ℂ) (σ : ℂ)]

/-- Radial Abel limit form of the Gegenbauer upper-index series representation of `P_N` at
`z = e^{I π / 3}`:
`lim_{r → 1⁻} e^{-I (2 N - 1) π / 3} ∑_{σ=0}^∞ (r e^{I π / 3})^σ C_{N - 1}^{(1 + σ)}(r e^{I π / 3})
= P_N`. -/
theorem tendsto_gegenbauerPoly_abel_exp_pi_div_three {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun r : ℝ ↦
        Complex.exp (-((2 * (N : ℂ) - 1) * Real.pi / 3) * Complex.I) *
          ∑' σ : ℕ,
            ((r : ℂ) * Complex.exp (Complex.I * (Real.pi / 3))) ^ σ *
              (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) (N - 1)).eval
                ((r : ℂ) * Complex.exp (Complex.I * (Real.pi / 3))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (pellNum N : ℂ)) := by
  set ζ : ℂ := Complex.exp (Complex.I * (Real.pi / 3))
  set c : ℂ := Complex.exp (-((2 * (N : ℂ) - 1) * Real.pi / 3) * Complex.I)
  let F : ℝ → ℂ := fun r ↦ c * innerRationalSum N ((r : ℂ) * ζ)
  have hnorm_ζ : ‖ζ‖ = 1 := by
    dsimp [ζ]
    simpa using Complex.norm_exp_I_mul_ofReal (Real.pi / 3)
  have hev :
      (fun r : ℝ ↦
        c * ∑' σ : ℕ, ((r : ℂ) * ζ) ^ σ *
          (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) (N - 1)).eval ((r : ℂ) * ζ))
        =ᶠ[nhdsWithin 1 (Set.Iio 1)] F := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    dsimp [F]
    rw [innerRationalSum_eq_tsum_gegenbauerPoly hN]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hnorm_ζ, mul_one]
    exact hr.2
  have hne : ζ ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    have hmul : Complex.I * (Real.pi / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [ζ] at hre
    rw [hmul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three] at hre
    norm_num at hre
  have hcont_at : ContinuousAt (innerRationalSum N) (((1 : ℝ) : ℂ) * ζ) := by
    simpa using (analyticOnNhd_innerRationalSum N ζ hne).continuousAt
  have hcont : ContinuousAt F 1 :=
    continuousAt_const.mul
      (ContinuousAt.comp hcont_at (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
  have hF1 : F 1 = (pellNum N : ℂ) := by
    simpa [F, c, ζ] using pellNum_eq_innerRationalSum_exp_pi_div_three hN
  rw [← hF1]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Gegenbauer upper-index series at `z = 1 / 2`:
`∑_{σ=0}^∞ (1 / 2)^σ C_N^{(1 + σ)}(1 / 2) = 2^{(N + 2)/2} C_N^{(1)}(1 / √2)`. -/
theorem hasSum_half_pow_mul_gegenbauerPoly (N : ℕ) :
    HasSum
      (fun σ : ℕ ↦ (1 / 2 : ℂ) ^ σ * (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) N).eval (1 / 2))
      ((2 : ℂ) ^ (((N : ℂ) + 2) / 2) *
        (Polynomial.gegenbauerPoly ℂ 1 N).eval (1 / (Real.sqrt 2 : ℂ))) := by
  have h := hasSum_pow_mul_gegenbauerPoly N (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
  have hsqrt : ((1 / 2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 / (Real.sqrt 2 : ℂ) := by
    have htwo : (2 : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
      have h1 : (2 : ℂ) ^ ((1 : ℂ) / 2) = (((2 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
      rw [h1, ← Real.sqrt_eq_rpow]
    rw [one_div_cpow_eq_cpow_neg_of_re_pos (by norm_num), Complex.cpow_neg, htwo, one_div]
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have harg : (1 / 2 : ℂ) / ((1 / 2 : ℂ)) ^ ((1 : ℂ) / 2) = 1 / (Real.sqrt 2 : ℂ) := by
    rw [hsqrt]; field_simp [hsqrt_ne]; linear_combination hsq2
  rwa [(by norm_num : (1 : ℂ) - 1 / 2 = 1 / 2), (by norm_num : (1 : ℂ) / (1 / 2) = 2), harg] at h

/-- Magic-argument identity at `z = 1 / 2`:
`2^{(N + 2)/2} C_N^{(1)}(1 / √2) = 2^{(N + 3)/2} sin((N + 1) π / 4)`. -/
theorem two_cpow_mul_gegenbauerPoly_inv_sqrt_two (N : ℕ) :
    (2 : ℂ) ^ (((N : ℂ) + 2) / 2) *
        (Polynomial.gegenbauerPoly ℂ 1 N).eval (1 / (Real.sqrt 2 : ℂ)) =
      (2 : ℂ) ^ (((N : ℂ) + 3) / 2) * Complex.sin (((N : ℂ) + 1) * Real.pi / 4) := by
  rw [gegenbauerPoly_one_eval,
    show (1 / (Real.sqrt 2 : ℂ)) = -(-1 / (Real.sqrt 2 : ℂ)) by ring, chebyshevU_eval_neg']
  have hout :=
    (outerRationalSum_neg_one_eq_chebyshevU (Nat.succ_pos N)).symm.trans
      (outerRationalSum_neg_one_eq_sin (Nat.succ_pos N))
  rw [show N + 1 - 1 = N by omega, show (((N + 1 : ℕ) : ℤ) - 1) = (N : ℤ) by omega] at hout
  push_cast at hout
  have hmul := congrArg (fun w : ℂ ↦ (2 : ℂ) ^ ((N : ℂ) + 2) * w) hout
  have hlhs :
      (2 : ℂ) ^ ((N : ℂ) + 2) *
          ((-1 : ℂ) ^ N * (2 : ℂ) ^ (-(((N : ℂ) + 1 + 1) / 2)) *
            (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (-1 / (Real.sqrt 2 : ℂ))) =
        (2 : ℂ) ^ (((N : ℂ) + 2) / 2) *
          ((-1 : ℂ) ^ N * (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (-1 / (Real.sqrt 2 : ℂ))) := by
    have hpow :
        (2 : ℂ) ^ ((N : ℂ) + 2) * (2 : ℂ) ^ (-(((N : ℂ) + 1 + 1) / 2)) =
          (2 : ℂ) ^ (((N : ℂ) + 2) / 2) := by
      rw [← Complex.cpow_add _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]; congr 1; ring
    calc
      (2 : ℂ) ^ ((N : ℂ) + 2) *
          ((-1 : ℂ) ^ N * (2 : ℂ) ^ (-(((N : ℂ) + 1 + 1) / 2)) *
            (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (-1 / (Real.sqrt 2 : ℂ)))
        = ((2 : ℂ) ^ ((N : ℂ) + 2) * (2 : ℂ) ^ (-(((N : ℂ) + 1 + 1) / 2))) *
            ((-1 : ℂ) ^ N *
              (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (-1 / (Real.sqrt 2 : ℂ))) := by ring
      _ = (2 : ℂ) ^ (((N : ℂ) + 2) / 2) *
            ((-1 : ℂ) ^ N *
              (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (-1 / (Real.sqrt 2 : ℂ))) := by rw [hpow]
  have hrhs :
      (2 : ℂ) ^ ((N : ℂ) + 2) *
          ((2 : ℂ) ^ (-((N : ℂ) + 1) / 2) *
            Complex.sin (((N : ℂ) + 1) * Real.pi / 4)) =
        (2 : ℂ) ^ (((N : ℂ) + 3) / 2) * Complex.sin (((N : ℂ) + 1) * Real.pi / 4) := by
    have hpow :
        (2 : ℂ) ^ ((N : ℂ) + 2) * (2 : ℂ) ^ (-((N : ℂ) + 1) / 2) =
          (2 : ℂ) ^ (((N : ℂ) + 3) / 2) := by
      rw [← Complex.cpow_add _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]; congr 1; ring
    rw [← mul_assoc, hpow]
  rwa [hlhs, hrhs] at hmul

/-- The golden-ratio reciprocal point `z₀ = (√5 - 1) / 2`. -/
noncomputable def z0Nat : ℂ :=
  ((Real.sqrt 5 : ℂ) - 1) / 2

/-- Definitional unfolding of `z0Nat`. -/
theorem z0Nat_def : z0Nat = ((Real.sqrt 5 : ℂ) - 1) / 2 := by rfl

/-- The modulus of `z0Nat` is strictly less than `1`. -/
theorem norm_z0Nat_lt_one : ‖z0Nat‖ < 1 := by
  have hgt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hreal : z0Nat = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
    simp only [z0Nat_def]; push_cast; rfl
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

/-- Algebraic square-root identity `z₀ / (1 - z₀)^{1/2} = 1` for `z₀ = (√5 - 1) / 2`. -/
theorem z0Nat_div_sqrt_one_sub :
    z0Nat / (1 - z0Nat) ^ ((1 : ℂ) / 2) = 1 := by
  have hgt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq_real : ((Real.sqrt 5 - 1) / 2) ^ 2 = (3 - Real.sqrt 5) / 2 := by linarith
  have h1sub : 1 - z0Nat = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    simp only [z0Nat_def]; push_cast; ring
  have hreal : z0Nat = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
    simp only [z0Nat_def]; push_cast; rfl
  have hsqrt : (1 - z0Nat) ^ ((1 : ℂ) / 2) = z0Nat := by
    rw [h1sub, ← hsq_real, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (sq_nonneg _) (1 / 2 : ℝ), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by linarith), hreal]
  have hz0 : z0Nat ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [z0Nat_def] at this; linarith
  rw [hsqrt, div_self hz0]

/-- Gegenbauer upper-index series representation of the natural numbers `N + 1`:
`N + 1 = (1 - z₀)^{(N + 2)/2} ∑_{σ=0}^∞ z₀^σ C_N^{(1 + σ)}(z₀)` for `z₀ = (√5 - 1) / 2`. -/
theorem nat_succ_eq_gegenbauerPoly_series (N : ℕ) :
    ((N + 1 : ℕ) : ℂ) =
      (1 - z0Nat) ^ (((N : ℂ) + 2) / 2) *
        (∑' σ : ℕ, z0Nat ^ σ * (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) N).eval z0Nat) := by
  have hre : 0 < (1 - z0Nat).re := by
    have hle : z0Nat.re ≤ ‖z0Nat‖ := Complex.re_le_norm z0Nat; simp; linarith [norm_z0Nat_lt_one]
  have hu0 : 1 - z0Nat ≠ 0 := fun h ↦ by simp [h] at hre
  have h := (hasSum_pow_mul_gegenbauerPoly N norm_z0Nat_lt_one).tsum_eq
  rw [one_div_cpow_eq_cpow_neg_of_re_pos hre, z0Nat_div_sqrt_one_sub, gegenbauerPoly_one_eval,
    chebyshevU_eval_one'] at h
  rw [h, ← mul_assoc]
  have hcancel :
      (1 - z0Nat) ^ (((N : ℂ) + 2) / 2) * (1 - z0Nat) ^ (-(((N : ℂ) + 2) / 2)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    rw [Complex.cpow_def_of_ne_zero hu0]; exact Complex.exp_ne_zero _
  rw [hcancel, one_mul]

/-- The Jacobsthal special point `z₀ = (1 + I √31) / 16`. -/
noncomputable def z0Jac : ℂ :=
  (1 + Complex.I * Real.sqrt 31) / 16

/-- Definitional unfolding of `z0Jac`. -/
theorem z0Jac_def : z0Jac = (1 + Complex.I * Real.sqrt 31) / 16 := by rfl

/-- The modulus of `z0Jac` is strictly less than `1`. -/
theorem norm_z0Jac_lt_one : ‖z0Jac‖ < 1 := by
  have hsq31 : Real.sqrt 31 ^ 2 = 31 := Real.sq_sqrt (by norm_num)
  have hnsq : Complex.normSq z0Jac = 1 / 8 := by
    rw [Complex.normSq_apply]; simp only [z0Jac_def]; norm_num; linarith
  have hsq : ‖z0Jac‖ ^ 2 < 1 ^ 2 := by rw [Complex.sq_norm, hnsq]; norm_num
  nlinarith [norm_nonneg z0Jac]

/-- Algebraic square-root identity `z₀ / (1 - z₀)^{1/2} = I / (2 √2)` for
`z₀ = (1 + I √31) / 16`. -/
theorem z0Jac_div_sqrt_one_sub :
    z0Jac / (1 - z0Jac) ^ ((1 : ℂ) / 2) = Complex.I / (2 * (Real.sqrt 2 : ℂ)) := by
  have hu_re : 0 < (1 - z0Jac).re := by simp [z0Jac_def]; norm_num
  have hu_im : (1 - z0Jac).im < 0 := by simp [z0Jac_def]
  have hu0 : 1 - z0Jac ≠ 0 := fun h ↦ by simp [h] at hu_re
  set w : ℂ := (1 - z0Jac) ^ ((1 : ℂ) / 2)
  set t : ℂ := Complex.I / (2 * (Real.sqrt 2 : ℂ))
  have hw0 : w ≠ 0 := cpow_half_ne_zero' hu0
  have hwsq : w ^ 2 = 1 - z0Jac := cpow_half_sq' hu0
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq31 : (Real.sqrt 31 : ℂ) ^ 2 = 31 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)
  have hsq_eq : z0Jac ^ 2 = (t * w) ^ 2 := by
    rw [mul_pow, hwsq]
    have ht2 : t ^ 2 = -(1 / 8 : ℂ) := by
      simp only [t]; field_simp [hsqrt2_ne]; ring_nf; simp [Complex.I_sq, hsq2]; ring
    rw [ht2]; simp only [z0Jac_def]; ring_nf; simp [Complex.I_sq, hsq31]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
  · rw [hpos, mul_div_cancel_right₀ _ hw0]
  · exfalso
    have hw_im : w.im < 0 := cpow_half_im_neg_of_re_pos_im_neg hu_re hu_im
    have hre1 : z0Jac.re = 1 / 16 := by simp [z0Jac_def]
    have hsq2_r : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_ne_r : Real.sqrt 2 ≠ 0 := by positivity
    have hre2 : (-(t * w)).re = w.im / (2 * Real.sqrt 2) := by
      have ht_eq : t = (((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)) * Complex.I := by
        simp only [t]; push_cast; ring
      rw [ht_eq]; simp; field_simp [hsq2_ne_r]; rw [hsq2_r]
    have hre_eq := congrArg Complex.re hneg
    have hdiv_neg : w.im / (2 * Real.sqrt 2) < 0 :=
      div_neg_of_neg_of_pos hw_im (by positivity)
    rw [hre1, hre2] at hre_eq; linarith

/-- Gegenbauer upper-index series representation of the Jacobsthal numbers `J_{N + 1}`:
`J_{N + 1} = (-I)^N 2^{N / 2} (1 - z₀)^{(N + 2)/2} ∑_{σ=0}^∞ z₀^σ C_N^{(1 + σ)}(z₀)`. -/
theorem jacobsthalNum_succ_eq_gegenbauerPoly_series (N : ℕ) :
    (jacobsthalNum (N + 1) : ℂ) =
      (-Complex.I) ^ N * (2 : ℂ) ^ ((N : ℂ) / 2) * (1 - z0Jac) ^ (((N : ℂ) + 2) / 2) *
        (∑' σ : ℕ, z0Jac ^ σ * (Polynomial.gegenbauerPoly ℂ (1 + (σ : ℂ)) N).eval z0Jac) := by
  have hre : 0 < (1 - z0Jac).re := by
    have hle : z0Jac.re ≤ ‖z0Jac‖ := Complex.re_le_norm z0Jac; simp; linarith [norm_z0Jac_lt_one]
  have hu0 : 1 - z0Jac ≠ 0 := fun h ↦ by simp [h] at hre
  have h := (hasSum_pow_mul_gegenbauerPoly N norm_z0Jac_lt_one).tsum_eq
  rw [one_div_cpow_eq_cpow_neg_of_re_pos hre, z0Jac_div_sqrt_one_sub, gegenbauerPoly_one_eval] at h
  rw [h]
  have hcancel :
      (1 - z0Jac) ^ (((N : ℂ) + 2) / 2) * (1 - z0Jac) ^ (-(((N : ℂ) + 2) / 2)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀]
    rw [Complex.cpow_def_of_ne_zero hu0]; exact Complex.exp_ne_zero _
  have hjac := jacobsthalNum_eq_chebyshevU (Nat.succ_pos N)
  rw [show N + 1 - 1 = N by omega, show (((N + 1 : ℕ) : ℤ) - 1) = (N : ℤ) by omega,
    show (((N + 1 : ℕ) : ℂ) - 1) / 2 = (N : ℂ) / 2 by push_cast; ring] at hjac
  rw [hjac]
  calc
    (-Complex.I) ^ N * (2 : ℂ) ^ ((N : ℂ) / 2) *
        (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (Complex.I / (2 * (Real.sqrt 2 : ℂ)))
      = (-Complex.I) ^ N * (2 : ℂ) ^ ((N : ℂ) / 2) * 1 *
          (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (Complex.I / (2 * (Real.sqrt 2 : ℂ))) := by ring
    _ = (-Complex.I) ^ N * (2 : ℂ) ^ ((N : ℂ) / 2) *
          ((1 - z0Jac) ^ (((N : ℂ) + 2) / 2) * (1 - z0Jac) ^ (-(((N : ℂ) + 2) / 2))) *
          (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (Complex.I / (2 * (Real.sqrt 2 : ℂ))) := by
        rw [hcancel]
    _ = (-Complex.I) ^ N * (2 : ℂ) ^ ((N : ℂ) / 2) * (1 - z0Jac) ^ (((N : ℂ) + 2) / 2) *
          ((1 - z0Jac) ^ (-(((N : ℂ) + 2) / 2)) *
            (Polynomial.Chebyshev.U ℂ (N : ℤ)).eval (Complex.I / (2 * (Real.sqrt 2 : ℂ)))) := by
        ring

end Papers.arxiv_2605_03200
