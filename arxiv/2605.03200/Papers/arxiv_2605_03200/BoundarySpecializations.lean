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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2605_03200.ConvolvedSequences
public import Papers.arxiv_2605_03200.Defs
public import Papers.arxiv_2605_03200.GammaAndGegenbauer
public import Papers.arxiv_2605_03200.MainSeries
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Unit-Circle Specializations and Euler Power Sums

This module establishes the unit-circle boundary specializations of the analytic continuations at
`t = π / 3`, `t = π / 2`, and `t = π`, together with the convolved Pell generating function and
analytic continuation, the alternating central-binomial series and its mod-4 piecewise formula,
all explicit `N = 1, 2, 3, 4` polynomial radial Abel limits, and Euler's power sums at `z = I`
and `z = -1`.

## Main declarations

- `innerRationalSum_exp_pi_div_three`, `pellNum_eq_innerRationalSum_exp_pi_div_three`:
  specialization at `t = π / 3` recovering Pell numbers `pellNum N`.
- `innerRationalSum_exp_pi_div_two`, `hasSum_pow_mul_convolvedPell`,
  `tsum_pow_mul_convolvedPell`, `analyticOnNhd_convolvedPellRational`,
  `eqOn_convolvedPellRational_of_analyticOnNhd`, `convolvedPell_analyticCont_I`,
  `convolvedPell_analyticCont_I_eq`, `tendsto_convolvedPell_abel_I_rational`,
  `tendsto_convolvedPell_abel_I`: convolved Pell generating function on `{‖w‖ < 1}`, analytic
  continuation on `ℂ \ {1}`, repaired phase-exponent formula at `w = I`, and radial Abel limit.
- `convolvedPell_analyticCont_I_one`..`convolvedPell_analyticCont_I_four`,
  `tendsto_convolvedPell_one_abel_I`..`tendsto_convolvedPell_four_abel_I`,
  `euler_I_pow_zero`..`euler_I_pow_three`: explicit `N = 1..4` polynomial radial Abel limits and
  Euler's power sums `∑_{σ=0}^∞ I^σ σ^k` (`k = 0, 1, 2, 3`) at `t = π / 2`.
- `outerRationalSum_neg_one_eq_chebyshevU`, `outerRationalSum_neg_one_eq_sin`,
  `tendsto_alternating_choose_abel`, `tendsto_alternating_choose_abel_pow`,
  `two_rpow_mul_sin_pi_div_four_eq_piecewise`: alternating binomial identity at
  `t = π` and its periodic mod-4 closed form.
- `outerRationalSum_neg_one_one`..`outerRationalSum_neg_one_four`,
  `tendsto_alternating_choose_one_abel`..`tendsto_alternating_choose_four_abel`,
  `euler_neg_one_pow_zero`..`euler_neg_one_pow_three`: explicit `N = 1..4` alternating polynomial
  radial Abel limits and Euler's alternating power sums `∑_{σ=0}^∞ (-1)^σ σ^k` (`k = 0..3`).

## Source correspondence

- `main.tex` (arXiv:2605.03200): Section 3.2 unit-circle
  specializations at `t = π / 3` (lines 412–419), `t = π / 2` (lines 421–456), and `t = π`
  (`\label{eq14}`, piecewise formula, and examples at lines 489–523).

## Formalization Notes

In `main.tex:427`, the phase exponent for the convolved Pell analytic continuation at `t = π / 2`
is printed as `(3 N - 5) π / 8` rather than `(5 - 3 N) π / 8`. This module proves the repaired
formula in `convolvedPell_analyticCont_I`, `convolvedPell_analyticCont_I_eq`, and
`tendsto_convolvedPell_abel_I`; see `README.md#formalization-notes` and
`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2605_03200

open Polynomial Polynomial.Chebyshev Finset Filter Topology

/-! ### Unit-circle specialization at `t = π / 3` -/

/-- Evaluation of the inner analytic continuation at `z = exp(I π / 3)`:
`innerRationalSum N (exp(I π / 3)) = exp((N + 1) π / 6 * I) * U_{N - 1}(I)`. -/
theorem innerRationalSum_exp_pi_div_three {N : ℕ} (hN : 1 ≤ N) :
    innerRationalSum N (Complex.exp (Complex.I * (Real.pi / 3))) =
      Complex.exp ((((N : ℂ) + 1) * Real.pi / 6) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval Complex.I := by
  have hsin : Real.sin ((Real.pi / 3) / 2) = 1 / 2 := by
    rw [show (Real.pi / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have h := innerRationalSum_exp_I_mul_of_sin_pos hN
    (by linarith : 0 < Real.sin ((Real.pi / 3) / 2))
  rw [hsin] at h; norm_num at h; rw [h]
  congr 1
  · congr 2; ring
  · congr 1
    rw [show (3 * ((Real.pi : ℂ) / 3) + (Real.pi : ℂ)) / 4 * Complex.I =
        Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]

/-- Pell number representation via the inner analytic continuation at `z = exp(I π / 3)`:
`exp(-(2 N - 1) π / 3 * I) * innerRationalSum N (exp(I π / 3)) = P_N`. -/
theorem pellNum_eq_innerRationalSum_exp_pi_div_three {N : ℕ} (hN : 1 ≤ N) :
    Complex.exp (-((2 * (N : ℂ) - 1) * Real.pi / 3) * Complex.I) *
        innerRationalSum N (Complex.exp (Complex.I * (Real.pi / 3))) =
      (pellNum N : ℂ) := by
  rw [innerRationalSum_exp_pi_div_three hN, ← mul_assoc, ← Complex.exp_add]
  have hexp :
      Complex.exp
          (-((2 * (N : ℂ) - 1) * Real.pi / 3) * Complex.I +
            (((N : ℂ) + 1) * Real.pi / 6) * Complex.I) =
        (-Complex.I) ^ (N - 1) := by
    have harg :
        -((2 * (N : ℂ) - 1) * Real.pi / 3) * Complex.I +
            (((N : ℂ) + 1) * Real.pi / 6) * Complex.I =
          ((N - 1 : ℕ) : ℂ) * (-(Real.pi / 2 * Complex.I)) := by
      have hint : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
        exact_mod_cast (by omega : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1)
      rw [hint]; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp, ← pellNum_eq_chebyshevU hN]

/-! ### Unit-circle specialization at `t = π / 2` and convolved Pell series -/

/-- Evaluation of the inner analytic continuation at `z = exp(I π / 2)`:
`innerRationalSum N (exp(I π / 2)) =
2^{-(N + 1)/4} exp((N + 1) π / 8 * I) U_{N - 1}(2^{-1/4} exp(I 5 π / 8))`. -/
theorem innerRationalSum_exp_pi_div_two {N : ℕ} (hN : 1 ≤ N) :
    innerRationalSum N (Complex.exp (Complex.I * (Real.pi / 2))) =
      (2 : ℂ) ^ (-(((N : ℂ) + 1) / 4)) *
        Complex.exp ((((N : ℂ) + 1) * Real.pi / 8) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))) := by
  have hsin : Real.sin ((Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hne : Real.sin ((Real.pi / 2) / 2) ≠ 0 := by rw [hsin]; positivity
  have hsqrt : (2 : ℂ) * (Real.sin ((Real.pi / 2) / 2) : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [hsin]; push_cast; ring
  have hlog : Complex.log (Real.sqrt 2 : ℂ) = Complex.log (2 : ℂ) / 2 := by
    have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by simp
    rw [← Complex.ofReal_log (Real.sqrt_nonneg 2), Real.log_sqrt zero_le_two, hlog2]
    push_cast; ring
  have hcpow : ∀ a : ℂ, ((Real.sqrt 2 : ℂ)) ^ a = (2 : ℂ) ^ (a / 2) := fun a ↦ by
    have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    rw [Complex.cpow_def_of_ne_zero hsq_ne, Complex.cpow_def_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0),
      hlog]
    congr 1; ring
  have h := innerRationalSum_exp_I_mul hN hne
  rw [hsqrt, hcpow, hcpow] at h; push_cast at h ⊢; rw [h]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 2; ring
  · congr 1; rw [div_eq_mul_inv, ← Complex.cpow_neg, mul_comm]
    congr 1 <;> [congr 1; congr 1] <;> ring

/-- Generating series for the convolved Pell numbers `P_N^{(σ)}` on the open unit disc `‖w‖ < 1`:
`∑_{σ=0}^∞ w^σ P_N^{(σ)} = convolvedPellRational N w`. -/
theorem hasSum_pow_mul_convolvedPell {N : ℕ} (hN : 1 ≤ N) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun σ : ℕ ↦ w ^ σ * (convolvedPell σ N : ℂ)) (convolvedPellRational N w) := by
  have hterm : ∀ j ∈ Finset.range ((N - 1) / 2 + 1),
      HasSum
        (fun σ : ℕ ↦
          (-1 : ℂ) ^ j * (coeffA N σ j : ℂ) * Complex.I ^ (N - 1 - 2 * j) * w ^ σ)
        ((-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
          (2 * Complex.I) ^ (N - 1 - 2 * j) / (1 - w) ^ (N - j)) := by
    intro j hj
    have hj' : j ≤ (N - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := (hasSum_coeffA_mul_pow hN hj' hw).mul_left
      ((-1 : ℂ) ^ j * Complex.I ^ (N - 1 - 2 * j))
    have hrhs :
        (-1 : ℂ) ^ j * Complex.I ^ (N - 1 - 2 * j) *
            (((N - 1 - j).choose j : ℂ) * (2 : ℂ) ^ (N - 1 - 2 * j) / (1 - w) ^ (N - j)) =
          (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
            (2 * Complex.I) ^ (N - 1 - 2 * j) / (1 - w) ^ (N - j) := by
      rw [mul_pow]; ring
    rw [hrhs] at h
    exact h.congr_fun fun σ ↦ by ring
  have hsum := (hasSum_sum hterm).mul_left ((-Complex.I) ^ (N - 1))
  rw [← convolvedPellRational_def] at hsum
  refine hsum.congr_fun fun σ ↦ ?_
  rw [convolvedPell_eq_chebyshevUDerivScaled hN σ, chebyshevUDerivScaled_eq_sum_coeffA hN σ,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `tsum` form of the convolved Pell generating series on `{‖w‖ < 1}`. -/
theorem tsum_pow_mul_convolvedPell {N : ℕ} (hN : 1 ≤ N) {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' σ : ℕ, w ^ σ * (convolvedPell σ N : ℂ)) = convolvedPellRational N w :=
  (hasSum_pow_mul_convolvedPell hN hw).tsum_eq

/-- `convolvedPellRational N` is complex-analytic on `ℂ \ {1}`. -/
theorem analyticOnNhd_convolvedPellRational (N : ℕ) :
    AnalyticOnNhd ℂ (convolvedPellRational N) {w : ℂ | w ≠ 1} := by
  rw [show convolvedPellRational N =
      fun w : ℂ ↦ (-Complex.I) ^ (N - 1) *
        (∑ j ∈ Finset.range ((N - 1) / 2 + 1),
          fun z : ℂ ↦ (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
            (2 * Complex.I) ^ (N - 1 - 2 * j) / (1 - z) ^ (N - j)) w by
      funext w; rw [convolvedPellRational_def, Finset.sum_apply]]
  refine analyticOnNhd_const.mul (Finset.analyticOnNhd_sum _ fun j _ ↦ ?_)
  refine ((analyticOnNhd_const.mul analyticOnNhd_const).mul analyticOnNhd_const).div
    ((analyticOnNhd_const.sub analyticOnNhd_id).pow _) fun w hw ↦ ?_
  exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hw))

private lemma isPreconnected_compl_one' : IsPreconnected {w : ℂ | w ≠ (1 : ℂ)} := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected

/-- Uniqueness of analytic continuation on `ℂ \ {1}` for the convolved Pell generating series
`∑' σ, w ^ σ * P_N^{(σ)}`: any function analytic on `ℂ \ {1}` agreeing with the series on
`{‖w‖ < 1}` coincides with `convolvedPellRational N` on all of `ℂ \ {1}`. -/
theorem eqOn_convolvedPellRational_of_analyticOnNhd {N : ℕ} (hN : 1 ≤ N) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {w : ℂ | w ≠ 1})
    (hagree : ∀ w : ℂ, ‖w‖ < 1 → f w = ∑' σ : ℕ, w ^ σ * (convolvedPell σ N : ℂ)) :
    Set.EqOn f (convolvedPellRational N) {w : ℂ | w ≠ 1} := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_convolvedPellRational N)
    isPreconnected_compl_one' (z₀ := (0 : ℂ)) (by norm_num) ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun w hw ↦ ?_
  have hnorm : ‖w‖ < 1 := by simpa using hw
  rw [hagree w hnorm, tsum_pow_mul_convolvedPell hN hnorm]

/-- Evaluation of the convolved Pell analytic continuation at `w = I`:
`convolvedPellRational N I =
2^{-(N + 1)/4} exp((5 - 3 N) π / 8 * I) U_{N - 1}(2^{-1/4} exp(I 5 π / 8))`. -/
theorem convolvedPell_analyticCont_I {N : ℕ} (hN : 1 ≤ N) :
    convolvedPellRational N Complex.I =
      (2 : ℂ) ^ (-(((N : ℂ) + 1) / 4)) *
        Complex.exp (((5 - 3 * (N : ℂ)) * Real.pi / 8) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))) := by
  rw [convolvedPellRational_I]
  have hpowI :
      (-Complex.I) ^ (N - 1) =
        Complex.exp (-(((N : ℂ) - 1) * Real.pi / 2) * Complex.I) := by
    have hint : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      exact_mod_cast (by omega : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1)
    have hnegI : -Complex.I = Complex.exp (-(Real.pi / 2 * Complex.I)) := by
      rw [← Complex.inv_I, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    rw [hnegI, ← Complex.exp_nat_mul, hint]
    congr 1; ring
  have hI : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
  conv_lhs =>
    arg 2
    rw [← hI, innerRationalSum_exp_pi_div_two hN]
  rw [hpowI]
  calc
    Complex.exp (-(((N : ℂ) - 1) * Real.pi / 2) * Complex.I) *
        ((2 : ℂ) ^ (-(((N : ℂ) + 1) / 4)) *
          Complex.exp ((((N : ℂ) + 1) * Real.pi / 8) * Complex.I) *
          (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
            ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))))
      = (2 : ℂ) ^ (-(((N : ℂ) + 1) / 4)) *
          (Complex.exp (-(((N : ℂ) - 1) * Real.pi / 2) * Complex.I) *
            Complex.exp ((((N : ℂ) + 1) * Real.pi / 8) * Complex.I)) *
          (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
            ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))) := by ring
    _ = (2 : ℂ) ^ (-(((N : ℂ) + 1) / 4)) *
          Complex.exp (((5 - 3 * (N : ℂ)) * Real.pi / 8) * Complex.I) *
          (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
            ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))) := by
        rw [← Complex.exp_add]; congr 3; ring

/-- Analytic-continuation evaluation of the convolved Pell series `∑' σ, w ^ σ * P_N^{(σ)}` at
`w = I`: any function `f` analytic on `ℂ \ {1}` agreeing with the series on `{‖w‖ < 1}` satisfies
`f I = 2^{-(N + 1)/4} exp((5 - 3 N) π / 8 * I) U_{N - 1}(2^{-1/4} exp(I 5 π / 8))`. -/
theorem convolvedPell_analyticCont_I_eq {N : ℕ} (hN : 1 ≤ N) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {w : ℂ | w ≠ 1})
    (hagree : ∀ w : ℂ, ‖w‖ < 1 → f w = ∑' σ : ℕ, w ^ σ * (convolvedPell σ N : ℂ)) :
    f Complex.I =
      (2 : ℂ) ^ (-(((N : ℂ) + 1) / 4)) *
        Complex.exp (((5 - 3 * (N : ℂ)) * Real.pi / 8) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))) := by
  have hI1 : (Complex.I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [eqOn_convolvedPellRational_of_analyticOnNhd hN hf hagree hI1]
  exact convolvedPell_analyticCont_I hN

/-- Radial Abel limit of the convolved Pell series at `w = I` to `convolvedPellRational N I`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ P_N^{(σ)} = convolvedPellRational N I`. -/
theorem tendsto_convolvedPell_abel_I_rational {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (convolvedPell σ N : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (convolvedPellRational N Complex.I)) := by
  let F : ℝ → ℂ := fun r ↦ convolvedPellRational N ((r : ℂ) * Complex.I)
  have hev : (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (convolvedPell σ N : ℂ))
      =ᶠ[nhdsWithin 1 (Set.Iio 1)] F := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact tsum_pow_mul_convolvedPell hN
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Complex.norm_I, mul_one]
          exact hr.2)
  have hI1 : (Complex.I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hcont_at : ContinuousAt (convolvedPellRational N) (((1 : ℝ) : ℂ) * Complex.I) := by
    simpa using (analyticOnNhd_convolvedPellRational N Complex.I hI1).continuousAt
  have hcont : ContinuousAt F 1 :=
    ContinuousAt.comp hcont_at (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  rw [← (by simp [F] : F 1 = convolvedPellRational N Complex.I)]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Radial Abel limit of the convolved Pell series at `w = I`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ P_N^{(σ)} =
2^{-(N + 1)/4} exp((5 - 3 N) π / 8 * I) U_{N - 1}(2^{-1/4} exp(I 5 π / 8))`. -/
theorem tendsto_convolvedPell_abel_I {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (convolvedPell σ N : ℂ))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds
        ((2 : ℂ) ^ (-(((N : ℂ) + 1) / 4)) *
          Complex.exp (((5 - 3 * (N : ℂ)) * Real.pi / 8) * Complex.I) *
          (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
            ((2 : ℂ) ^ (-(1 / 4 : ℂ)) * Complex.exp (Complex.I * (5 * Real.pi / 8))))) := by
  rw [← convolvedPell_analyticCont_I hN]
  exact tendsto_convolvedPell_abel_I_rational hN

private lemma one_sub_I_ne_zero : (1 : ℂ) - Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

/-- Evaluation of the `N = 1` convolved Pell analytic continuation at `w = I`: `1 / 2 + I / 2`. -/
theorem convolvedPell_analyticCont_I_one :
    convolvedPellRational 1 Complex.I = 1 / 2 + Complex.I / 2 := by
  rw [convolvedPellRational_I, show 1 - 1 = 0 by decide, pow_zero, one_mul,
    innerRationalSum_one, div_eq_iff one_sub_I_ne_zero]
  ring_nf; simp [Complex.I_sq]; norm_num

/-- Evaluation of the `N = 2` convolved Pell analytic continuation at `w = I`: `I`. -/
theorem convolvedPell_analyticCont_I_two :
    convolvedPellRational 2 Complex.I = Complex.I := by
  rw [convolvedPellRational_I, show 2 - 1 = 1 by decide, pow_one, innerRationalSum_two,
    mul_div_assoc', div_eq_iff (pow_ne_zero 2 one_sub_I_ne_zero)]
  ring_nf; simp [Complex.I_sq]

/-- Evaluation of the `N = 3` convolved Pell analytic continuation at `w = I`:
`-1 + (3 / 2) I`. -/
theorem convolvedPell_analyticCont_I_three :
    convolvedPellRational 3 Complex.I = -1 + (3 / 2 : ℂ) * Complex.I := by
  rw [convolvedPellRational_I, show 3 - 1 = 2 by decide,
    innerRationalSum_three (Ne.symm (sub_ne_zero.mp one_sub_I_ne_zero))]
  field_simp [one_sub_I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring

/-- Evaluation of the `N = 4` convolved Pell analytic continuation at `w = I`: `-3 + I`. -/
theorem convolvedPell_analyticCont_I_four :
    convolvedPellRational 4 Complex.I = -3 + Complex.I := by
  rw [convolvedPellRational_I, show 4 - 1 = 3 by decide,
    innerRationalSum_four (Ne.symm (sub_ne_zero.mp one_sub_I_ne_zero))]
  field_simp [one_sub_I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring

/-- Explicit `N = 1` radial Abel limit at `t = π / 2`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ = 1 / 2 + I / 2`. -/
theorem tendsto_convolvedPell_one_abel_I :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2 + Complex.I / 2)) := by
  have h := tendsto_convolvedPell_abel_I_rational (by decide : 1 ≤ 1)
  rw [convolvedPell_analyticCont_I_one] at h
  refine h.congr fun r ↦ tsum_congr fun σ ↦ ?_
  simp [convolvedPell_one]

/-- Explicit `N = 2` polynomial radial Abel limit at `t = π / 2`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ (2 + 2 σ) = I`. -/
theorem tendsto_convolvedPell_two_abel_I :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (2 + 2 * (σ : ℂ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds Complex.I) := by
  have h := tendsto_convolvedPell_abel_I_rational (by decide : 1 ≤ 2)
  rw [convolvedPell_analyticCont_I_two] at h
  refine h.congr fun r ↦ tsum_congr fun σ ↦ ?_
  rw [convolvedPell_two]
  push_cast
  ring

/-- Explicit `N = 3` polynomial radial Abel limit at `t = π / 2`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ (1 + σ) (5 + 2 σ) = -1 + (3 / 2) I`. -/
theorem tendsto_convolvedPell_three_abel_I :
    Filter.Tendsto
      (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * ((1 + (σ : ℂ)) * (5 + 2 * (σ : ℂ))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-1 + (3 / 2 : ℂ) * Complex.I)) := by
  have h := tendsto_convolvedPell_abel_I_rational (by decide : 1 ≤ 3)
  rw [convolvedPell_analyticCont_I_three] at h
  refine h.congr fun r ↦ tsum_congr fun σ ↦ ?_
  rw [convolvedPell_three]
  push_cast
  ring

/-- Explicit `N = 4` polynomial radial Abel limit at `t = π / 2`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ (2 / 3) (1 + σ) (2 + σ) (9 + 2 σ) = -3 + I`. -/
theorem tendsto_convolvedPell_four_abel_I :
    Filter.Tendsto
      (fun r : ℝ ↦
        ∑' σ : ℕ,
          ((r : ℂ) * Complex.I) ^ σ *
            ((2 / 3 : ℂ) * (1 + (σ : ℂ)) * (2 + (σ : ℂ)) * (9 + 2 * (σ : ℂ))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-3 + Complex.I)) := by
  have h := tendsto_convolvedPell_abel_I_rational (by decide : 1 ≤ 4)
  rw [convolvedPell_analyticCont_I_four] at h
  refine h.congr fun r ↦ tsum_congr fun σ ↦ ?_
  have hq :
      ((convolvedPell σ 4 : ℚ) : ℂ) =
        (((2 / 3 : ℚ) * (σ + 1) * (σ + 2) * (2 * σ + 9) : ℚ) : ℂ) :=
    congrArg (fun x : ℚ ↦ (x : ℂ)) (convolvedPell_four σ)
  push_cast at hq
  rw [hq]
  ring

/-! ### Euler power sums at `z = I` -/

private lemma natCast_choose_add_two_C (σ : ℕ) :
    (((σ + 2).choose 2 : ℕ) : ℂ) = ((σ : ℂ) + 2) * ((σ : ℂ) + 1) / 2 := by
  have hnat : 2 * (σ + 2).choose 2 = (σ + 2) * (σ + 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (σ + 2) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.factorial_two, mul_one] at hdesc
    rw [show σ + 2 - 1 = σ + 1 by omega] at hdesc; linarith
  have hcast : (2 : ℂ) * (((σ + 2).choose 2 : ℕ) : ℂ) = ((σ : ℂ) + 2) * ((σ : ℂ) + 1) := by
    exact_mod_cast hnat
  linear_combination (1 / 2 : ℂ) * hcast

private lemma natCast_choose_add_three_C (σ : ℕ) :
    (((σ + 3).choose 3 : ℕ) : ℂ) = ((σ : ℂ) + 3) * ((σ : ℂ) + 2) * ((σ : ℂ) + 1) / 6 := by
  have hnat : 6 * (σ + 3).choose 3 = (σ + 3) * (σ + 2) * (σ + 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (σ + 3) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdesc
    rw [show Nat.factorial 3 = 6 by decide, show σ + 3 - 1 = σ + 2 by omega,
      show σ + 3 - 2 = σ + 1 by omega] at hdesc; linarith
  have hcast :
      (6 : ℂ) * (((σ + 3).choose 3 : ℕ) : ℂ) =
        ((σ : ℂ) + 3) * ((σ : ℂ) + 2) * ((σ : ℂ) + 1) := by
    exact_mod_cast hnat
  linear_combination (1 / 6 : ℂ) * hcast

private lemma tsum_pow_mul_natCast_zero {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' σ : ℕ, z ^ σ * (σ : ℂ) ^ 0) = 1 / (1 - z) := by
  simpa using (hasSum_pow_one hz).tsum_eq

private lemma tsum_pow_mul_natCast_one {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' σ : ℕ, z ^ σ * (σ : ℂ) ^ 1) = z / (1 - z) ^ 2 := by
  have hne : 1 - z ≠ 0 := by
    intro h; have : ‖z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  have hlhs :
      (∑' σ : ℕ, z ^ σ * (σ : ℂ) ^ 1) = ∑' σ : ℕ, (z ^ σ * ((σ : ℂ) + 1) - z ^ σ) := by
    congr 1; funext σ; ring
  rw [hlhs, (hasSum_pow_mul_add_one hz).summable.tsum_sub (hasSum_pow_one hz).summable,
    (hasSum_pow_mul_add_one hz).tsum_eq, (hasSum_pow_one hz).tsum_eq]
  field_simp [hne]; ring

private lemma tsum_pow_mul_natCast_two {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' σ : ℕ, z ^ σ * (σ : ℂ) ^ 2) = z * (1 + z) / (1 - z) ^ 3 := by
  have hcomb := (((hasSum_choose_mul_geometric_of_norm_lt_one 2 hz).mul_left 2).sub
    ((hasSum_pow_mul_add_one hz).mul_left 3 |>.sub (hasSum_pow_one hz))).tsum_eq
  have hne : 1 - z ≠ 0 := by
    intro h; have : ‖z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  convert hcomb using 1
  · congr 1; funext σ; rw [natCast_choose_add_two_C]; ring
  · field_simp [hne]; ring

private lemma tsum_pow_mul_natCast_three {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' σ : ℕ, z ^ σ * (σ : ℂ) ^ 3) = z * (1 + 4 * z + z ^ 2) / (1 - z) ^ 4 := by
  have hcomb := ((((hasSum_choose_mul_geometric_of_norm_lt_one 3 hz).mul_left 6).sub
    ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hz).mul_left 12)).add
    ((hasSum_pow_mul_add_one hz).mul_left 7 |>.sub (hasSum_pow_one hz))).tsum_eq
  have hne : 1 - z ≠ 0 := by
    intro h; have : ‖z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  convert hcomb using 1
  · congr 1; funext σ; rw [natCast_choose_add_two_C, natCast_choose_add_three_C]; ring
  · field_simp [hne]; ring

private lemma tendsto_euler_zero {w : ℂ} (hw : ‖w‖ = 1) (hw1 : 1 - w ≠ 0) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * w) ^ σ * (σ : ℂ) ^ 0)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / (1 - w))) := by
  let F : ℝ → ℂ := fun r ↦ 1 / (1 - (r : ℂ) * w)
  have hev : (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * w) ^ σ * (σ : ℂ) ^ 0)
      =ᶠ[nhdsWithin 1 (Set.Iio 1)] F := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact tsum_pow_mul_natCast_zero
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hw, mul_one]; exact hr.2)
  have hcont : ContinuousAt F 1 := continuousAt_const.div
    (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
    (by simpa using hw1)
  rw [← (by simp [F] : F 1 = 1 / (1 - w))]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

private lemma tendsto_euler_one {w : ℂ} (hw : ‖w‖ = 1) (hw1 : 1 - w ≠ 0) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * w) ^ σ * (σ : ℂ) ^ 1)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (w / (1 - w) ^ 2)) := by
  let F : ℝ → ℂ := fun r ↦ ((r : ℂ) * w) / (1 - (r : ℂ) * w) ^ 2
  have hev : (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * w) ^ σ * (σ : ℂ) ^ 1)
      =ᶠ[nhdsWithin 1 (Set.Iio 1)] F := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact tsum_pow_mul_natCast_one
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hw, mul_one]; exact hr.2)
  have hcont : ContinuousAt F 1 :=
    (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).div
      ((continuousAt_const.sub
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow 2)
      (by simpa using pow_ne_zero 2 hw1)
  rw [← (by simp [F] : F 1 = w / (1 - w) ^ 2)]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

private lemma tendsto_euler_two {w : ℂ} (hw : ‖w‖ = 1) (hw1 : 1 - w ≠ 0) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * w) ^ σ * (σ : ℂ) ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (w * (1 + w) / (1 - w) ^ 3)) := by
  let F : ℝ → ℂ := fun r ↦ ((r : ℂ) * w) * (1 + (r : ℂ) * w) / (1 - (r : ℂ) * w) ^ 3
  have hev : (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * w) ^ σ * (σ : ℂ) ^ 2)
      =ᶠ[nhdsWithin 1 (Set.Iio 1)] F := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact tsum_pow_mul_natCast_two
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hw, mul_one]; exact hr.2)
  have hcont : ContinuousAt F 1 :=
    ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).mul
      (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).div
      ((continuousAt_const.sub
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow 3)
      (by simpa using pow_ne_zero 3 hw1)
  rw [← (by simp [F] : F 1 = w * (1 + w) / (1 - w) ^ 3)]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

private lemma tendsto_euler_three {w : ℂ} (hw : ‖w‖ = 1) (hw1 : 1 - w ≠ 0) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * w) ^ σ * (σ : ℂ) ^ 3)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (w * (1 + 4 * w + w ^ 2) / (1 - w) ^ 4)) := by
  let F : ℝ → ℂ := fun r ↦
    ((r : ℂ) * w) * (1 + 4 * ((r : ℂ) * w) + ((r : ℂ) * w) ^ 2) / (1 - (r : ℂ) * w) ^ 4
  have hev : (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * w) ^ σ * (σ : ℂ) ^ 3)
      =ᶠ[nhdsWithin 1 (Set.Iio 1)] F := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact tsum_pow_mul_natCast_three
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hw, mul_one]; exact hr.2)
  have hcont : ContinuousAt F 1 :=
    ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).mul
      ((continuousAt_const.add
        (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).add
        ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).pow 2))).div
      ((continuousAt_const.sub
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow 4)
      (by simpa using pow_ne_zero 4 hw1)
  rw [← (by simp [F] : F 1 = w * (1 + 4 * w + w ^ 2) / (1 - w) ^ 4)]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Radial Abel limit for Euler's geometric series at `z = I`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ σ^0 = 1 / 2 + I / 2`. -/
theorem euler_I_pow_zero :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (σ : ℂ) ^ 0)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2 + Complex.I / 2)) := by
  have h := tendsto_euler_zero Complex.norm_I one_sub_I_ne_zero
  have hval : 1 / (1 - Complex.I) = 1 / 2 + Complex.I / 2 := by
    rw [div_eq_iff one_sub_I_ne_zero]; ring_nf; simp [Complex.I_sq]; norm_num
  rwa [hval] at h

/-- Radial Abel limit for Euler's first-power series at `z = I`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ σ^1 = -1 / 2`. -/
theorem euler_I_pow_one :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (σ : ℂ) ^ 1)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-(1 / 2 : ℂ))) := by
  have h := tendsto_euler_one Complex.norm_I one_sub_I_ne_zero
  have hval : Complex.I / (1 - Complex.I) ^ 2 = -(1 / 2 : ℂ) := by
    rw [div_eq_iff (pow_ne_zero 2 one_sub_I_ne_zero)]; ring_nf; simp [Complex.I_sq]
  rwa [hval] at h

/-- Radial Abel limit for Euler's second-power series at `z = I`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ σ^2 = -I / 2`. -/
theorem euler_I_pow_two :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (σ : ℂ) ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-(Complex.I / 2))) := by
  have h := tendsto_euler_two Complex.norm_I one_sub_I_ne_zero
  have hval : Complex.I * (1 + Complex.I) / (1 - Complex.I) ^ 3 = -(Complex.I / 2) := by
    rw [div_eq_iff (pow_ne_zero 3 one_sub_I_ne_zero)]; ring_nf; simp [Complex.I_sq]; ring
  rwa [hval] at h

/-- Radial Abel limit for Euler's third-power series at `z = I`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (r I)^σ σ^3 = 1`. -/
theorem euler_I_pow_three :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, ((r : ℂ) * Complex.I) ^ σ * (σ : ℂ) ^ 3)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have h := tendsto_euler_three Complex.norm_I one_sub_I_ne_zero
  have hval : Complex.I * (1 + 4 * Complex.I + Complex.I ^ 2) / (1 - Complex.I) ^ 4 = 1 := by
    rw [div_eq_iff (pow_ne_zero 4 one_sub_I_ne_zero)]; ring_nf; simp [Complex.I_sq]; ring
  rwa [hval] at h

/-! ### Unit-circle specialization at `t = π`, alternating binomial series, and Euler sums -/

/-- Chebyshev evaluation of the outer analytic continuation at `z = -1`:
`(-1)^{N - 1} outerRationalSum N (-1) = (-1)^{N - 1} 2^{-(N + 1)/2} U_{N - 1}(-1 / √2)`. -/
theorem outerRationalSum_neg_one_eq_chebyshevU {N : ℕ} (hN : 1 ≤ N) :
    (-1 : ℂ) ^ (N - 1) * outerRationalSum N (-1) =
      (-1 : ℂ) ^ (N - 1) * (2 : ℂ) ^ (-(((N : ℂ) + 1) / 2)) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (-1 / (Real.sqrt 2 : ℂ)) := by
  have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
  have h := outerRationalSum_exp_I_mul_of_sin_pos hN (by linarith : 0 < Real.sin (Real.pi / 2))
  rw [hexp, hsin] at h; norm_num at h
  have hpow2 :
      (((2 : ℝ) ^ (-(((N : ℝ) + 1) / 2)) : ℝ) : ℂ) = (2 : ℂ) ^ (-(((N : ℂ) + 1) / 2)) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  have hexp_arg :
      Complex.exp ((5 * (Real.pi : ℂ) - (Real.pi : ℂ)) / 4 * Complex.I) = -1 := by
    rw [show (5 * (Real.pi : ℂ) - (Real.pi : ℂ)) / 4 * Complex.I = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rw [h, hpow2, hexp_arg]
  ring

/-- Trigonometric evaluation of the outer analytic continuation at `z = -1`:
`(-1)^{N - 1} outerRationalSum N (-1) = 2^{-N / 2} sin(N π / 4)`. -/
theorem outerRationalSum_neg_one_eq_sin {N : ℕ} (hN : 1 ≤ N) :
    (-1 : ℂ) ^ (N - 1) * outerRationalSum N (-1) =
      (2 : ℂ) ^ (-(N : ℂ) / 2) * Complex.sin ((N : ℂ) * Real.pi / 4) := by
  rw [outerRationalSum_neg_one_eq_chebyshevU hN]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show m + 1 - 1 = m by omega, show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega]
  clear hN
  set s : ℂ := 1 / (Real.sqrt 2 : ℂ)
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_sq : s ^ 2 = 1 / 2 := by simp only [s]; field_simp [hsqrt_ne]; exact hsq2.symm
  have hs_mul : s * (Real.sqrt 2 : ℂ) = 1 := one_div_mul_cancel hsqrt_ne
  have htwo : (2 : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
    have h1 : (2 : ℂ) ^ ((1 : ℂ) / 2) = (((2 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
    rw [h1, ← Real.sqrt_eq_rpow]
  have hhalf : (2 : ℂ) ^ (-((1 : ℂ) / 2)) = s := by
    rw [Complex.cpow_neg, htwo]; dsimp [s]; rw [one_div]
  have hpow2 : ∀ k : ℕ, (2 : ℂ) ^ (-((k : ℂ) / 2)) = s ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show -(((k + 1 : ℕ) : ℂ) / 2) = -((k : ℂ) / 2) + -((1 : ℂ) / 2) by push_cast; ring,
        Complex.cpow_add _ _ (two_ne_zero : (2 : ℂ) ≠ 0), ih, hhalf, pow_succ]
  have hexp1 : -((((m + 1 : ℕ) : ℂ) + 1) / 2) = -(((m + 2 : ℕ) : ℂ) / 2) := by push_cast; ring
  have hexp2 : -(((m + 1 : ℕ) : ℂ)) / 2 = -(((m + 1 : ℕ) : ℂ) / 2) := by ring
  rw [hexp1, hpow2 (m + 2), hexp2, hpow2 (m + 1)]
  clear hexp1 hexp2
  push_cast
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, one_mul,
      Polynomial.Chebyshev.U_zero, Polynomial.eval_one, mul_one]
    have hsin : Complex.sin ((Real.pi : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin,
        Real.sin_pi_div_four, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hsin]; linear_combination hs_sq - (1 / 2 : ℂ) * hs_mul
  | one =>
    simp only [Nat.cast_one, pow_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    have hsin : Complex.sin ((1 + 1 : ℂ) * Real.pi / 4) = 1 := by
      rw [show (1 + 1 : ℂ) * Real.pi / 4 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_two]
      simp
    rw [hsin, mul_one, show -1 / (Real.sqrt 2 : ℂ) = -s by dsimp [s]; ring, pow_succ]
    linear_combination (2 * s ^ 2) * hs_sq
  | more m ih0 ih1 =>
    have harg_eq : -1 / (Real.sqrt 2 : ℂ) = -s := by dsimp [s]; ring
    rw [harg_eq] at ih0 ih1 ⊢
    have hrecU :
        (Polynomial.Chebyshev.U ℂ ((m + 2 : ℕ) : ℤ)).eval (-s) =
          2 * (-s) * (Polynomial.Chebyshev.U ℂ ((m + 1 : ℕ) : ℤ)).eval (-s) -
            (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (-s) := by
      push_cast
      simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have hsin_sum :
        Complex.sin (((m : ℂ) + 2 + 1) * Real.pi / 4) +
            Complex.sin (((m : ℂ) + 1) * Real.pi / 4) =
          (Real.sqrt 2 : ℂ) * Complex.sin (((m : ℂ) + 1 + 1) * Real.pi / 4) := by
      rw [show ((m : ℂ) + 2 + 1) * Real.pi / 4 =
            ((m : ℂ) + 1 + 1) * Real.pi / 4 + (Real.pi : ℂ) / 4 by ring,
        show ((m : ℂ) + 1) * Real.pi / 4 =
            ((m : ℂ) + 1 + 1) * Real.pi / 4 - (Real.pi : ℂ) / 4 by ring,
        Complex.sin_add, Complex.sin_sub,
        show Complex.cos ((Real.pi : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
            Real.cos_pi_div_four, Complex.ofReal_div, Complex.ofReal_ofNat]]
      ring_nf
    have hlhs :
        (-1 : ℂ) ^ (m + 2) * s ^ (m + 2 + 2) *
            (Polynomial.Chebyshev.U ℂ ((m + 2 : ℕ) : ℤ)).eval (-s) =
          ((-1 : ℂ) ^ (m + 1) * s ^ (m + 1 + 2) *
              (Polynomial.Chebyshev.U ℂ ((m + 1 : ℕ) : ℤ)).eval (-s)) -
            s ^ 2 * ((-1 : ℂ) ^ m * s ^ (m + 2) *
              (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (-s)) := by
      rw [hrecU]; simp only [pow_succ]
      linear_combination
        -2 * (-1 : ℂ) ^ m * s ^ (m + 3) *
          (Polynomial.Chebyshev.U ℂ ((m + 1 : ℕ) : ℤ)).eval (-s) * hs_sq
    rw [hlhs, ih1, ih0]
    push_cast
    calc
      (s ^ (m + 1 + 1) * Complex.sin (((m : ℂ) + 1 + 1) * Real.pi / 4)) -
          s ^ 2 * (s ^ (m + 1) * Complex.sin (((m : ℂ) + 1) * Real.pi / 4))
        = s ^ (m + 2 + 1) * ((Real.sqrt 2 : ℂ) *
            Complex.sin (((m : ℂ) + 1 + 1) * Real.pi / 4) -
            Complex.sin (((m : ℂ) + 1) * Real.pi / 4)) := by
            linear_combination
              -s ^ (m + 2) * Complex.sin (((m : ℂ) + 1 + 1) * Real.pi / 4) * hs_mul
      _ = s ^ (m + 2 + 1) * Complex.sin (((m : ℂ) + 2 + 1) * Real.pi / 4) := by
          rw [← hsin_sum]; ring

/-- Radial Abel limit for the alternating central-binomial series:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-1)^σ C(N + 2σ, N - 1) r^{2σ} = 2^{-N / 2} sin(N π / 4)`. -/
theorem tendsto_alternating_choose_abel {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun r : ℝ ↦
        ∑' σ : ℕ,
          (-1 : ℂ) ^ σ * (((N + 2 * σ).choose (N - 1) : ℕ) : ℂ) * (r : ℂ) ^ (2 * σ))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((2 : ℂ) ^ (-(N : ℂ) / 2) * Complex.sin ((N : ℂ) * Real.pi / 4))) := by
  have hz : ∀ n : ℕ, (N : ℂ) ≠ -(n : ℂ) := by
    intro n h0; have hre := congrArg Complex.re h0; simp at hre
    have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hG : Complex.Gamma (N : ℂ) ≠ 0 := Complex.Gamma_ne_zero hz
  have h := (tendsto_gamma_alternating_abel hz).div_const (Complex.Gamma (N : ℂ))
  have hrhs :
      Complex.Gamma (N : ℂ) * (2 : ℂ) ^ (-(N : ℂ) / 2) * Complex.sin ((N : ℂ) * Real.pi / 4) /
          Complex.Gamma (N : ℂ) =
        (2 : ℂ) ^ (-(N : ℂ) / 2) * Complex.sin ((N : ℂ) * Real.pi / 4) := by field_simp [hG]
  rw [hrhs] at h
  refine h.congr fun r ↦ ?_
  rw [← tsum_div_const]
  refine tsum_congr fun σ ↦ ?_
  rw [choose_add_two_mul_eq_gamma hN σ]; ring

private lemma tendsto_sqrt_nhdsWithin_one :
    Filter.Tendsto Real.sqrt (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 1 (Set.Iio 1)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto
    rw [Real.sqrt_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    change Real.sqrt r < 1
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr.1.le hr.2

/-- Radial Abel limit for the alternating central-binomial series in `(-r)^σ` form:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ C(N + 2σ, N - 1) = 2^{-N / 2} sin(N π / 4)`. -/
theorem tendsto_alternating_choose_abel_pow {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun r : ℝ ↦
        ∑' σ : ℕ, (-(r : ℂ)) ^ σ * (((N + 2 * σ).choose (N - 1) : ℕ) : ℂ))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((2 : ℂ) ^ (-(N : ℂ) / 2) * Complex.sin ((N : ℂ) * Real.pi / 4))) := by
  have h := (tendsto_alternating_choose_abel hN).comp tendsto_sqrt_nhdsWithin_one
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  dsimp [Function.comp]
  refine tsum_congr fun σ ↦ ?_
  have hsq : ((Real.sqrt r : ℂ) ^ 2) = (r : ℂ) := by
    exact_mod_cast Real.sq_sqrt hr.1.le
  rw [pow_mul, hsq, neg_eq_neg_one_mul, mul_pow]
  ring

/-- Piecewise closed-form evaluation of `2^{-N / 2} sin(N π / 4)` for `N : ℕ`:
equals `0` when `4 ∣ N`, and `(-1)^{⌊N / 4⌋} / 2^{⌊(N + 1) / 2⌋}` otherwise. -/
theorem two_rpow_mul_sin_pi_div_four_eq_piecewise (N : ℕ) :
    (2 : ℝ) ^ (-(N : ℝ) / 2) * Real.sin ((N : ℝ) * Real.pi / 4) =
      if 4 ∣ N then 0 else (-1 : ℝ) ^ (N / 4) / (2 : ℝ) ^ ((N + 1) / 2) := by
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_sq : s ^ 2 = (2 : ℝ)⁻¹ := by simp only [s, inv_pow, hsq2]
  have hs_eq : Real.sqrt 2 / 2 = s := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    simp only [s]; field_simp [hne]; linarith
  have hhalf : (2 : ℝ) ^ (-((1 : ℝ) / 2)) = s := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hrpow_s : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℝ) / 2) = s ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show -((k + 1 : ℕ) : ℝ) / 2 = -(k : ℝ) / 2 + -((1 : ℝ) / 2) by push_cast; ring,
        Real.rpow_add (by norm_num), ih, hhalf, pow_succ]
  have hinv_pow : ∀ m : ℕ, ((2 : ℝ) ^ m)⁻¹ = s ^ (2 * m) := fun m ↦ by
    rw [pow_mul, hs_sq, inv_pow]
  rw [hrpow_s N]
  conv_rhs => rw [div_eq_mul_inv, hinv_pow ((N + 1) / 2)]
  set q : ℕ := N / 8
  set r : ℕ := N % 8
  have hN : N = 8 * q + r := (Nat.div_add_mod N 8).symm
  have hr : r < 8 := Nat.mod_lt N (by decide)
  have hsin_per : Real.sin ((N : ℝ) * Real.pi / 4) = Real.sin ((r : ℝ) * Real.pi / 4) := by
    rw [hN]; push_cast
    rw [show ((8 * (q : ℝ) + (r : ℝ)) * Real.pi / 4) =
        (r : ℝ) * Real.pi / 4 + (q : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi ((r : ℝ) * Real.pi / 4) q
  have hdiv4 : N / 4 = 2 * q + r / 4 := by omega
  have hsign : (-1 : ℝ) ^ (N / 4) = (-1 : ℝ) ^ (r / 4) := by
    rw [hdiv4, pow_add, pow_mul]; norm_num
  rw [hsin_per, hsign]
  interval_cases r
  · split_ifs with hdvd
    · simp
    · exfalso; exact hdvd ⟨2 * q, by omega⟩
  · have hndvd : ¬ 4 ∣ N := by omega
    have hexp : 2 * ((N + 1) / 2) = N + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), hexp, Nat.cast_one, one_mul,
      Real.sin_pi_div_four, hs_eq, pow_succ]; norm_num
  · have hndvd : ¬ 4 ∣ N := by omega
    have hexp : 2 * ((N + 1) / 2) = N := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), hexp,
      show ((2 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two]; norm_num
  · have hndvd : ¬ 4 ∣ N := by omega
    have hexp : 2 * ((N + 1) / 2) = N + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), hexp,
      show ((3 : ℕ) : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.sin_pi_sub, Real.sin_pi_div_four, hs_eq, pow_succ]; norm_num
  · split_ifs with hdvd
    · simp
    · exfalso; exact hdvd ⟨2 * q + 1, by omega⟩
  · have hndvd : ¬ 4 ∣ N := by omega
    have hexp : 2 * ((N + 1) / 2) = N + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), hexp,
      show ((5 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_div_four, hs_eq, pow_succ]; norm_num; ring
  · have hndvd : ¬ 4 ∣ N := by omega
    have hexp : 2 * ((N + 1) / 2) = N := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), hexp,
      show ((6 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]; norm_num
  · have hndvd : ¬ 4 ∣ N := by omega
    have hexp : 2 * ((N + 1) / 2) = N + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), hexp,
      show ((7 : ℕ) : ℝ) * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by push_cast; ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_four, hs_eq, pow_succ]; norm_num; ring

/-- Evaluation of the `N = 1` alternating outer analytic continuation at `z = -1`: `1 / 2`. -/
theorem outerRationalSum_neg_one_one :
    (-1 : ℂ) ^ 0 * outerRationalSum 1 (-1) = 1 / 2 := by
  rw [pow_zero, one_mul, outerRationalSum_one]; norm_num

/-- Evaluation of the `N = 2` alternating outer analytic continuation at `z = -1`: `1 / 2`. -/
theorem outerRationalSum_neg_one_two :
    (-1 : ℂ) ^ 1 * outerRationalSum 2 (-1) = 1 / 2 := by
  rw [pow_one, outerRationalSum_two]; norm_num

/-- Evaluation of the `N = 3` alternating outer analytic continuation at `z = -1`: `1 / 4`. -/
theorem outerRationalSum_neg_one_three :
    (-1 : ℂ) ^ 2 * outerRationalSum 3 (-1) = 1 / 4 := by
  rw [outerRationalSum_three (by norm_num)]; norm_num

/-- Evaluation of the `N = 4` alternating outer analytic continuation at `z = -1`: `0`. -/
theorem outerRationalSum_neg_one_four :
    (-1 : ℂ) ^ 3 * outerRationalSum 4 (-1) = 0 := by
  rw [outerRationalSum_four (by norm_num)]; norm_num

/-- Explicit `N = 1` alternating radial Abel limit at `t = π`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ = 1 / 2`. -/
theorem tendsto_alternating_choose_one_abel :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, (-(r : ℂ)) ^ σ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2 : ℂ)) := by
  have h := tendsto_alternating_choose_abel_pow (by decide : 1 ≤ 1)
  rw [← outerRationalSum_neg_one_eq_sin (by decide : 1 ≤ 1),
    show (1 - 1 : ℕ) = 0 by decide, outerRationalSum_neg_one_one] at h
  refine h.congr fun r ↦ tsum_congr fun σ ↦ by simp

/-- Explicit `N = 2` alternating polynomial radial Abel limit at `t = π`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ (2 + 2 σ) = 1 / 2`. -/
theorem tendsto_alternating_choose_two_abel :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, (-(r : ℂ)) ^ σ * (2 + 2 * (σ : ℂ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2 : ℂ)) := by
  have h := tendsto_alternating_choose_abel_pow (by decide : 1 ≤ 2)
  rw [← outerRationalSum_neg_one_eq_sin (by decide : 1 ≤ 2),
    show (2 - 1 : ℕ) = 1 by decide, outerRationalSum_neg_one_two] at h
  refine h.congr fun r ↦ tsum_congr fun σ ↦ ?_
  rw [Nat.choose_one_right]
  push_cast
  ring

/-- Explicit `N = 3` alternating polynomial radial Abel limit at `t = π`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ (1 / 2) (2 + 2 σ) (3 + 2 σ) = 1 / 4`. -/
theorem tendsto_alternating_choose_three_abel :
    Filter.Tendsto
      (fun r : ℝ ↦
        ∑' σ : ℕ, (-(r : ℂ)) ^ σ * ((1 / 2 : ℂ) * (2 + 2 * (σ : ℂ)) * (3 + 2 * (σ : ℂ))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 4 : ℂ)) := by
  have h := tendsto_alternating_choose_abel_pow (by decide : 1 ≤ 3)
  rw [← outerRationalSum_neg_one_eq_sin (by decide : 1 ≤ 3),
    show (3 - 1 : ℕ) = 2 by decide, outerRationalSum_neg_one_three] at h
  refine h.congr fun r ↦ tsum_congr fun σ ↦ ?_
  have hnat : 2 * (3 + 2 * σ).choose 2 = (3 + 2 * σ) * (2 + 2 * σ) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (3 + 2 * σ) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.factorial_two, mul_one] at hdesc
    rw [show 3 + 2 * σ - 1 = 2 + 2 * σ by omega] at hdesc; linarith
  have hcast :
      (2 : ℂ) * (((3 + 2 * σ).choose 2 : ℕ) : ℂ) = (3 + 2 * (σ : ℂ)) * (2 + 2 * (σ : ℂ)) := by
    exact_mod_cast hnat
  have hch :
      (((3 + 2 * σ).choose 2 : ℕ) : ℂ) =
        (1 / 2 : ℂ) * (2 + 2 * (σ : ℂ)) * (3 + 2 * (σ : ℂ)) := by
    linear_combination (1 / 2 : ℂ) * hcast
  rw [hch]

/-- Explicit `N = 4` alternating polynomial radial Abel limit at `t = π`:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ (1 / 6) (2 + 2 σ) (3 + 2 σ) (4 + 2 σ) = 0`. -/
theorem tendsto_alternating_choose_four_abel :
    Filter.Tendsto
      (fun r : ℝ ↦
        ∑' σ : ℕ,
          (-(r : ℂ)) ^ σ *
            ((1 / 6 : ℂ) * (2 + 2 * (σ : ℂ)) * (3 + 2 * (σ : ℂ)) * (4 + 2 * (σ : ℂ))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h := tendsto_alternating_choose_abel_pow (by decide : 1 ≤ 4)
  rw [← outerRationalSum_neg_one_eq_sin (by decide : 1 ≤ 4),
    show (4 - 1 : ℕ) = 3 by decide, outerRationalSum_neg_one_four] at h
  refine h.congr fun r ↦ tsum_congr fun σ ↦ ?_
  have hnat : 6 * (4 + 2 * σ).choose 3 = (4 + 2 * σ) * (3 + 2 * σ) * (2 + 2 * σ) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (4 + 2 * σ) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdesc
    rw [show Nat.factorial 3 = 6 by decide, show 4 + 2 * σ - 1 = 3 + 2 * σ by omega,
      show 4 + 2 * σ - 2 = 2 + 2 * σ by omega] at hdesc; linarith
  have hcast :
      (6 : ℂ) * (((4 + 2 * σ).choose 3 : ℕ) : ℂ) =
        (4 + 2 * (σ : ℂ)) * (3 + 2 * (σ : ℂ)) * (2 + 2 * (σ : ℂ)) := by
    exact_mod_cast hnat
  have hch :
      (((4 + 2 * σ).choose 3 : ℕ) : ℂ) =
        (1 / 6 : ℂ) * (2 + 2 * (σ : ℂ)) * (3 + 2 * (σ : ℂ)) * (4 + 2 * (σ : ℂ)) := by
    linear_combination (1 / 6 : ℂ) * hcast
  rw [hch]

private lemma neg_one_norm : ‖(-1 : ℂ)‖ = 1 := by norm_num

private lemma one_sub_neg_one_ne_zero : (1 : ℂ) - (-1) ≠ 0 := by norm_num

/-- Radial Abel limit for Euler's alternating geometric series:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ σ^0 = 1 / 2`. -/
theorem euler_neg_one_pow_zero :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, (-(r : ℂ)) ^ σ * (σ : ℂ) ^ 0)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2 : ℂ)) := by
  have h := tendsto_euler_zero neg_one_norm one_sub_neg_one_ne_zero
  rw [(by norm_num : (1 : ℂ) / (1 - (-1)) = 1 / 2)] at h
  exact h.congr fun r ↦ tsum_congr fun σ ↦ by ring

/-- Radial Abel limit for Euler's alternating first-power series:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ σ^1 = -1 / 4`. -/
theorem euler_neg_one_pow_one :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, (-(r : ℂ)) ^ σ * (σ : ℂ) ^ 1)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-(1 / 4 : ℂ))) := by
  have h := tendsto_euler_one neg_one_norm one_sub_neg_one_ne_zero
  rw [(by norm_num : (-1 : ℂ) / (1 - (-1)) ^ 2 = -(1 / 4 : ℂ))] at h
  exact h.congr fun r ↦ tsum_congr fun σ ↦ by ring

/-- Radial Abel limit for Euler's alternating second-power series:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ σ^2 = 0`. -/
theorem euler_neg_one_pow_two :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, (-(r : ℂ)) ^ σ * (σ : ℂ) ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h := tendsto_euler_two neg_one_norm one_sub_neg_one_ne_zero
  rw [(by norm_num : (-1 : ℂ) * (1 + (-1)) / (1 - (-1)) ^ 3 = 0)] at h
  exact h.congr fun r ↦ tsum_congr fun σ ↦ by ring

/-- Radial Abel limit for Euler's alternating third-power series:
`lim_{r → 1⁻} ∑_{σ=0}^∞ (-r)^σ σ^3 = 1 / 8`. -/
theorem euler_neg_one_pow_three :
    Filter.Tendsto (fun r : ℝ ↦ ∑' σ : ℕ, (-(r : ℂ)) ^ σ * (σ : ℂ) ^ 3)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 8 : ℂ)) := by
  have h := tendsto_euler_three neg_one_norm one_sub_neg_one_ne_zero
  rw [(by norm_num : (-1 : ℂ) * (1 + 4 * (-1) + (-1) ^ 2) / (1 - (-1)) ^ 4 = 1 / 8)] at h
  exact h.congr fun r ↦ tsum_congr fun σ ↦ by ring

end Papers.arxiv_2605_03200
