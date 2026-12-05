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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2605_03200.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Main Summation Series and Analytic Continuation Formulas

This module proves the core complex power-series summation identities for scaled higher-order
derivatives of Chebyshev polynomials of the second kind on `{|z| < 1}` and `{|z| > 1}`, their
closed-form square-root representations in terms of `Polynomial.Chebyshev.U`, the small-index
examples (`N = 1, 2, 3, 4`), uniqueness of the rational analytic continuations on `ℂ \ {1}`,
and the unit-circle evaluations at `z = exp (I * t)`.

## Main declarations

- `hasSum_coeffA_mul_pow`, `tsum_coeffA_mul_pow`: generating series for `coeffA N σ j`.
- `hasSum_pow_mul_chebyshevUDerivScaled`, `hasSum_inv_pow_mul_chebyshevUDerivScaled` (and
  `tsum` corollaries): inner (`|z| < 1`) and outer (`|z| > 1`) rational series expansions.
- `innerRationalSum_eq_of_sq`, `outerRationalSum_eq_of_sq`, `innerRationalSum_eq_cpow`,
  `outerRationalSum_eq_cpow`: algebraic and principal-branch `cpow` Chebyshev representations.
- `hasSum_pow_mul_chebyshevUDerivScaled_eq_chebyshevU`,
  `hasSum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU` (and `tsum` corollaries): main
  closed-form summation theorems on `{|z| < 1}` and `{|z| > 1}`.
- `chebyshevUDerivScaled_one_eq`..`_four_eq`, `innerRationalSum_one`..`_four`,
  `outerRationalSum_one`..`_four`, and explicit inner/outer `HasSum` tables for `N = 1, 2, 3, 4`.
- `analyticOnNhd_innerRationalSum`, `analyticOnNhd_outerRationalSum`,
  `eqOn_innerRationalSum_of_analyticOnNhd`, `eqOn_outerRationalSum_of_analyticOnNhd`: holomorphy
  and uniqueness of the analytic continuations on `ℂ \ {1}`.
- `innerRationalSum_exp_I_mul`, `outerRationalSum_exp_I_mul` (and positive-sine `Real.sqrt`
  specializations): unit-circle boundary evaluations at `z = exp (I * t)`.

## Source correspondence

- `main.tex` (arXiv:2605.03200): Section 3 (`\label{lem2}`,
  repaired `\label{eq11}`, Section 3.1 examples and Tables 1–2, and `\label{cor4}`).

## Formalization Notes

Equation (11) (`\label{eq11}`, `main.tex:281`) prints the radicand `z / (1 - z)` instead of
`z / (z - 1)`. This module proves the repaired formula with radicand `z / (z - 1)`; see
`README.md#formalization-notes` and `Papers/arxiv_2605_03200/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2605_03200

open Polynomial Polynomial.Chebyshev Finset

private lemma ne_one_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : z ≠ 1 := by
  rintro rfl
  simp at hz

private lemma ne_zero_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) : z ≠ 0 := by
  rintro rfl
  norm_num at hz

private lemma ne_one_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) : z ≠ 1 := by
  rintro rfl
  simp at hz

/-! ### Generating series for `coeffA` -/

/-- For `N ≥ 1`, `0 ≤ j ≤ ⌊(N - 1) / 2⌋`, and `‖z‖ < 1`, the power series of `coeffA N σ j`
converges to `C(N - 1 - j, j) * 2^(N - 1 - 2j) / (1 - z)^(N - j)`. -/
theorem hasSum_coeffA_mul_pow {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ (N - 1) / 2) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun σ : ℕ ↦ (coeffA N σ j : ℂ) * z ^ σ)
      (((N - 1 - j).choose j : ℂ) * (2 : ℂ) ^ (N - 1 - 2 * j) / (1 - z) ^ (N - j)) := by
  have hj2 : 2 * j ≤ N - 1 := by omega
  have hbase :=
    (hasSum_choose_mul_geometric_of_norm_lt_one (N - 1 - j) hz).mul_left
      (((N - 1 - j).choose j : ℂ) * (2 : ℂ) ^ (N - 1 - 2 * j))
  rw [show N - 1 - j + 1 = N - j by omega] at hbase
  convert hbase using 1
  · funext σ
    rw [coeffA_eq_choose_mul hN hj2 σ,
      show (N - 1 - j + σ).choose σ = (σ + (N - 1 - j)).choose (N - 1 - j) by
        rw [Nat.add_comm (N - 1 - j) σ, Nat.choose_symm_add]]
    push_cast
    ring
  · ring

/-- Closed-form `tsum` evaluation of the generating series of `coeffA N σ j` for `‖z‖ < 1`. -/
theorem tsum_coeffA_mul_pow {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ (N - 1) / 2) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (∑' σ : ℕ, (coeffA N σ j : ℂ) * z ^ σ) =
      ((N - 1 - j).choose j : ℂ) * (2 : ℂ) ^ (N - 1 - 2 * j) / (1 - z) ^ (N - j) :=
  (hasSum_coeffA_mul_pow hN hj hz).tsum_eq

/-! ### Inner and outer rational series expansions -/

/-- For `N ≥ 1` and `‖z‖ < 1`, the inner series
`∑' σ, z ^ σ * chebyshevUDerivScaled N σ z` converges to `innerRationalSum N z`. -/
theorem hasSum_pow_mul_chebyshevUDerivScaled {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun σ : ℕ ↦ z ^ σ * chebyshevUDerivScaled N σ z) (innerRationalSum N z) := by
  have hterm :
      ∀ j ∈ Finset.range ((N - 1) / 2 + 1),
        HasSum
          (fun σ : ℕ ↦
            (-1 : ℂ) ^ j * z ^ (N - 1 - 2 * j) * ((coeffA N σ j : ℂ) * z ^ σ))
          ((-1 : ℂ) ^ j * z ^ (N - 1 - 2 * j) *
            (((N - 1 - j).choose j : ℂ) * (2 : ℂ) ^ (N - 1 - 2 * j) / (1 - z) ^ (N - j))) :=
    fun j hj ↦
      (hasSum_coeffA_mul_pow hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hz).mul_left
        ((-1 : ℂ) ^ j * z ^ (N - 1 - 2 * j))
  convert hasSum_sum hterm using 1
  · funext σ
    rw [chebyshevUDerivScaled_eq_sum_coeffA hN σ z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [innerRationalSum_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring

/-- Closed-form `tsum` evaluation of the inner series on `{‖z‖ < 1}`. -/
theorem tsum_pow_mul_chebyshevUDerivScaled {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' σ : ℕ, z ^ σ * chebyshevUDerivScaled N σ z) = innerRationalSum N z :=
  (hasSum_pow_mul_chebyshevUDerivScaled hN hz).tsum_eq

/-- For `N ≥ 1` and `1 < ‖z‖`, the outer series
`∑' σ, z⁻¹ ^ σ * chebyshevUDerivScaled N σ z` converges to `outerRationalSum N z`. -/
theorem hasSum_inv_pow_mul_chebyshevUDerivScaled {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun σ : ℕ ↦ z⁻¹ ^ σ * chebyshevUDerivScaled N σ z) (outerRationalSum N z) := by
  have hz0 : z ≠ 0 := ne_zero_of_one_lt_norm hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_one_lt_norm hz)
  have hinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hterm :
      ∀ j ∈ Finset.range ((N - 1) / 2 + 1),
        HasSum
          (fun σ : ℕ ↦
            (-1 : ℂ) ^ j * z ^ (N - 1 - 2 * j) * ((coeffA N σ j : ℂ) * z⁻¹ ^ σ))
          ((-1 : ℂ) ^ j * z ^ (N - 1 - 2 * j) *
            (((N - 1 - j).choose j : ℂ) * (2 : ℂ) ^ (N - 1 - 2 * j) /
              (1 - z⁻¹) ^ (N - j))) :=
    fun j hj ↦
      (hasSum_coeffA_mul_pow hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hinv).mul_left
        ((-1 : ℂ) ^ j * z ^ (N - 1 - 2 * j))
  convert hasSum_sum hterm using 1
  · funext σ
    rw [chebyshevUDerivScaled_eq_sum_coeffA hN σ z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [outerRationalSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ (N - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : 1 - z⁻¹ = (z - 1) / z := by field_simp [hz0]
    rw [hsub, div_pow, ← show (N - 1 - 2 * j) + (N - j) = 2 * N - 1 - 3 * j by omega, pow_add]
    have hzpow : z ^ (N - j) ≠ 0 := pow_ne_zero _ hz0
    have hz1pow : (z - 1) ^ (N - j) ≠ 0 := pow_ne_zero _ hz1
    field_simp [hzpow, hz1pow]

/-- Closed-form `tsum` evaluation of the outer series on `{1 < ‖z‖}`. -/
theorem tsum_inv_pow_mul_chebyshevUDerivScaled {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 1 < ‖z‖) :
    (∑' σ : ℕ, z⁻¹ ^ σ * chebyshevUDerivScaled N σ z) = outerRationalSum N z :=
  (hasSum_inv_pow_mul_chebyshevUDerivScaled hN hz).tsum_eq

/-! ### Square-root Chebyshev representations and main summation theorems -/

private lemma cpow_half_ne_zero {u : ℂ} (hu : u ≠ 0) : u ^ ((1 : ℂ) / 2) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hu]
  exact Complex.exp_ne_zero _

private lemma cpow_half_sq {u : ℂ} (hu : u ≠ 0) : (u ^ ((1 : ℂ) / 2)) ^ 2 = u := by
  rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log u * (1 / 2)) = Complex.log u by push_cast; ring,
    Complex.exp_log hu]

private lemma cpow_half_pow_succ {u : ℂ} (hu : u ≠ 0) (N : ℕ) :
    (u ^ ((1 : ℂ) / 2)) ^ (N + 1) = u ^ (((N : ℂ) + 1) / 2) := by
  rw [Complex.cpow_def_of_ne_zero hu, Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma cpow_half_pow_succ_inv {u : ℂ} (hu : u ≠ 0) (N : ℕ) :
    ((u ^ ((1 : ℂ) / 2)) ^ (N + 1))⁻¹ = u ^ (-(((N : ℂ) + 1) / 2)) := by
  rw [cpow_half_pow_succ hu N, Complex.cpow_def_of_ne_zero hu, Complex.cpow_def_of_ne_zero hu,
    ← Complex.exp_neg]
  congr 1; ring

/-- Algebraic Chebyshev representation of `innerRationalSum`: for any `N ≥ 1` and any nonzero
complex square root `w` of `1 - z`,
`innerRationalSum N z = (w ^ (N + 1))⁻¹ * (U ℂ (N - 1)).eval (z / w)`. -/
theorem innerRationalSum_eq_of_sq {N : ℕ} (hN : 1 ≤ N) {z w : ℂ} (hw : w ^ 2 = 1 - z)
    (hw0 : w ≠ 0) :
    innerRationalSum N z =
      (w ^ (N + 1))⁻¹ * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (z / w) := by
  rw [innerRationalSum_def, show ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) by omega,
    chebyshevU_eq_sum ℂ (N - 1), ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ (N - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : (N + 1) + (N - 1 - 2 * j) = 2 * (N - j) := by omega
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  rw [show 2 * (z / w) = (2 * z) / w by ring, div_pow, ← hw, ← pow_mul, ← hexp, pow_add]
  have hw1 : w ^ (N + 1) ≠ 0 := pow_ne_zero _ hw0
  have hw2 : w ^ (N - 1 - 2 * j) ≠ 0 := pow_ne_zero _ hw0
  field_simp [hw1, hw2]

/-- Algebraic Chebyshev representation of `outerRationalSum`: for any `N ≥ 1`, `z ≠ 1`, and any
complex square root `v` of `z / (z - 1)`,
`outerRationalSum N z = v ^ (N + 1) * (U ℂ (N - 1)).eval (z * v)`. -/
theorem outerRationalSum_eq_of_sq {N : ℕ} (hN : 1 ≤ N) {z v : ℂ} (hv : v ^ 2 = z / (z - 1))
    (hz1 : z ≠ 1) :
    outerRationalSum N z =
      v ^ (N + 1) * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (z * v) := by
  rw [outerRationalSum_def, show ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) by omega,
    chebyshevU_eq_sum ℂ (N - 1), ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ (N - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp1 : (N + 1) + (N - 1 - 2 * j) = 2 * (N - j) := by omega
  have hexp2 : (N - 1 - 2 * j) + (N - j) = 2 * N - 1 - 3 * j := by omega
  have hden : (z - 1) ^ (N - j) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz1)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  rw [show (2 * (z * v)) ^ (N - 1 - 2 * j) =
      (2 : ℂ) ^ (N - 1 - 2 * j) * z ^ (N - 1 - 2 * j) * v ^ (N - 1 - 2 * j) by
      rw [mul_pow, mul_pow]; ring]
  have hvpow : (z - 1) ^ (N - j) * (v ^ (N + 1) * v ^ (N - 1 - 2 * j)) = z ^ (N - j) := by
    rw [← pow_add, hexp1, pow_mul, hv, div_pow, mul_div_cancel₀ _ hden]
  rw [← hexp2, pow_add]
  field_simp [hden]
  linear_combination -(((N - 1 - j).choose j : ℂ) * z ^ (N - 1 - 2 * j)) * hvpow

/-- Principal-branch complex power representation of `innerRationalSum N z` for all `z ≠ 1`. -/
theorem innerRationalSum_eq_cpow {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ≠ 1) :
    innerRationalSum N z =
      (1 - z) ^ (-((N + 1 : ℂ) / 2)) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (z / (1 - z) ^ ((1 : ℂ) / 2)) := by
  have hu : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [innerRationalSum_eq_of_sq hN (cpow_half_sq hu) (cpow_half_ne_zero hu),
    cpow_half_pow_succ_inv hu N]

/-- Principal-branch complex power representation of `outerRationalSum N z` for all `z ≠ 0` and
`z ≠ 1`. -/
theorem outerRationalSum_eq_cpow {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    outerRationalSum N z =
      (z / (z - 1)) ^ (((N : ℂ) + 1) / 2) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (z * (z / (z - 1)) ^ ((1 : ℂ) / 2)) := by
  have hu : z / (z - 1) ≠ 0 := div_ne_zero hz0 (sub_ne_zero.mpr hz1)
  rw [outerRationalSum_eq_of_sq hN (cpow_half_sq hu) hz1, cpow_half_pow_succ hu N]

/-- Closed-form Chebyshev evaluation of the inner series on `{‖z‖ < 1}`. -/
theorem hasSum_pow_mul_chebyshevUDerivScaled_eq_chebyshevU {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun σ : ℕ ↦ z ^ σ * chebyshevUDerivScaled N σ z)
      ((1 - z) ^ (-((N + 1 : ℂ) / 2)) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (z / (1 - z) ^ ((1 : ℂ) / 2))) := by
  rw [← innerRationalSum_eq_cpow hN (ne_one_of_norm_lt_one hz)]
  exact hasSum_pow_mul_chebyshevUDerivScaled hN hz

/-- Closed-form `tsum` Chebyshev evaluation of the inner series on `{‖z‖ < 1}`. -/
theorem tsum_pow_mul_chebyshevUDerivScaled_eq_chebyshevU {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (∑' σ : ℕ, z ^ σ * chebyshevUDerivScaled N σ z) =
      (1 - z) ^ (-((N + 1 : ℂ) / 2)) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (z / (1 - z) ^ ((1 : ℂ) / 2)) :=
  (hasSum_pow_mul_chebyshevUDerivScaled_eq_chebyshevU hN hz).tsum_eq

/-- Closed-form Chebyshev evaluation of the outer series on `{1 < ‖z‖}`. -/
theorem hasSum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : 1 < ‖z‖) :
    HasSum (fun σ : ℕ ↦ z⁻¹ ^ σ * chebyshevUDerivScaled N σ z)
      ((z / (z - 1)) ^ (((N : ℂ) + 1) / 2) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (z * (z / (z - 1)) ^ ((1 : ℂ) / 2))) := by
  rw [← outerRationalSum_eq_cpow hN (ne_zero_of_one_lt_norm hz) (ne_one_of_one_lt_norm hz)]
  exact hasSum_inv_pow_mul_chebyshevUDerivScaled hN hz

/-- Closed-form `tsum` Chebyshev evaluation of the outer series on `{1 < ‖z‖}`. -/
theorem tsum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : 1 < ‖z‖) :
    (∑' σ : ℕ, z⁻¹ ^ σ * chebyshevUDerivScaled N σ z) =
      (z / (z - 1)) ^ (((N : ℂ) + 1) / 2) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (z * (z / (z - 1)) ^ ((1 : ℂ) / 2)) :=
  (hasSum_inv_pow_mul_chebyshevUDerivScaled_eq_chebyshevU hN hz).tsum_eq

/-! ### Small-index evaluations and explicit inner/outer series tables -/

private lemma natCast_choose_add_two (s : ℕ) :
    (((s + 2).choose s : ℕ) : ℂ) = ((s : ℂ) + 1) * ((s : ℂ) + 2) / 2 := by
  have hnat : 2 * (s + 2).choose 2 = (s + 2) * (s + 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (s + 2) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.factorial_two,
      mul_one] at hdesc
    rw [show s + 2 - 1 = s + 1 by omega] at hdesc
    linarith
  have hcast : (2 : ℂ) * (((s + 2).choose 2 : ℕ) : ℂ) = ((s : ℂ) + 2) * ((s : ℂ) + 1) := by
    exact_mod_cast hnat
  rw [Nat.choose_symm_add]
  linear_combination (1 / 2 : ℂ) * hcast

private lemma natCast_choose_add_three (s : ℕ) :
    (((s + 3).choose s : ℕ) : ℂ) = ((s : ℂ) + 1) * ((s : ℂ) + 2) * ((s : ℂ) + 3) / 6 := by
  have hnat : 6 * (s + 3).choose 3 = (s + 3) * (s + 2) * (s + 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (s + 3) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdesc
    rw [show Nat.factorial 3 = 6 by decide, show s + 3 - 1 = s + 2 by omega,
      show s + 3 - 2 = s + 1 by omega] at hdesc
    linarith
  have hcast :
      (6 : ℂ) * (((s + 3).choose 3 : ℕ) : ℂ) =
        ((s : ℂ) + 3) * ((s : ℂ) + 2) * ((s : ℂ) + 1) := by
    exact_mod_cast hnat
  rw [Nat.choose_symm_add]
  linear_combination (1 / 6 : ℂ) * hcast

/-- Explicit evaluation of `chebyshevUDerivScaled 1 s z`: identically `1`. -/
theorem chebyshevUDerivScaled_one_eq (s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled 1 s z = 1 := by
  rw [chebyshevUDerivScaled_eq_sum_coeffA (by decide : 1 ≤ 1) s z]
  simp [coeffA_def]

/-- Explicit evaluation of `chebyshevUDerivScaled 2 s z`: equals `2 * z * (s + 1)`. -/
theorem chebyshevUDerivScaled_two_eq (s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled 2 s z = 2 * z * ((s : ℂ) + 1) := by
  rw [chebyshevUDerivScaled_eq_sum_coeffA (by decide : 1 ≤ 2) s z]
  simp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_one, pow_zero, one_mul,
    Nat.mul_zero, Nat.sub_zero, pow_one, coeffA_def, Nat.choose_zero_right]
  rw [show 1 + s = s + 1 by omega, Nat.choose_succ_self_right]
  push_cast; ring

/-- Explicit evaluation of `chebyshevUDerivScaled 3 s z`. -/
theorem chebyshevUDerivScaled_three_eq (s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled 3 s z = 2 * z ^ 2 * ((s : ℂ) + 1) * ((s : ℂ) + 2) - ((s : ℂ) + 1) := by
  rw [chebyshevUDerivScaled_eq_sum_coeffA (by decide : 1 ≤ 3) s z,
    show (3 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceSub, coeffA_def, pow_zero, pow_one, one_mul, Nat.mul_zero, Nat.mul_one,
    Nat.sub_zero, Nat.choose_zero_right]
  rw [show 2 + s - 1 = s + 1 by omega, show 2 + s - 2 = s by omega, show 2 + s = s + 2 by omega]
  simp only [Nat.choose_self, Nat.choose_one_right, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    natCast_choose_add_two]
  push_cast; ring

/-- Explicit evaluation of `chebyshevUDerivScaled 4 s z`. -/
theorem chebyshevUDerivScaled_four_eq (s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled 4 s z =
      (4 / 3 : ℂ) * z ^ 3 * ((s : ℂ) + 1) * ((s : ℂ) + 2) * ((s : ℂ) + 3) -
        2 * z * ((s : ℂ) + 1) * ((s : ℂ) + 2) := by
  rw [chebyshevUDerivScaled_eq_sum_coeffA (by decide : 1 ≤ 4) s z,
    show (4 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceSub, coeffA_def, pow_zero, pow_one, one_mul, Nat.mul_zero, Nat.mul_one,
    Nat.sub_zero, Nat.choose_zero_right]
  rw [show 3 + s - 1 = s + 2 by omega, show 3 + s - 2 = s + 1 by omega,
    show 3 + s = s + 3 by omega]
  simp only [Nat.choose_one_right, Nat.choose_succ_self_right, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, natCast_choose_add_three]
  push_cast; ring

/-- Closed form of `innerRationalSum 1 z`. -/
theorem innerRationalSum_one (z : ℂ) : innerRationalSum 1 z = 1 / (1 - z) := by
  rw [innerRationalSum_def]; simp

/-- Closed form of `innerRationalSum 2 z`. -/
theorem innerRationalSum_two (z : ℂ) : innerRationalSum 2 z = 2 * z / (1 - z) ^ 2 := by
  rw [innerRationalSum_def]; simp

/-- Closed form of `innerRationalSum 3 z` for `z ≠ 1`. -/
theorem innerRationalSum_three {z : ℂ} (hz : z ≠ 1) :
    innerRationalSum 3 z = (4 * z ^ 2 + z - 1) / (1 - z) ^ 3 := by
  rw [innerRationalSum_def, show (3 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  norm_num; field_simp [h1]; ring

/-- Closed form of `innerRationalSum 4 z` for `z ≠ 1`. -/
theorem innerRationalSum_four {z : ℂ} (hz : z ≠ 1) :
    innerRationalSum 4 z = 4 * z * (2 * z ^ 2 + z - 1) / (1 - z) ^ 4 := by
  rw [innerRationalSum_def, show (4 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  norm_num; field_simp [h1]; ring

/-- Geometric series evaluation obtained at `N = 1` on `{‖z‖ < 1}`. -/
theorem hasSum_pow_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun σ : ℕ ↦ z ^ σ) (1 / (1 - z)) := by
  simpa [chebyshevUDerivScaled_one_eq, innerRationalSum_one] using
    hasSum_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 1) hz

/-- Arithmetic-geometric series evaluation obtained at `N = 2` on `{‖z‖ < 1}`. -/
theorem hasSum_pow_mul_add_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun σ : ℕ ↦ z ^ σ * ((σ : ℂ) + 1)) (1 / (1 - z) ^ 2) := by
  convert (hasSum_coeffA_mul_pow (N := 2) (j := 0) (by decide) (by decide) hz).mul_left
    ((2 : ℂ)⁻¹) using 1
  · funext σ
    rw [coeffA_def]
    simp only [Nat.reduceSub, Nat.sub_zero, Nat.mul_zero, Nat.choose_zero_right, one_mul,
      Nat.add_comm 1 σ, Nat.choose_succ_self_right, pow_one]
    push_cast; ring
  · norm_num; ring

/-- Explicit inner series evaluation at `N = 3` on `{‖z‖ < 1}`. -/
theorem hasSum_pow_chebyshevUDerivScaled_three {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun σ : ℕ ↦ z ^ σ * (2 * z ^ 2 * ((σ : ℂ) + 1) * ((σ : ℂ) + 2) - ((σ : ℂ) + 1)))
      ((4 * z ^ 2 + z - 1) / (1 - z) ^ 3) := by
  simpa [chebyshevUDerivScaled_three_eq, innerRationalSum_three (ne_one_of_norm_lt_one hz)] using
    hasSum_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 3) hz

/-- Explicit inner series evaluation at `N = 4` on `{‖z‖ < 1}`. -/
theorem hasSum_pow_chebyshevUDerivScaled_four {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun σ : ℕ ↦
        z ^ σ * ((4 / 3 : ℂ) * z ^ 3 * ((σ : ℂ) + 1) * ((σ : ℂ) + 2) * ((σ : ℂ) + 3) -
          2 * z * ((σ : ℂ) + 1) * ((σ : ℂ) + 2)))
      (4 * z * (2 * z ^ 2 + z - 1) / (1 - z) ^ 4) := by
  simpa [chebyshevUDerivScaled_four_eq, innerRationalSum_four (ne_one_of_norm_lt_one hz)] using
    hasSum_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 4) hz

/-- Closed form of `outerRationalSum 1 z`. -/
theorem outerRationalSum_one (z : ℂ) : outerRationalSum 1 z = z / (z - 1) := by
  rw [outerRationalSum_def]; simp

/-- Closed form of `outerRationalSum 2 z`. -/
theorem outerRationalSum_two (z : ℂ) : outerRationalSum 2 z = 2 * z ^ 3 / (z - 1) ^ 2 := by
  rw [outerRationalSum_def]; simp

/-- Closed form of `outerRationalSum 3 z` for `z ≠ 1`. -/
theorem outerRationalSum_three {z : ℂ} (hz : z ≠ 1) :
    outerRationalSum 3 z = z ^ 2 * (4 * z ^ 3 - z + 1) / (z - 1) ^ 3 := by
  rw [outerRationalSum_def, show (3 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  norm_num; field_simp [h1]; ring

/-- Closed form of `outerRationalSum 4 z` for `z ≠ 1`. -/
theorem outerRationalSum_four {z : ℂ} (hz : z ≠ 1) :
    outerRationalSum 4 z = 4 * z ^ 4 * (2 * z ^ 3 - z + 1) / (z - 1) ^ 4 := by
  rw [outerRationalSum_def, show (4 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  norm_num; field_simp [h1]; ring

/-- Outer geometric series evaluation obtained at `N = 1` on `{1 < ‖z‖}`. -/
theorem hasSum_inv_pow_one {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun σ : ℕ ↦ z⁻¹ ^ σ) (z / (z - 1)) := by
  simpa [chebyshevUDerivScaled_one_eq, outerRationalSum_one] using
    hasSum_inv_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 1) hz

/-- Outer arithmetic-geometric series evaluation obtained at `N = 2` on `{1 < ‖z‖}`. -/
theorem hasSum_inv_pow_mul_add_one {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun σ : ℕ ↦ z⁻¹ ^ σ * ((σ : ℂ) + 1)) (z ^ 2 / (z - 1) ^ 2) := by
  have hz0 : z ≠ 0 := ne_zero_of_one_lt_norm hz
  have h := (hasSum_inv_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 2) hz).mul_left
    ((2 * z)⁻¹)
  rw [outerRationalSum_two] at h
  convert h using 1
  · funext σ; rw [chebyshevUDerivScaled_two_eq]; field_simp [hz0]
  · field_simp [hz0]

/-- Explicit outer series evaluation at `N = 3` on `{1 < ‖z‖}`. -/
theorem hasSum_inv_pow_chebyshevUDerivScaled_three {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun σ : ℕ ↦ z⁻¹ ^ σ * (2 * z ^ 2 * ((σ : ℂ) + 1) * ((σ : ℂ) + 2) - ((σ : ℂ) + 1)))
      (z ^ 2 * (4 * z ^ 3 - z + 1) / (z - 1) ^ 3) := by
  simpa [chebyshevUDerivScaled_three_eq, outerRationalSum_three (ne_one_of_one_lt_norm hz)] using
    hasSum_inv_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 3) hz

/-- Explicit outer series evaluation at `N = 4` on `{1 < ‖z‖}`. -/
theorem hasSum_inv_pow_chebyshevUDerivScaled_four {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum
      (fun σ : ℕ ↦
        z⁻¹ ^ σ * ((4 / 3 : ℂ) * z ^ 3 * ((σ : ℂ) + 1) * ((σ : ℂ) + 2) * ((σ : ℂ) + 3) -
          2 * z * ((σ : ℂ) + 1) * ((σ : ℂ) + 2)))
      (4 * z ^ 4 * (2 * z ^ 3 - z + 1) / (z - 1) ^ 4) := by
  simpa [chebyshevUDerivScaled_four_eq, outerRationalSum_four (ne_one_of_one_lt_norm hz)] using
    hasSum_inv_pow_mul_chebyshevUDerivScaled (by decide : 1 ≤ 4) hz

/-! ### Analytic continuation on `ℂ \ {1}` and unit-circle evaluations -/

/-- `innerRationalSum N` is complex-analytic on `ℂ \ {1}`. -/
theorem analyticOnNhd_innerRationalSum (N : ℕ) :
    AnalyticOnNhd ℂ (innerRationalSum N) {z : ℂ | z ≠ 1} := by
  rw [show innerRationalSum N = ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
      fun z : ℂ ↦ (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
        (2 * z) ^ (N - 1 - 2 * j) / (1 - z) ^ (N - j) by
      funext z; rw [innerRationalSum_def, Finset.sum_apply]]
  refine Finset.analyticOnNhd_sum _ fun j _ ↦ ?_
  refine ((analyticOnNhd_const.mul analyticOnNhd_const).mul
      ((analyticOnNhd_const.mul analyticOnNhd_id).pow _)).div
      ((analyticOnNhd_const.sub analyticOnNhd_id).pow _) fun z hz ↦ ?_
  exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hz))

/-- `outerRationalSum N` is complex-analytic on `ℂ \ {1}`. -/
theorem analyticOnNhd_outerRationalSum (N : ℕ) :
    AnalyticOnNhd ℂ (outerRationalSum N) {z : ℂ | z ≠ 1} := by
  rw [show outerRationalSum N = ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
      fun z : ℂ ↦ (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) * (2 : ℂ) ^ (N - 1 - 2 * j) *
        z ^ (2 * N - 1 - 3 * j) / (z - 1) ^ (N - j) by
      funext z; rw [outerRationalSum_def, Finset.sum_apply]]
  refine Finset.analyticOnNhd_sum _ fun j _ ↦ ?_
  refine (((analyticOnNhd_const.mul analyticOnNhd_const).mul analyticOnNhd_const).mul
      (analyticOnNhd_id.pow _)).div
      ((analyticOnNhd_id.sub analyticOnNhd_const).pow _) fun z hz ↦ ?_
  exact pow_ne_zero _ (sub_ne_zero.mpr hz)

private lemma isPreconnected_compl_one : IsPreconnected {z : ℂ | z ≠ (1 : ℂ)} := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected

/-- Uniqueness of analytic continuation on `ℂ \ {1}` for the inner series: any holomorphic
function on `ℂ \ {1}` agreeing with `∑' σ, z ^ σ * chebyshevUDerivScaled N σ z` on `{‖z‖ < 1}`
coincides with `innerRationalSum N` everywhere on `ℂ \ {1}`. -/
theorem eqOn_innerRationalSum_of_analyticOnNhd {N : ℕ} (hN : 1 ≤ N) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | z ≠ 1})
    (hagree : ∀ z : ℂ, ‖z‖ < 1 → f z = ∑' σ : ℕ, z ^ σ * chebyshevUDerivScaled N σ z) :
    Set.EqOn f (innerRationalSum N) {z : ℂ | z ≠ 1} := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_innerRationalSum N)
    isPreconnected_compl_one (z₀ := (0 : ℂ)) (by norm_num) ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun z hz ↦ ?_
  have hnorm : ‖z‖ < 1 := by simpa using hz
  rw [hagree z hnorm, tsum_pow_mul_chebyshevUDerivScaled hN hnorm]

/-- Uniqueness of analytic continuation on `ℂ \ {1}` for the outer series: any holomorphic
function on `ℂ \ {1}` agreeing with `∑' σ, z⁻¹ ^ σ * chebyshevUDerivScaled N σ z` on `{1 < ‖z‖}`
coincides with `outerRationalSum N` everywhere on `ℂ \ {1}`. -/
theorem eqOn_outerRationalSum_of_analyticOnNhd {N : ℕ} (hN : 1 ≤ N) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | z ≠ 1})
    (hagree : ∀ z : ℂ, 1 < ‖z‖ → f z = ∑' σ : ℕ, z⁻¹ ^ σ * chebyshevUDerivScaled N σ z) :
    Set.EqOn f (outerRationalSum N) {z : ℂ | z ≠ 1} := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_outerRationalSum N)
    isPreconnected_compl_one (z₀ := (2 : ℂ)) (by norm_num) ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (2 : ℂ) one_pos) fun z hz ↦ ?_
  have hdist : ‖z - (2 : ℂ)‖ < 1 := by simpa [dist_eq_norm] using hz
  have hnorm : 1 < ‖z‖ := by
    have htri : ‖(2 : ℂ)‖ - ‖z‖ ≤ ‖(2 : ℂ) - z‖ := norm_sub_norm_le (2 : ℂ) z
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, norm_sub_rev] at htri
    linarith
  rw [hagree z hnorm, tsum_inv_pow_mul_chebyshevUDerivScaled hN hnorm]

private lemma two_sin_half_mul_exp_eq_one_sub_exp (t : ℝ) :
    2 * (Real.sin (t / 2) : ℂ) * Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I) =
      1 - Complex.exp (Complex.I * t) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have hexp_split :
      Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I) =
        Complex.exp ((t / 2 : ℂ) * Complex.I) * (-Complex.I) := by
    rw [show ((t - Real.pi) / 2 : ℂ) * Complex.I =
        (t / 2 : ℂ) * Complex.I + (-(Real.pi / 2 * Complex.I)) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hexp_split]
  calc
    2 * ((Complex.exp (-(↑(t / 2) : ℂ) * Complex.I) - Complex.exp ((↑(t / 2) : ℂ) * Complex.I)) *
          Complex.I / 2) * (Complex.exp ((t / 2 : ℂ) * Complex.I) * (-Complex.I))
      = (Complex.exp (-(t / 2 : ℂ) * Complex.I) - Complex.exp ((t / 2 : ℂ) * Complex.I)) *
          Complex.exp ((t / 2 : ℂ) * Complex.I) * (Complex.I * (-Complex.I)) := by
        push_cast; ring
    _ = Complex.exp (-(t / 2 : ℂ) * Complex.I + (t / 2 : ℂ) * Complex.I) -
          Complex.exp ((t / 2 : ℂ) * Complex.I + (t / 2 : ℂ) * Complex.I) := by
        rw [hI, mul_one, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    _ = 1 - Complex.exp (Complex.I * t) := by
        rw [show -(t / 2 : ℂ) * Complex.I + (t / 2 : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
        congr 2; ring

private lemma ofReal_sqrt_two_sin_eq_cpow {t : ℝ} (ht : 0 < Real.sin (t / 2)) :
    (Real.sqrt (2 * Real.sin (t / 2)) : ℂ) = (2 * (Real.sin (t / 2) : ℂ)) ^ ((1 : ℂ) / 2) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by linarith)]
  push_cast; rfl

private lemma ofReal_rpow_two_sin_eq_cpow (N : ℕ) {t : ℝ} (ht : 0 < Real.sin (t / 2)) :
    (((2 * Real.sin (t / 2)) ^ (-(((N : ℝ) + 1) / 2)) : ℝ) : ℂ) =
      (2 * (Real.sin (t / 2) : ℂ)) ^ (-(((N : ℂ) + 1) / 2)) := by
  rw [Complex.ofReal_cpow (by linarith)]
  push_cast; rfl

/-- Evaluation of the inner analytic continuation `innerRationalSum N` on the punctured unit
circle `z = exp (I * t)` for every `t : ℝ` with `Real.sin (t / 2) ≠ 0`. -/
theorem innerRationalSum_exp_I_mul {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    innerRationalSum N (Complex.exp (Complex.I * t)) =
      (2 * (Real.sin (t / 2) : ℂ)) ^ (-(((N : ℂ) + 1) / 2)) *
        Complex.exp (-((t - Real.pi) * (N + 1) / 4 : ℂ) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          (Complex.exp (((3 * t + Real.pi) / 4 : ℂ) * Complex.I) /
            (2 * (Real.sin (t / 2) : ℂ)) ^ ((1 : ℂ) / 2)) := by
  set s : ℂ := 2 * (Real.sin (t / 2) : ℂ)
  have hs : s ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  set w : ℂ := s ^ ((1 : ℂ) / 2) * Complex.exp (((t - Real.pi) / 4 : ℂ) * Complex.I)
  have hw0 : w ≠ 0 := mul_ne_zero (cpow_half_ne_zero hs) (Complex.exp_ne_zero _)
  have hwsq : w ^ 2 = 1 - Complex.exp (Complex.I * t) := by
    dsimp [w]
    rw [mul_pow, cpow_half_sq hs, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (((t - Real.pi) / 4 : ℂ) * Complex.I) =
        ((t - Real.pi) / 2 : ℂ) * Complex.I by push_cast; ring]
    exact two_sin_half_mul_exp_eq_one_sub_exp t
  rw [innerRationalSum_eq_of_sq hN hwsq hw0]
  have hpre :
      (w ^ (N + 1))⁻¹ =
        s ^ (-(((N : ℂ) + 1) / 2)) *
          Complex.exp (-((t - Real.pi) * (N + 1) / 4 : ℂ) * Complex.I) := by
    dsimp [w]
    rw [mul_pow, mul_inv, cpow_half_pow_succ_inv hs N, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 2; push_cast; ring
  have harg :
      Complex.exp (Complex.I * t) / w =
        Complex.exp (((3 * t + Real.pi) / 4 : ℂ) * Complex.I) / s ^ ((1 : ℂ) / 2) := by
    dsimp [w]
    rw [mul_comm (s ^ ((1 : ℂ) / 2)), ← div_div, ← Complex.exp_sub]
    congr 2; ring
  rw [hpre, harg]

/-- Real square-root specialization of `innerRationalSum_exp_I_mul` for
`0 < Real.sin (t / 2)`. -/
theorem innerRationalSum_exp_I_mul_of_sin_pos {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : 0 < Real.sin (t / 2)) :
    innerRationalSum N (Complex.exp (Complex.I * t)) =
      (((2 * Real.sin (t / 2)) ^ (-(((N : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        Complex.exp (-((t - Real.pi) * (N + 1) / 4 : ℂ) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          (Complex.exp (((3 * t + Real.pi) / 4 : ℂ) * Complex.I) /
            (Real.sqrt (2 * Real.sin (t / 2)) : ℂ)) := by
  rw [innerRationalSum_exp_I_mul hN (ne_of_gt ht), ofReal_sqrt_two_sin_eq_cpow ht,
    ofReal_rpow_two_sin_eq_cpow N ht]

/-- Evaluation of the outer analytic continuation `outerRationalSum N` on the punctured unit
circle `z = exp (I * t)` for every `t : ℝ` with `Real.sin (t / 2) ≠ 0`. -/
theorem outerRationalSum_exp_I_mul {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    outerRationalSum N (Complex.exp (Complex.I * t)) =
      (2 * (Real.sin (t / 2) : ℂ)) ^ (-(((N : ℂ) + 1) / 2)) *
        Complex.exp (((t - Real.pi) * (N + 1) / 4 : ℂ) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          (Complex.exp (((5 * t - Real.pi) / 4 : ℂ) * Complex.I) /
            (2 * (Real.sin (t / 2) : ℂ)) ^ ((1 : ℂ) / 2)) := by
  set s : ℂ := 2 * (Real.sin (t / 2) : ℂ)
  have hs : s ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hsub : Complex.exp (Complex.I * t) - 1 =
      -(s * Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I)) := by
    linear_combination two_sin_half_mul_exp_eq_one_sub_exp t
  have hz1 : Complex.exp (Complex.I * t) ≠ 1 := by
    intro h
    have hzero : Complex.exp (Complex.I * t) - 1 = 0 := sub_eq_zero.mpr h
    rw [hsub] at hzero
    exact neg_ne_zero.mpr (mul_ne_zero hs (Complex.exp_ne_zero _)) hzero
  set v : ℂ := (s ^ ((1 : ℂ) / 2))⁻¹ * Complex.exp (((t - Real.pi) / 4 : ℂ) * Complex.I)
  have hvsq : v ^ 2 = Complex.exp (Complex.I * t) / (Complex.exp (Complex.I * t) - 1) := by
    rw [eq_div_iff (sub_ne_zero.mpr hz1)]
    dsimp [v]
    rw [mul_pow, inv_pow, cpow_half_sq hs, ← Complex.exp_nat_mul, hsub,
      show ((2 : ℕ) : ℂ) * (((t - Real.pi) / 4 : ℂ) * Complex.I) =
        ((t - Real.pi) / 2 : ℂ) * Complex.I by push_cast; ring]
    have hcancel :
        s⁻¹ * Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I) *
            -(s * Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I)) =
          -Complex.exp ((t - Real.pi : ℂ) * Complex.I) := by
      calc
        s⁻¹ * Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I) *
            -(s * Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I))
          = -(s⁻¹ * s) * (Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I) *
              Complex.exp (((t - Real.pi) / 2 : ℂ) * Complex.I)) := by ring
        _ = -Complex.exp ((t - Real.pi : ℂ) * Complex.I) := by
          rw [inv_mul_cancel₀ hs, neg_one_mul, ← Complex.exp_add]; congr 2; ring
    rw [hcancel, show ((t - Real.pi : ℂ) * Complex.I) =
        Complex.I * t + (-(Real.pi * Complex.I)) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [outerRationalSum_eq_of_sq hN hvsq hz1]
  have hpre :
      v ^ (N + 1) =
        s ^ (-(((N : ℂ) + 1) / 2)) *
          Complex.exp (((t - Real.pi) * (N + 1) / 4 : ℂ) * Complex.I) := by
    dsimp [v]
    rw [mul_pow, inv_pow, cpow_half_pow_succ_inv hs N, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have harg :
      Complex.exp (Complex.I * t) * v =
        Complex.exp (((5 * t - Real.pi) / 4 : ℂ) * Complex.I) / s ^ ((1 : ℂ) / 2) := by
    dsimp [v]
    rw [show Complex.exp (Complex.I * t) *
        ((s ^ ((1 : ℂ) / 2))⁻¹ * Complex.exp (((t - Real.pi) / 4 : ℂ) * Complex.I)) =
      (Complex.exp (Complex.I * t) * Complex.exp (((t - Real.pi) / 4 : ℂ) * Complex.I)) /
        s ^ ((1 : ℂ) / 2) by ring, ← Complex.exp_add]
    congr 2; ring
  rw [hpre, harg]

/-- Real square-root specialization of `outerRationalSum_exp_I_mul` for
`0 < Real.sin (t / 2)`. -/
theorem outerRationalSum_exp_I_mul_of_sin_pos {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : 0 < Real.sin (t / 2)) :
    outerRationalSum N (Complex.exp (Complex.I * t)) =
      (((2 * Real.sin (t / 2)) ^ (-(((N : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        Complex.exp (((t - Real.pi) * (N + 1) / 4 : ℂ) * Complex.I) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval
          (Complex.exp (((5 * t - Real.pi) / 4 : ℂ) * Complex.I) /
            (Real.sqrt (2 * Real.sin (t / 2)) : ℂ)) := by
  rw [outerRationalSum_exp_I_mul hN (ne_of_gt ht), ofReal_sqrt_two_sin_eq_cpow ht,
    ofReal_rpow_two_sin_eq_cpow N ht]

end Papers.arxiv_2605_03200
