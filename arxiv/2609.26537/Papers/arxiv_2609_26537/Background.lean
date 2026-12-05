module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Venturotti, Georgios Exarchakis,
   "Notes on Fourier-Bessel wavelets", arXiv:2609.26537 (v1), https://arxiv.org/abs/2609.26537.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Mathematical Background for Fourier-Bessel Wavelets

This module formalizes Section 2 (Mathematical Background) of *Notes on Fourier-Bessel wavelets*
(`arXiv:2609.26537v1`) by Marcel Venturotti and Georgios Exarchakis, under standard Lean axioms.

## Main declarations

* **Bessel functions of the first kind**:
  - `besselJ_ode`: Bessel's second-order differential equation for integer order `m : ℤ`.
  - `besselJ_hasSum_series`, `besselJ_natCast_hasSum_series`: power-series expansions of
    `Real.besselJ`.
  - `exists_besselJ_largeArg_asymptotic`: large-argument asymptotic cosine approximation with
    `O(x^{-3/2})` error bound for every integer order `m : ℤ`.
  - `besselJ_neg_order`: negative-order reflection `J_{-m}(x) = (-1)^m J_m(x)`.
* **Modified Bessel functions of the first kind**:
  - `besselI_eq_complex_besselJ`: relation `I_m(x) = (-i)^m J_m(ix)` for `m : ℤ`.
  - `besselI_hasSum_series`, `besselI_natCast_hasSum_series`: power-series expansions of
    `Real.besselI`.
  - `scaledBesselI`, `scaledBesselI_def`, `besselI_eq_exp_mul_scaledBesselI`: exponentially
    scaled modified Bessel function `I_m(x) * exp (-|x|)`.
* **Derivative identities for `Real.besselJ`**:
  - `besselJ_deriv_eq_half_sub`: `J_m'(x) = (J_{m - 1}(x) - J_{m + 1}(x)) / 2`.
  - `besselJ_deriv_eq_sub_div`: `J_m'(x) = J_{m - 1}(x) - (m / x) J_m(x)` for `x ≠ 0`.
  - `besselJ_deriv_eq_div_sub`: `J_m'(x) = (m / x) J_m(x) - J_{m + 1}(x)` for `x ≠ 0`.
* **Wavelet and Fourier-transform properties**:
  - `HasZeroMean`, `hasZeroMean_def`, `hasZeroMean_iff`: zero-mean condition on
    `EuclideanSpace ℝ (Fin d)`.
  - `fourierTransform1D`, `fourierTransform1D_def`, `fourierTransform1D_eq_fourier`,
    `plancherel_1d`, `fourierTransform1DLp`, `plancherel_1d_lp`, `parseval_1d_lp`,
    `plancherel_1d_toLp`, `parseval_1d`: one-dimensional angular-frequency Fourier transform and
    Plancherel's theorem on `L¹(ℝ) ∩ L²(ℝ)` and `Lp ℂ 2 volume`.
  - `fourierTransformD`, `fourierTransformD_def`, `fourierTransformD_eq_fourier`,
    `norm_fourierTransformD_le`, `eLpNorm_fourierTransformD_top_le`,
    `memLp_fourierTransformD_top`: `d`-dimensional angular-frequency Fourier transform and the
    `L¹`–`L^∞` bound.

## Source correspondence

From `fourer-bessel-wavelets.tex` (Section 2):
* `\label{eq:bessel}`: `besselJ_ode`.
* `\label{eq:bessel-series}`: `besselJ_hasSum_series`, `besselJ_natCast_hasSum_series`.
* `\label{eq:bessel_approx}`: `exists_besselJ_largeArg_asymptotic`.
* Line 229 reflection identity: `besselJ_neg_order`.
* `\label{eq:mod1}`: `besselI_eq_complex_besselJ`, `besselI_hasSum_series`,
  `besselI_natCast_hasSum_series`.
* Lines 254–257 scaled modified Bessel form: `scaledBesselI`, `scaledBesselI_def`,
  `besselI_eq_exp_mul_scaledBesselI`.
* `\label{lem:bessel-derivative}`:
  `besselJ_deriv_eq_half_sub`, `besselJ_deriv_eq_sub_div`, `besselJ_deriv_eq_div_sub`.
* `\label{def:zero-mean}`: `HasZeroMean`, `hasZeroMean_def`,
  `hasZeroMean_iff`.
* `\label{thm:plancherel}`:
  `fourierTransform1D`, `fourierTransform1D_def`, `fourierTransform1D_eq_fourier`,
  `plancherel_1d`, `fourierTransform1DLp`, `plancherel_1d_lp`, `parseval_1d_lp`,
  `plancherel_1d_toLp`, `parseval_1d`.
* `\label{prop:l1-linf}`: `fourierTransformD`, `fourierTransformD_def`,
  `fourierTransformD_eq_fourier`, `norm_fourierTransformD_le`, `eLpNorm_fourierTransformD_top_le`,
  `memLp_fourierTransformD_top`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace ENNReal FourierTransform InnerProductSpace Nat Real

namespace Papers.arxiv_2609_26537

/-! ### Bessel Functions of the First Kind -/

/-- **Bessel's differential equation** for integer order `m`:
`x^2 J_m''(x) + x J_m'(x) + (x^2 - m^2) J_m(x) = 0`. -/
theorem besselJ_ode (m : ℤ) (x : ℝ) :
    x ^ 2 * deriv (deriv (Real.besselJ m)) x + x * deriv (Real.besselJ m) x +
      (x ^ 2 - (m : ℝ) ^ 2) * Real.besselJ m x = 0 :=
  Real.sq_mul_deriv_deriv_besselJ_int_add m x

/-- Power-series representation of `Real.besselJ ν x` for real order `ν` and `0 ≤ x`. -/
theorem besselJ_hasSum_series (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n ! : ℝ) * Real.Gamma (n + ν + 1)) *
      (x / 2) ^ (2 * n + ν)) (Real.besselJ ν x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · refine (Real.hasSum_besselJ ν 0).congr_fun fun n ↦ ?_
    have hexp : 2 * (n : ℝ) + ν = ((2 * n : ℕ) : ℝ) + ν := by push_cast; ring
    rw [hexp, mul_div_right_comm]
  · have hx2 : x / 2 ≠ 0 := (half_pos hx_pos).ne'
    rw [Real.besselJ_eq_rpow_mul]
    convert (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
      (-((x / 2) ^ 2))).mul_left ((x / 2) ^ ν) using 2 with n
    have hexp : 2 * (n : ℝ) + ν = ν + ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add_natCast hx2, neg_pow ((x / 2) ^ 2) n, pow_mul,
      show (n : ℝ) + ν + 1 = ν + 1 + n by ring]
    ring

/-- Power-series representation of `Real.besselJ m x` for natural order `m : ℕ` and all
`x : ℝ`. -/
theorem besselJ_natCast_hasSum_series (m : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n ! : ℝ) * ((n + m)! : ℝ)) *
      (x / 2) ^ (2 * n + m)) (Real.besselJ m x) := by
  refine (Real.hasSum_besselJ_natCast m x).congr_fun fun n ↦ ?_
  ring

private lemma hankelCosApprox_one_eq (ν x : ℝ) :
    Real.hankelCosApprox ν 1 x =
      √(2 / (π * x)) * Real.cos (x - ν * π / 2 - π / 4) -
        √(2 / (π * x)) * Real.sin (x - ν * π / 2 - π / 4) * Real.hankelCoeff ν 1 * x⁻¹ := by
  have hP : Real.hankelEvenPoly ν 1 x = 1 := by
    rw [Real.hankelEvenPoly_def, Finset.sum_range_one]
    simp
  have hQ : Real.hankelOddPoly ν 1 x = Real.hankelCoeff ν 1 * x⁻¹ := by
    rw [Real.hankelOddPoly_def, Finset.sum_range_one]
    simp
  rw [Real.hankelCosApprox_def, hP, hQ, Real.hankelPhase_def]
  ring

private lemma exists_besselJ_largeArg_asymptotic_of_gt {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |Real.besselJ ν x - √(2 / (π * x)) * Real.cos (x - ν * π / 2 - π / 4)| ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  refine ⟨C₁ + √(2 / π) * |Real.hankelCoeff ν 1|, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : |Real.besselJ ν x - Real.hankelCosApprox ν 1 x| ≤ C₁ * x ^ (-(3 / 2 : ℝ)) := by
    refine (hbd x hx).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h2 : |Real.hankelCosApprox ν 1 x -
      √(2 / (π * x)) * Real.cos (x - ν * π / 2 - π / 4)| ≤
      (√(2 / π) * |Real.hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) := by
    rw [hankelCosApprox_one_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (inv_nonneg.mpr hx0.le)]
    have hsqrt : √(2 / (π * x)) = √(2 / π) * x ^ (-(1 / 2 : ℝ)) := by
      rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_inv, Real.rpow_neg hx0.le, Real.sqrt_eq_rpow x]
    have hxpow : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]
      norm_num
    calc √(2 / (π * x)) * |Real.sin (x - ν * π / 2 - π / 4)| * |Real.hankelCoeff ν 1| * x⁻¹
        ≤ √(2 / (π * x)) * 1 * |Real.hankelCoeff ν 1| * x⁻¹ := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = (√(2 / π) * |Real.hankelCoeff ν 1|) * (x ^ (-(1 / 2 : ℝ)) * x⁻¹) := by
          rw [hsqrt]
          ring
      _ = (√(2 / π) * |Real.hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) := by rw [hxpow]
  calc |Real.besselJ ν x - √(2 / (π * x)) * Real.cos (x - ν * π / 2 - π / 4)|
      ≤ |Real.besselJ ν x - Real.hankelCosApprox ν 1 x| +
          |Real.hankelCosApprox ν 1 x - √(2 / (π * x)) * Real.cos (x - ν * π / 2 - π / 4)| :=
        abs_sub_le _ _ _
    _ ≤ C₁ * x ^ (-(3 / 2 : ℝ)) + (√(2 / π) * |Real.hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) :=
        add_le_add h1 h2
    _ = (C₁ + √(2 / π) * |Real.hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) := by ring

/-- **Large-argument asymptotic approximation** of `Real.besselJ m x` for any integer order `m`:
there exists `C ≥ 0` such that
`|J_m(x) - √(2 / (π x)) cos(x - m π / 2 - π / 4)| ≤ C x^{-3/2}` for all `x ≥ 1`. -/
theorem exists_besselJ_largeArg_asymptotic (m : ℤ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |Real.besselJ m x - √(2 / (π * x)) * Real.cos (x - (m : ℝ) * π / 2 - π / 4)| ≤
        C * x ^ (-(3 / 2 : ℝ)) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using exists_besselJ_largeArg_asymptotic_of_gt (ν := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · obtain ⟨C, hC, hbd⟩ := exists_besselJ_largeArg_asymptotic_of_gt (ν := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    have hcos : Real.cos (x - ((-(n : ℤ) : ℤ) : ℝ) * π / 2 - π / 4) =
        (-1 : ℝ) ^ n * Real.cos (x - (n : ℝ) * π / 2 - π / 4) := by
      have harg : x - ((-(n : ℤ) : ℤ) : ℝ) * π / 2 - π / 4 =
          (x - (n : ℝ) * π / 2 - π / 4) + (n : ℕ) * π := by
        push_cast
        ring
      rw [harg, Real.cos_add_nat_mul_pi]
    have hJ : Real.besselJ ((-(n : ℤ) : ℤ) : ℝ) x = (-1 : ℝ) ^ n * Real.besselJ n x := by
      simpa using Real.besselJ_neg_int (n : ℤ) x
    rw [hJ, hcos]
    have hfact : (-1 : ℝ) ^ n * Real.besselJ n x -
        √(2 / (π * x)) * ((-1 : ℝ) ^ n * Real.cos (x - (n : ℝ) * π / 2 - π / 4)) =
        (-1 : ℝ) ^ n * (Real.besselJ n x -
          √(2 / (π * x)) * Real.cos (x - (n : ℝ) * π / 2 - π / 4)) := by
      ring
    rw [hfact, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hbd x hx

/-- Integer-order negative-index reflection formula `J_{-m}(x) = (-1)^m J_m(x)`. -/
theorem besselJ_neg_order (m : ℤ) (x : ℝ) :
    Real.besselJ (-m) x = (-1 : ℝ) ^ m * Real.besselJ m x := by
  simpa using Real.besselJ_neg_int m x

/-! ### Modified Bessel Functions of the First Kind -/

private lemma complex_besselI_eq_besselJ (m : ℤ) (z : ℂ) :
    Complex.besselI m z = (-Complex.I) ^ m * Complex.besselJ m (Complex.I * z) := by
  have hnat : ∀ n : ℕ,
      Complex.besselI n z = (-Complex.I) ^ n * Complex.besselJ n (Complex.I * z) := by
    intro n
    have hs := (Complex.hasSum_besselJ_natCast n (Complex.I * z)).mul_left ((-Complex.I) ^ n)
    refine (Complex.hasSum_besselI_natCast n z).unique (hs.congr_fun fun j ↦ ?_)
    have hI : (-Complex.I) ^ n * (-1 : ℂ) ^ j * Complex.I ^ (2 * j + n) = 1 := by
      calc (-Complex.I) ^ n * (-1 : ℂ) ^ j * Complex.I ^ (2 * j + n)
          = (-Complex.I) ^ n * (-1 : ℂ) ^ j * ((Complex.I ^ 2) ^ j * Complex.I ^ n) := by
              rw [pow_add, pow_mul]
        _ = ((-Complex.I) * Complex.I) ^ n * ((-1 : ℂ) * (-1 : ℂ)) ^ j := by
              rw [Complex.I_sq, mul_pow, mul_pow]
              ring
        _ = 1 := by simp
    symm
    calc (-Complex.I) ^ n *
            ((-1 : ℂ) ^ j * (Complex.I * z / 2) ^ (2 * j + n) /
              ((j.factorial : ℂ) * ((j + n).factorial : ℂ)))
        = ((-Complex.I) ^ n * (-1 : ℂ) ^ j * Complex.I ^ (2 * j + n)) *
            (z / 2) ^ (2 * j + n) / ((j.factorial : ℂ) * ((j + n).factorial : ℂ)) := by
            rw [show Complex.I * z / 2 = Complex.I * (z / 2) by ring, mul_pow]
            ring
      _ = (z / 2) ^ (2 * j + n) / ((j.factorial : ℂ) * ((j + n).factorial : ℂ)) := by
            rw [hI, one_mul]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · rw [Int.cast_neg, Complex.besselI_neg_int, Complex.besselJ_neg_int, Int.cast_natCast,
      zpow_neg, zpow_natCast, zpow_natCast]
    have hinv : (-Complex.I : ℂ)⁻¹ * (-1 : ℂ) = -Complex.I := by
      rw [inv_neg, Complex.inv_I]
      ring
    calc Complex.besselI n z
        = (-Complex.I) ^ n * Complex.besselJ n (Complex.I * z) := hnat n
      _ = ((-Complex.I : ℂ)⁻¹ * (-1 : ℂ)) ^ n * Complex.besselJ n (Complex.I * z) := by
          rw [hinv]
      _ = ((-Complex.I) ^ n)⁻¹ * ((-1 : ℂ) ^ n * Complex.besselJ n (Complex.I * z)) := by
          rw [mul_pow, inv_pow]
          ring

/-- Complex rotation relation `I_m(x) = (-i)^m J_m(ix)` for integer order `m`. -/
theorem besselI_eq_complex_besselJ (m : ℤ) (x : ℝ) :
    (Real.besselI m x : ℂ) = (-Complex.I) ^ m * Complex.besselJ m (Complex.I * x) := by
  rw [Real.ofReal_besselI_intCast m x]
  exact complex_besselI_eq_besselJ m (x : ℂ)

/-- Power-series representation of `Real.besselI ν x` for real order `ν` and `0 ≤ x`. -/
theorem besselI_hasSum_series (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ (x / 2) ^ (2 * (n : ℝ) + ν) / ((n ! : ℝ) * Real.Gamma (n + ν + 1)))
      (Real.besselI ν x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simpa using Real.hasSum_besselI ν 0
  · have hx2 : x / 2 ≠ 0 := (half_pos hx_pos).ne'
    rw [Real.besselI_eq_rpow_mul]
    convert (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
      ((x / 2) ^ 2)).mul_left ((x / 2) ^ ν) using 2 with n
    have hexp : 2 * (n : ℝ) + ν = ν + ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add_natCast hx2, pow_mul, show (n : ℝ) + ν + 1 = ν + 1 + n by ring]
    ring

/-- Power-series representation of `Real.besselI m x` for natural order `m : ℕ` and all
`x : ℝ`. -/
theorem besselI_natCast_hasSum_series (m : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (x / 2) ^ (2 * n + m) / ((n ! : ℝ) * ((n + m)! : ℝ)))
      (Real.besselI m x) := by
  simpa using Real.hasSum_besselI_natCast m x

/-- Exponentially scaled modified Bessel function of the first kind:
`scaledBesselI m x = Real.besselI m x * Real.exp (-|x|)`. -/
def scaledBesselI (m : ℤ) (x : ℝ) : ℝ :=
  Real.besselI m x * Real.exp (-|x|)

/-- Unfolding formula for `scaledBesselI`. -/
theorem scaledBesselI_def (m : ℤ) (x : ℝ) :
    scaledBesselI m x = Real.besselI m x * Real.exp (-|x|) := by rfl

/-- Evaluation formula for `scaledBesselI`. -/
@[simp, grind =]
theorem scaledBesselI_apply (m : ℤ) (x : ℝ) :
    scaledBesselI m x = Real.besselI m x * Real.exp (-|x|) := by rfl

/-- Recovery of `Real.besselI m x` from `scaledBesselI m x` for `0 ≤ x`:
`Real.besselI m x = Real.exp x * scaledBesselI m x`. -/
theorem besselI_eq_exp_mul_scaledBesselI (m : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    Real.besselI m x = Real.exp x * scaledBesselI m x := by
  rw [scaledBesselI_def, abs_of_nonneg hx]
  calc Real.besselI m x = Real.besselI m x * 1 := (mul_one _).symm
    _ = Real.besselI m x * Real.exp (x + -x) := by rw [add_neg_cancel, Real.exp_zero]
    _ = Real.besselI m x * (Real.exp x * Real.exp (-x)) := by rw [Real.exp_add]
    _ = Real.exp x * (Real.besselI m x * Real.exp (-x)) := by ring

/-! ### Derivative Identities for Bessel Functions -/

/-- Symmetric derivative identity for `Real.besselJ m`:
`J_m'(x) = (J_{m - 1}(x) - J_{m + 1}(x)) / 2`. -/
theorem besselJ_deriv_eq_half_sub (m : ℤ) (x : ℝ) :
    deriv (Real.besselJ m) x = (Real.besselJ (m - 1) x - Real.besselJ (m + 1) x) / 2 := by
  simpa [Int.cast_sub, Int.cast_add, Int.cast_one] using Real.deriv_besselJ_int_eq_sub_div m x

/-- Order-lowering derivative identity for `Real.besselJ m` at `x ≠ 0`:
`J_m'(x) = J_{m - 1}(x) - (m / x) J_m(x)`. -/
theorem besselJ_deriv_eq_sub_div (m : ℤ) {x : ℝ} (hx : x ≠ 0) :
    deriv (Real.besselJ m) x = Real.besselJ (m - 1) x - (m : ℝ) / x * Real.besselJ m x := by
  rw [besselJ_deriv_eq_half_sub]
  have hrec := Real.two_mul_self_mul_besselJ (m : ℝ) x
  field_simp [hx]
  linear_combination hrec

/-- Order-raising derivative identity for `Real.besselJ m` at `x ≠ 0`:
`J_m'(x) = (m / x) J_m(x) - J_{m + 1}(x)`. -/
theorem besselJ_deriv_eq_div_sub (m : ℤ) {x : ℝ} (hx : x ≠ 0) :
    deriv (Real.besselJ m) x = (m : ℝ) / x * Real.besselJ m x - Real.besselJ (m + 1) x := by
  simpa [Int.cast_add, Int.cast_one] using Real.deriv_besselJ_int m hx

/-! ### Wavelet Properties and Fourier Transforms -/

/-- Zero-mean condition on `EuclideanSpace ℝ (Fin d)`: `∫ x, ψ x = 0`. -/
def HasZeroMean {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∫ x : EuclideanSpace ℝ (Fin d), ψ x = 0

/-- Unfolding formula for `HasZeroMean`. -/
theorem hasZeroMean_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    HasZeroMean ψ ↔ ∫ x : EuclideanSpace ℝ (Fin d), ψ x = 0 :=
  Iff.rfl

/-- Characterization of `HasZeroMean`. -/
@[simp, grind =]
theorem hasZeroMean_iff {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    HasZeroMean ψ ↔ ∫ x : EuclideanSpace ℝ (Fin d), ψ x = 0 :=
  Iff.rfl

/-- One-dimensional angular-frequency Fourier transform:
`fourierTransform1D f ω = ∫ t : ℝ, f t * Complex.exp (-Complex.I * ω * t)`. -/
def fourierTransform1D (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, f t * Complex.exp (-Complex.I * ω * t)

/-- Unfolding formula for `fourierTransform1D`. -/
theorem fourierTransform1D_def (f : ℝ → ℂ) (ω : ℝ) :
    fourierTransform1D f ω = ∫ t : ℝ, f t * Complex.exp (-Complex.I * ω * t) := by rfl

/-- Bridge from `fourierTransform1D` to Mathlib's `𝓕` (`Real.fourier`):
`fourierTransform1D f ω = 𝓕 f ((2 * π)⁻¹ * ω)`. -/
theorem fourierTransform1D_eq_fourier (f : ℝ → ℂ) (ω : ℝ) :
    fourierTransform1D f ω = 𝓕 f ((2 * π)⁻¹ * ω) := by
  rw [fourierTransform1D_def, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hreal : -2 * π * ⟪t, (2 * π)⁻¹ * ω⟫_ℝ = -(ω * t) := by
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp [hpi]
  rw [hreal]
  push_cast
  ring

/-- Bridge from Mathlib's `𝓕` (`Real.fourier`) to `fourierTransform1D`:
`𝓕 f ξ = fourierTransform1D f (2 * π * ξ)`. -/
theorem fourier_eq_fourierTransform1D (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = fourierTransform1D f (2 * π * ξ) := by
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [fourierTransform1D_eq_fourier, inv_mul_cancel_left₀ hpi]

/-- **Plancherel's theorem** on `L¹(ℝ) ∩ L²(ℝ)` for `fourierTransform1D`:
`∫ t : ℝ, ‖f t‖ ^ 2 = (2 * π)⁻¹ * ∫ ω : ℝ, ‖fourierTransform1D f ω‖ ^ 2`. -/
theorem plancherel_1d {f : ℝ → ℂ}
    (hf₁ : MeasureTheory.Integrable f MeasureTheory.volume)
    (hf₂ : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
    ∫ t : ℝ, ‖f t‖ ^ 2 = (2 * π)⁻¹ * ∫ ω : ℝ, ‖fourierTransform1D f ω‖ ^ 2 := by
  have hnorm_sq_eq : ∀ u : Lp (α := ℝ) ℂ 2 volume, ‖u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 := by
    intro u
    have hre : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (u x)
  have hL : ∫ t : ℝ, ‖f t‖ ^ 2 = ‖hf₂.toLp f‖ ^ 2 := by
    rw [hnorm_sq_eq]
    exact integral_congr_ae (hf₂.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  have hR : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ‖𝓕 (hf₂.toLp f)‖ ^ 2 := by
    rw [hnorm_sq_eq]
    exact integral_congr_ae
      ((hf₁.coeFn_fourier_toLp hf₂).symm.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have h1 : ∫ t : ℝ, ‖f t‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    rw [hL, hR, Lp.norm_fourier_eq]
  have h2 : (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) =
      fun ξ : ℝ ↦ ‖fourierTransform1D f (2 * π * ξ)‖ ^ 2 := by
    ext ξ; rw [fourier_eq_fourierTransform1D]
  have hpi_pos : 0 < (2 * π : ℝ)⁻¹ := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
  rw [h1, h2, Measure.integral_comp_mul_left (fun ω : ℝ ↦ ‖fourierTransform1D f ω‖ ^ 2) (2 * π),
    smul_eq_mul, abs_of_pos hpi_pos]

private lemma eLpNorm_comp_mul_two_real {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume)
    {c : ℝ} (hc : c ≠ 0) :
    eLpNorm (fun ω : ℝ ↦ g (c * ω)) 2 (volume : Measure ℝ) =
      ENNReal.ofReal (|c|⁻¹ ^ (1 / 2 : ℝ)) * eLpNorm g 2 volume := by
  have hmeas_mul : Measurable (fun ω : ℝ ↦ c * ω) := measurable_const_mul c
  have hqmp : QuasiMeasurePreserving (fun ω : ℝ ↦ c * ω) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hcomp_meas : AEStronglyMeasurable (fun ω : ℝ ↦ g (c * ω)) volume :=
    hg.comp_quasiMeasurePreserving hqmp
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hcomp_meas,
    eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg, eLpNorm', eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ ω : ℝ, ‖g (c * ω)‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal |c|⁻¹ * ∫⁻ ξ : ℝ, ‖g ξ‖ₑ ^ (2 : ℝ) ∂volume := by
    have hmap : ∫⁻ ξ : ℝ, ‖g ξ‖ₑ ^ (2 : ℝ) ∂(Measure.map (fun ω : ℝ ↦ c * ω) volume) =
        ∫⁻ ω : ℝ, ‖g (c * ω)‖ₑ ^ (2 : ℝ) ∂volume := by
      refine lintegral_map' ?_ hmeas_mul.aemeasurable
      exact (hg.eNorm.pow_const (2 : ℝ)).mono_ac (by
        rw [show (fun ω : ℝ ↦ c * ω) = fun ω : ℝ ↦ c • ω from rfl,
          Measure.map_addHaar_smul volume hc]
        exact Measure.smul_absolutelyContinuous)
    rw [← hmap, show (fun ω : ℝ ↦ c * ω) = fun ω : ℝ ↦ c • ω from rfl,
      Measure.map_addHaar_smul volume hc, Module.finrank_self, pow_one,
      lintegral_smul_measure, smul_eq_mul, abs_inv]
  rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _)) (by positivity)]

private lemma memLp_comp_inv_two_pi {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun ω : ℝ ↦ g ((2 * π)⁻¹ * ω)) 2 (volume : Measure ℝ) := by
  have hc : (2 * π : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [memLp_iff, eLpNorm_comp_mul_two_real hg.aestronglyMeasurable hc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top

private def dilate1DLp :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_comp_inv_two_pi (Lp.memLp g)).toLp
        (fun ω : ℝ ↦ g ((2 * π)⁻¹ * ω))
      map_add' := fun f g ↦ by
        apply Lp.ext_iff.mpr
        have hc : (2 * π : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
        have hfg := hqmp.ae_eq_comp (Lp.coeFn_add f g)
        filter_upwards [((memLp_comp_inv_two_pi (Lp.memLp (f + g))).coeFn_toLp),
          Lp.coeFn_add ((memLp_comp_inv_two_pi (Lp.memLp f)).toLp _)
            ((memLp_comp_inv_two_pi (Lp.memLp g)).toLp _),
          ((memLp_comp_inv_two_pi (Lp.memLp f)).coeFn_toLp),
          ((memLp_comp_inv_two_pi (Lp.memLp g)).coeFn_toLp), hfg] with ω h1 h2 h3 h4 h5
        simp only [Function.comp_apply, smul_eq_mul] at h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun a g ↦ by
        apply Lp.ext_iff.mpr
        have hc : (2 * π : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
        have hag := hqmp.ae_eq_comp (Lp.coeFn_smul a g)
        filter_upwards [((memLp_comp_inv_two_pi (Lp.memLp (a • g))).coeFn_toLp),
          Lp.coeFn_smul a ((memLp_comp_inv_two_pi (Lp.memLp g)).toLp _),
          ((memLp_comp_inv_two_pi (Lp.memLp g)).coeFn_toLp), hag] with ω h1 h2 h3 h4
        simp only [Function.comp_apply, smul_eq_mul] at h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    √(2 * π) fun g ↦ by
      have hpi : 0 < 2 * π := mul_pos two_pos Real.pi_pos
      have hc : (2 * π : ℝ)⁻¹ ≠ 0 := (inv_pos.mpr hpi).ne'
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae ((memLp_comp_inv_two_pi (Lp.memLp g)).coeFn_toLp),
        eLpNorm_comp_mul_two_real (Lp.aestronglyMeasurable g) hc, ENNReal.toReal_mul]
      have hsqrt : (ENNReal.ofReal (|(2 * π : ℝ)⁻¹|⁻¹ ^ (1 / 2 : ℝ))).toReal = √(2 * π) := by
        rw [abs_of_pos (inv_pos.mpr hpi), inv_inv, ← Real.sqrt_eq_rpow,
          ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      rw [hsqrt]

private lemma norm_dilate1DLp
    (g : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ‖dilate1DLp g‖ = √(2 * π) * ‖g‖ := by
  have hpi : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have hc : (2 * π : ℝ)⁻¹ ≠ 0 := (inv_pos.mpr hpi).ne'
  dsimp only [dilate1DLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae ((memLp_comp_inv_two_pi (Lp.memLp g)).coeFn_toLp),
    eLpNorm_comp_mul_two_real (Lp.aestronglyMeasurable g) hc, ENNReal.toReal_mul,
    abs_of_pos (inv_pos.mpr hpi), inv_inv, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma coeFn_dilate1DLp
    (g : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    (⇑(dilate1DLp g) : ℝ → ℂ) =ᵐ[volume] fun ω : ℝ ↦ g ((2 * π)⁻¹ * ω) :=
  (memLp_comp_inv_two_pi (Lp.memLp g)).coeFn_toLp

/-- Continuous `ℂ`-linear one-dimensional angular-frequency Fourier transform on `Lp ℂ 2 volume`. -/
def fourierTransform1DLp :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  dilate1DLp.comp (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.toContinuousLinearMap

private lemma fourierTransform1DLp_apply_eq
    (f : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    fourierTransform1DLp f = dilate1DLp (𝓕 f) := rfl

/-- Exact norm scaling `‖fourierTransform1DLp f‖ = √(2 * π) * ‖f‖` on `Lp ℂ 2 volume`. -/
theorem norm_fourierTransform1DLp
    (f : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ‖fourierTransform1DLp f‖ = √(2 * π) * ‖f‖ := by
  rw [fourierTransform1DLp_apply_eq, norm_dilate1DLp, Lp.norm_fourier_eq]

/-- **Hilbert-space Plancherel theorem** on `Lp ℂ 2 volume`:
`‖f‖ ^ 2 = (2 * π)⁻¹ * ‖fourierTransform1DLp f‖ ^ 2`. -/
theorem plancherel_1d_lp
    (f : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ‖f‖ ^ 2 = (2 * π)⁻¹ * ‖fourierTransform1DLp f‖ ^ 2 := by
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [norm_fourierTransform1DLp, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hpi]

/-- **Hilbert-space Parseval identity** on `Lp ℂ 2 volume`:
`⟪f, g⟫_ℂ = ((2 * π : ℝ)⁻¹ : ℂ) * ⟪fourierTransform1DLp f, fourierTransform1DLp g⟫_ℂ`. -/
theorem parseval_1d_lp
    (f g : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ⟪f, g⟫_ℂ = ((2 * π : ℝ)⁻¹ : ℂ) * ⟪fourierTransform1DLp f, fourierTransform1DLp g⟫_ℂ := by
  rw [fourierTransform1DLp_apply_eq, fourierTransform1DLp_apply_eq]
  have hdil : ⟪dilate1DLp (𝓕 f), dilate1DLp (𝓕 g)⟫_ℂ = ((2 * π : ℝ) : ℂ) * ⟪𝓕 f, 𝓕 g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    have hcongr : ∫ ω : ℝ, ⟪(dilate1DLp (𝓕 f)) ω, (dilate1DLp (𝓕 g)) ω⟫_ℂ =
        ∫ ω : ℝ, ⟪(𝓕 f) ((2 * π)⁻¹ * ω), (𝓕 g) ((2 * π)⁻¹ * ω)⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_dilate1DLp (𝓕 f), coeFn_dilate1DLp (𝓕 g)] with ω h1 h2
      rw [h1, h2]
    have hpi_pos : 0 < (2 * π : ℝ) := mul_pos two_pos Real.pi_pos
    have hsub := Measure.integral_comp_mul_left (fun ξ : ℝ ↦ ⟪(𝓕 f) ξ, (𝓕 g) ξ⟫_ℂ) (2 * π)⁻¹
    rw [hcongr]
    simpa [abs_of_pos hpi_pos, Complex.real_smul] using hsub
  rw [hdil, Lp.inner_fourier_eq]
  have hpiC : ((2 * π : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  field_simp [hpiC]

/-- Membership of `fourierTransform1D f` in `L²(ℝ)` when `f ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem memLp_fourierTransform1D {f : ℝ → ℂ}
    (hf₁ : MeasureTheory.Integrable f MeasureTheory.volume)
    (hf₂ : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
    MeasureTheory.MemLp (fourierTransform1D f) 2 MeasureTheory.volume := by
  have h := memLp_comp_inv_two_pi (hf₁.memLp_fourier_two hf₂)
  refine h.ae_eq (.of_forall fun ω ↦ ?_)
  exact (fourierTransform1D_eq_fourier f ω).symm

/-- Compatibility between `fourierTransform1DLp` and `fourierTransform1D` on `L¹(ℝ) ∩ L²(ℝ)`. -/
theorem fourierTransform1DLp_toLp {f : ℝ → ℂ}
    (hf₁ : MeasureTheory.Integrable f MeasureTheory.volume)
    (hf₂ : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
    fourierTransform1DLp (hf₂.toLp f) =
      (memLp_fourierTransform1D hf₁ hf₂).toLp (fourierTransform1D f) := by
  apply Lp.ext_iff.mpr
  have hc : (2 * π : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
  have h1 := coeFn_dilate1DLp (𝓕 (hf₂.toLp f))
  have h2 := hqmp.ae_eq_comp (hf₁.coeFn_fourier_toLp hf₂)
  have h3 := (memLp_fourierTransform1D hf₁ hf₂).coeFn_toLp
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  simp only [Function.comp_apply, smul_eq_mul] at hω2
  rw [fourierTransform1DLp_apply_eq, hω1, hω2, hω3, ← fourierTransform1D_eq_fourier]

/-- Plancherel norm identity for `MemLp.toLp` classes on `L¹(ℝ) ∩ L²(ℝ)`. -/
theorem plancherel_1d_toLp {f : ℝ → ℂ}
    (hf₁ : MeasureTheory.Integrable f MeasureTheory.volume)
    (hf₂ : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
    ‖hf₂.toLp f‖ ^ 2 =
      (2 * π)⁻¹ * ‖(memLp_fourierTransform1D hf₁ hf₂).toLp (fourierTransform1D f)‖ ^ 2 := by
  rw [← fourierTransform1DLp_toLp hf₁ hf₂]
  exact plancherel_1d_lp (hf₂.toLp f)

/-- **Parseval's inner-product identity** on `L¹(ℝ) ∩ L²(ℝ)` for `fourierTransform1D`:
`∫ t, f t * star (g t) = (2 * π)⁻¹ * ∫ ω, fourierTransform1D f ω * star (fourierTransform1D g ω)`.
-/
theorem parseval_1d {f g : ℝ → ℂ}
    (hf₁ : MeasureTheory.Integrable f MeasureTheory.volume)
    (hf₂ : MeasureTheory.MemLp f 2 MeasureTheory.volume)
    (hg₁ : MeasureTheory.Integrable g MeasureTheory.volume)
    (hg₂ : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    ∫ t : ℝ, f t * star (g t) =
      ((2 * π : ℝ)⁻¹ : ℂ) *
        ∫ ω : ℝ, fourierTransform1D f ω * star (fourierTransform1D g ω) := by
  have hp := parseval_1d_lp (hg₂.toLp g) (hf₂.toLp f)
  rw [fourierTransform1DLp_toLp hg₁ hg₂, fourierTransform1DLp_toLp hf₁ hf₂] at hp
  have hL : ⟪hg₂.toLp g, hf₂.toLp f⟫_ℂ = ∫ t : ℝ, f t * star (g t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with t ht1 ht2
    simp [ht1, ht2, RCLike.inner_apply]
  have hR : ⟪(memLp_fourierTransform1D hg₁ hg₂).toLp (fourierTransform1D g),
        (memLp_fourierTransform1D hf₁ hf₂).toLp (fourierTransform1D f)⟫_ℂ =
      ∫ ω : ℝ, fourierTransform1D f ω * star (fourierTransform1D g ω) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_fourierTransform1D hf₁ hf₂).coeFn_toLp,
      (memLp_fourierTransform1D hg₁ hg₂).coeFn_toLp] with ω hω1 hω2
    simp [hω1, hω2, RCLike.inner_apply]
  rw [← hL, ← hR]
  exact hp

/-- Multi-dimensional angular-frequency Fourier transform on `EuclideanSpace ℝ (Fin d)`:
`fourierTransformD f ω = ∫ x, f x * Complex.exp (-Complex.I * (⟪ω, x⟫_ℝ : ℂ))`. -/
def fourierTransformD {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d), f x * Complex.exp (-Complex.I * (⟪ω, x⟫_ℝ : ℂ))

/-- Unfolding formula for `fourierTransformD`. -/
theorem fourierTransformD_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    fourierTransformD f ω =
      ∫ x : EuclideanSpace ℝ (Fin d), f x * Complex.exp (-Complex.I * (⟪ω, x⟫_ℝ : ℂ)) := by
  rfl

/-- Bridge from `fourierTransformD` to Mathlib's `𝓕` (`Real.fourier`):
`fourierTransformD f ω = 𝓕 f ((2 * π)⁻¹ • ω)`. -/
theorem fourierTransformD_eq_fourier {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    fourierTransformD f ω = 𝓕 f ((2 * π)⁻¹ • ω) := by
  rw [fourierTransformD_def, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hreal : -2 * π * ⟪x, (2 * π)⁻¹ • ω⟫_ℝ = -⟪ω, x⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm x ω]
    field_simp [hpi]
  rw [hreal]
  push_cast
  ring

private lemma integrable_fourierTransformD_integrand {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MeasureTheory.Integrable f MeasureTheory.volume)
    (ω : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ f x * Complex.exp (-Complex.I * (⟪ω, x⟫_ℝ : ℂ)))
      MeasureTheory.volume := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (⟪ω, x⟫_ℝ : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have harg : -Complex.I * (⟪ω, x⟫_ℝ : ℂ) = ((-⟪ω, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Pointwise `L^∞`–`L¹` Fourier bound** on `EuclideanSpace ℝ (Fin d)`:
`‖fourierTransformD f ω‖ ≤ ∫ x, ‖f x‖` for `f ∈ L¹(ℝ^d)`. -/
theorem norm_fourierTransformD_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MeasureTheory.Integrable f MeasureTheory.volume)
    (ω : EuclideanSpace ℝ (Fin d)) :
    ‖fourierTransformD f ω‖ ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ := by
  rw [fourierTransformD_def]
  have hint := integrable_fourierTransformD_integrand hf ω
  refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hf.norm fun x ↦ ?_)
  have harg : -Complex.I * (⟪ω, x⟫_ℝ : ℂ) = ((-⟪ω, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **`L^∞`–`L¹` `eLpNorm` bound** for `fourierTransformD`:
`eLpNorm (fourierTransformD f) ∞ volume ≤ eLpNorm f 1 volume`. -/
theorem eLpNorm_fourierTransformD_top_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    MeasureTheory.eLpNorm (fourierTransformD f) ∞ MeasureTheory.volume ≤
      MeasureTheory.eLpNorm f 1 MeasureTheory.volume := by
  by_cases hf : Integrable f volume
  · have hcont : Continuous (fourierTransformD f) := by
      have heq : fourierTransformD f = fun ω ↦ 𝓕 f ((2 * π)⁻¹ • ω) :=
        funext (fourierTransformD_eq_fourier f)
      rw [heq]
      exact hf.continuous_fourier.comp (continuous_const_smul (2 * π)⁻¹)
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun ω ↦ ?_)
    rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hf]
    exact ENNReal.ofReal_le_ofReal (norm_fourierTransformD_le hf ω)
  · have h : eLpNorm f 1 volume = ∞ := by
      by_contra h
      exact hf (memLp_one_iff_integrable.1 (memLp_iff.2 (lt_top_iff_ne_top.2 h)))
    rw [h]
    exact le_top

/-- For `f ∈ L¹(ℝ^d)`, `fourierTransformD f` belongs to `L^∞(ℝ^d)`. -/
theorem memLp_fourierTransformD_top {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
    MeasureTheory.MemLp (fourierTransformD f) ∞ MeasureTheory.volume :=
  memLp_iff.2 ((eLpNorm_fourierTransformD_top_le f).trans_lt
    ((memLp_one_iff_integrable.2 hf).eLpNorm_lt_top))

/-- Zero-mean characterization via `fourierTransformD` at the origin:
`HasZeroMean ψ ↔ fourierTransformD ψ 0 = 0`. -/
theorem hasZeroMean_iff_fourierTransformD_zero {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    HasZeroMean ψ ↔ fourierTransformD ψ 0 = 0 := by
  rw [hasZeroMean_iff, fourierTransformD_def]
  simp

end Papers.arxiv_2609_26537

end
