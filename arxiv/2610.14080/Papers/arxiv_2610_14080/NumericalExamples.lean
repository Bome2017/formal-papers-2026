module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "Zeros and
   Their Distribution for Leonardo Polynomials", arXiv:2610.14080 (v1),
   https://arxiv.org/abs/2610.14080. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14080.Classification
public import Papers.arxiv_2610_14080.FixedPointMethod

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Numerical Examples and Root Distributions for Leonardo Polynomials

This module formalizes Section 5 ("Numerical Examples and Root Distributions") of Muhammet Karagöz
and Nihal Özgür, *Zeros and Their Distribution for Leonardo Polynomials* (`arXiv:2610.14080v1`).

We connect the fixed-point branch zeros `fpZero n k` to the classification of real and purely
imaginary zeros from Section 3, and carry out the explicit specialization, real reduction on the
central branch, stopping-criterion error analysis, conjugate pairing, quadrant localization,
imaginary-axis ordering, and vertical strip localization for degrees `n = 5`, `8`, `12`, `47`, and
`99`.

## Main declarations

* `fpZero_midpoint_eq_leonardoPosRoot`, `fpZero_even_purely_imaginary`: bridge theorems
  identifying the odd-degree midpoint branch zero with `leonardoPosRoot n` and showing that all
  even-degree branch zeros are purely imaginary with modulus strictly less than `2`.
* `leonardoPoly_five_complex`, `fpLambda_five`, `fpKappa_five_eq`, `fpKappa_five_bounds`:
  explicit polynomial, multiplier, and contraction constant bounds for `n = 5`.
* `le5RealIter`, `le5RealIter_zero`, `le5RealIter_succ`, `fpMap_five_three_eq`,
  `fpIter_five_three_eq`, `two_mul_I_mul_cos_pi_div_two_add_mul_I`, `fpZero_five_three_eq`,
  `leonardoPosRoot_five_bounds`: real hyperbolic reduction on the central branch `k = 3` for
  `n = 5` and two-sided decimal enclosure of `leonardoPosRoot 5`.
* `le5_stopping_error_bound`, `le5_conjugate_pairs`, `le5_root_quadrants`: stopping-criterion root
  error bound (`< 395 / 10 ^ 15`), conjugate pairing, and exact quadrant signs for all five zeros
  of `L_5`.
* `leonardoPoly_eight_complex`, `fpLambda_eight`, `fpKappa_eight_eq`, `fpKappa_eight_bounds`,
  `fpIter_eight_center_im`, `fpFixedPoint_eight_im`, `le8_stopping_error_bound`,
  `le8_imaginary_pairs`: explicit parameters, real invariance of central iterates and fixed
  points, stopping-criterion root error bound (`< 245 / 10 ^ 15`), and four symmetric purely
  imaginary pairs with strict imaginary ordering for `L_8`.
* `le12_root_distribution`, `le47_root_distribution`, `le99_root_distribution`: complete zero-set
  structure, symmetry, simplicity, positive root bounds, and sharpened vertical strip localization
  for degrees `12`, `47`, and `99`.

## Source correspondence

Formalizes Section 5 of `arxiv-zeros.tex` (`arXiv:2610.14080v1`):

* `\label{ex:numerical-le5}`: `leonardoPoly_five_complex`, `fpLambda_five`, `fpKappa_five_eq`,
  `fpKappa_five_bounds`, `le5RealIter`, `le5RealIter_zero`, `le5RealIter_succ`,
  `fpMap_five_three_eq`, `fpIter_five_three_eq`, `two_mul_I_mul_cos_pi_div_two_add_mul_I`,
  `fpZero_five_three_eq`, `leonardoPosRoot_five_bounds`, `le5_stopping_error_bound`.
* `\label{tab:numerical-le5}`, `\label{fig:numerical-le5}`: `le5_conjugate_pairs`,
  `le5_root_quadrants`.
* `\label{ex:numerical-le8}`: `leonardoPoly_eight_complex`, `fpLambda_eight`, `fpKappa_eight_eq`,
  `fpKappa_eight_bounds`, `fpIter_eight_center_im`, `fpFixedPoint_eight_im`,
  `le8_stopping_error_bound`.
* `\label{tab:numerical-le8}`, `\label{fig:numerical-le8}`: `le8_imaginary_pairs`.
* `\label{fig:numerical-higher-degrees}`: `le12_root_distribution`, `le47_root_distribution`,
  `le99_root_distribution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_14080

/-! ### Bridge Theorems between Zero Classification and Fixed-Point Branches -/

/-- For odd degree `n`, the central branch zero `fpZero n ((n + 1) / 2)` equals the unique
positive real zero `(leonardoPosRoot n : ℂ)`. -/
theorem fpZero_midpoint_eq_leonardoPosRoot {n : ℕ} (hn : Odd n) :
    fpZero n ((n + 1) / 2) = (leonardoPosRoot n : ℂ) := by
  obtain ⟨him, _, heval⟩ := fpZero_midpoint_pos_real hn
  have hre : leonardoPosRoot n = (fpZero n ((n + 1) / 2)).re :=
    leonardoPosRoot_eq_of_eval_eq_zero hn heval
  exact Complex.ext hre.symm him

/-- For even degree `n ≥ 1` and every branch `1 ≤ k ≤ n`, `fpZero n k` is purely imaginary with
`|(fpZero n k).im| < 2`. -/
theorem fpZero_even_purely_imaginary {n k : ℕ} (hn1 : 1 ≤ n) (hne : Even n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (fpZero n k).re = 0 ∧ |(fpZero n k).im| < 2 := by
  obtain ⟨m, rfl⟩ := hne
  have hm : 1 ≤ m := by omega
  have hm2 : 1 ≤ 2 * m := by omega
  have hz : (Polynomial.leonardoPoly ℂ (2 * m)).eval (fpZero (m + m) k) = 0 := by
    rw [← two_mul]
    exact eval_leonardoPoly_fpZero hm2 hk1 (by omega)
  exact even_zero_re_eq_zero_and_abs_im_lt_two hm hz

/-! ### Taylor and Trigonometric Helpers -/

private lemma exp_bound_four {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ 5 / 96 * x ^ 4 := by
  have hb := Real.exp_bound hx (n := 4) (by omega)
  have hsum : (∑ m ∈ Finset.range 4, x ^ m / (Nat.factorial m : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have herr : |x| ^ 4 * (((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℕ) * ((4 : ℕ) : ℝ))) =
      5 / 96 * x ^ 4 := by
    have hpow : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hpow]
    norm_num [Nat.factorial]
    ring
  rwa [hsum, herr] at hb

private lemma two_mul_cosh_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    2 * Real.cosh x ≤ 2 + x ^ 2 + 5 / 48 * x ^ 4 := by
  have hx_neg : |-x| ≤ 1 := by rwa [abs_neg]
  have hp := (abs_sub_le_iff.mp (exp_bound_four hx)).1
  have hn := (abs_sub_le_iff.mp (exp_bound_four hx_neg)).1
  rw [Real.cosh_eq]
  linarith

private lemma two_mul_sinh_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    2 * Real.sinh x ≤ 2 * x + x ^ 3 / 3 + 5 / 48 * x ^ 4 := by
  have hx_neg : |-x| ≤ 1 := by rwa [abs_neg]
  have hp := (abs_sub_le_iff.mp (exp_bound_four hx)).1
  have hn := (abs_sub_le_iff.mp (exp_bound_four hx_neg)).2
  rw [Real.sinh_eq]
  linarith

private lemma le_two_mul_sinh_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    2 * x + x ^ 3 / 3 - 5 / 48 * x ^ 4 ≤ 2 * Real.sinh x := by
  have hx_neg : |-x| ≤ 1 := by rwa [abs_neg]
  have hp := (abs_sub_le_iff.mp (exp_bound_four hx)).2
  have hn := (abs_sub_le_iff.mp (exp_bound_four hx_neg)).1
  rw [Real.sinh_eq]
  linarith

private lemma two_mul_I_mul_cos_eq (θ : ℂ) :
    2 * Complex.I * Complex.cos θ =
      ((2 * Real.sin θ.re * Real.sinh θ.im : ℝ) : ℂ) +
        ((2 * Real.cos θ.re * Real.cosh θ.im : ℝ) : ℂ) * Complex.I := by
  have hcos : Complex.cos θ =
      (Real.cos θ.re : ℂ) * (Real.cosh θ.im : ℂ) -
        (Real.sin θ.re : ℂ) * (Real.sinh θ.im : ℂ) * Complex.I := by
    have h := Complex.cos_add_mul_I θ.re θ.im
    rw [Complex.re_add_im] at h
    rw [h]
    push_cast [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_sinh]
    ring
  rw [hcos]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -2 * (Real.sin θ.re : ℂ) * (Real.sinh θ.im : ℂ) * Complex.I_sq

private lemma re_fpZero (n k : ℕ) :
    (fpZero n k).re =
      2 * Real.sin (fpFixedPoint n k).re * Real.sinh (fpFixedPoint n k).im := by
  rw [fpZero_def, two_mul_I_mul_cos_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, sub_self, add_zero]

private lemma im_fpZero (n k : ℕ) :
    (fpZero n k).im =
      2 * Real.cos (fpFixedPoint n k).re * Real.cosh (fpFixedPoint n k).im := by
  rw [fpZero_def, two_mul_I_mul_cos_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]

/-! ### Degree 5 Specialization, Real Reduction, Error Bound, and Quadrants -/

/-- Explicit complex polynomial expression `L_5(X) = 2 * X ^ 5 + 8 * X ^ 3 + 6 * X - 1`. -/
theorem leonardoPoly_five_complex :
    Polynomial.leonardoPoly ℂ 5 =
      2 * Polynomial.X ^ 5 + 8 * Polynomial.X ^ 3 + 6 * Polynomial.X - 1 :=
  Polynomial.leonardoPoly_five ℂ

/-- Branch multiplier `fpLambda 5 = -Complex.I / 2` for `n = 5`. -/
theorem fpLambda_five : fpLambda 5 = -Complex.I / 2 := by
  rw [fpLambda_def]
  have hI5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I := by ring
      _ = (-1) ^ 2 * Complex.I := by rw [Complex.I_sq]
      _ = Complex.I := by ring
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [hI5]
  calc 1 / (2 * Complex.I)
      = (-Complex.I * Complex.I) / (2 * Complex.I) := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    _ = -Complex.I / 2 := by field_simp

/-- Exact contraction constant `fpKappa 5 = √61 / 48` for `n = 5`. -/
theorem fpKappa_five_eq : fpKappa 5 = √61 / 48 := by
  rw [fpKappa_def]
  norm_num

/-- Four-decimal enclosure `1627 / 10000 < fpKappa 5 < 1628 / 10000`. -/
theorem fpKappa_five_bounds :
    1627 / 10000 < fpKappa 5 ∧ fpKappa 5 < 1628 / 10000 := by
  rw [fpKappa_five_eq]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [div_lt_iff₀ (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Real hyperbolic iteration `y_{r+1} = arsinh (cosh y_r / 2) / 6` with `y_0 = 0` on the
central branch `k = 3` for `n = 5`. -/
noncomputable def le5RealIter : ℕ → ℝ
  | 0 => 0
  | r + 1 => Real.arsinh (Real.cosh (le5RealIter r) / 2) / 6

/-- Base step `le5RealIter 0 = 0`. -/
@[simp]
theorem le5RealIter_zero : le5RealIter 0 = 0 := rfl

/-- Inductive step `le5RealIter (r + 1) = Real.arsinh (Real.cosh (le5RealIter r) / 2) / 6`. -/
@[simp]
theorem le5RealIter_succ (r : ℕ) :
    le5RealIter (r + 1) = Real.arsinh (Real.cosh (le5RealIter r) / 2) / 6 := rfl

/-- Reduction of the branch map `fpMap 5 3` along the vertical line `π / 2 + y * I`. -/
theorem fpMap_five_three_eq (y : ℝ) :
    fpMap 5 3 (Real.pi / 2 + (y : ℂ) * Complex.I) =
      Real.pi / 2 + ((Real.arsinh (Real.cosh y / 2) / 6 : ℝ) : ℂ) * Complex.I := by
  rw [fpMap_def, fpLambda_five]
  have hsin : Complex.sin (Real.pi / 2 + (y : ℂ) * Complex.I) = (Real.cosh y : ℂ) := by
    rw [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul,
      add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  have harg : (-Complex.I / 2) * Complex.sin (Real.pi / 2 + (y : ℂ) * Complex.I) =
      -Complex.I * ((Real.cosh y / 2 : ℝ) : ℂ) := by
    rw [hsin]
    push_cast
    ring
  rw [harg, Complex.arcsin_neg_mul_I]
  have hpow : (-1 : ℂ) ^ (3 : ℤ) = -1 := by norm_num
  rw [hpow]
  push_cast
  ring

/-- Closed-form expression `fpIter 5 3 (fpCenter 5 3) r = π / 2 + le5RealIter r * I` for all
`r : ℕ`. -/
theorem fpIter_five_three_eq (r : ℕ) :
    fpIter 5 3 (fpCenter 5 3) r = Real.pi / 2 + (le5RealIter r : ℂ) * Complex.I := by
  induction r with
  | zero =>
    rw [fpIter_zero, fpCenter_def, le5RealIter_zero]
    push_cast
    ring
  | succ r ih =>
    rw [fpIter_succ, ih, fpMap_five_three_eq, le5RealIter_succ]

/-- Real hyperbolic evaluation `2 * I * cos (π / 2 + y * I) = 2 * sinh y` along the vertical
line `Re θ = π / 2`. -/
theorem two_mul_I_mul_cos_pi_div_two_add_mul_I (y : ℝ) :
    2 * Complex.I * Complex.cos (Real.pi / 2 + (y : ℂ) * Complex.I) =
      (2 * Real.sinh y : ℝ) := by
  have hcos : Complex.cos (Real.pi / 2 + (y : ℂ) * Complex.I) =
      -(Real.sinh y : ℂ) * Complex.I := by
    rw [Complex.cos_add, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul, one_mul,
      zero_sub, Complex.sin_mul_I, Complex.ofReal_sinh]
    ring
  rw [hcos, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -2 * (Real.sinh y : ℂ) * Complex.I_sq

/-- For `n = 5`, the central branch zero `fpZero 5 3` equals `(leonardoPosRoot 5 : ℂ)`. -/
theorem fpZero_five_three_eq : fpZero 5 3 = (leonardoPosRoot 5 : ℂ) := by
  have hodd : Odd 5 := ⟨2, rfl⟩
  simpa using fpZero_midpoint_eq_leonardoPosRoot hodd

/-- Ten-decimal enclosure `1610599482 / 10 ^ 10 < leonardoPosRoot 5 < 1610599484 / 10 ^ 10`. -/
theorem leonardoPosRoot_five_bounds :
    1610599482 / 10 ^ 10 < leonardoPosRoot 5 ∧
      leonardoPosRoot 5 < 1610599484 / 10 ^ 10 := by
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hev : (Polynomial.leonardoPoly ℝ (2 * 2 + 1)).eval (leonardoPosRoot 5) = 0 :=
    eval_leonardoPosRoot hodd
  have hpoly : Polynomial.leonardoPoly ℝ (2 * 2 + 1) =
      2 * Polynomial.X ^ 5 + 8 * Polynomial.X ^ 3 + 6 * Polynomial.X - 1 :=
    Polynomial.leonardoPoly_five ℝ
  have hlo : (Polynomial.leonardoPoly ℝ (2 * 2 + 1)).eval (1610599482 / 10 ^ 10) <
      (Polynomial.leonardoPoly ℝ (2 * 2 + 1)).eval (leonardoPosRoot 5) := by
    rw [hev, hpoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hhi : (Polynomial.leonardoPoly ℝ (2 * 2 + 1)).eval (leonardoPosRoot 5) <
      (Polynomial.leonardoPoly ℝ (2 * 2 + 1)).eval (1610599484 / 10 ^ 10) := by
    rw [hev, hpoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  exact ⟨(strictMono_eval_leonardoPoly_odd 2).lt_iff_lt.mp hlo,
    (strictMono_eval_leonardoPoly_odd 2).lt_iff_lt.mp hhi⟩

/-- A posteriori stopping-criterion root error bound for `n = 5`: if
`‖θ_{r+1}^{(k)} - θ_r^{(k)}‖ < 1 / 10 ^ 12`, then `‖x̂_k - x_k‖ < 395 / 10 ^ 15`. -/
theorem le5_stopping_error_bound {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk 5 k) (r : ℕ)
    (hstep : ‖fpIter 5 k θ₀ (r + 1) - fpIter 5 k θ₀ r‖ < 1 / 10 ^ 12) :
    ‖2 * Complex.I * Complex.cos (fpIter 5 k θ₀ (r + 1)) - fpZero 5 k‖ < 395 / 10 ^ 15 := by
  have hroot := aposteriori_root_error_lt_of_step_lt (by omega : 1 ≤ 5) hk1 hk5 hθ₀ r
    (by positivity) hstep
  have hcosh : 2 * Real.cosh (1 / (5 + 1 : ℝ)) ≤ 126149 / 62208 := by
    have h1 := two_mul_cosh_le_of_abs_le_one (x := 1 / 6) (by norm_num)
    have h2 : (2 : ℝ) + (1 / 6 : ℝ) ^ 2 + 5 / 48 * (1 / 6 : ℝ) ^ 4 = 126149 / 62208 := by
      norm_num
    rw [show (1 / (5 + 1 : ℝ)) = 1 / 6 by norm_num]
    linarith
  have hk_lt : fpKappa 5 < 1628 / 10000 := fpKappa_five_bounds.2
  have hk_nonneg : 0 ≤ fpKappa 5 := fpKappa_nonneg 5
  have h1k : 0 < 1 - fpKappa 5 := sub_pos.mpr (fpKappa_lt_one (by omega))
  have hratio : fpKappa 5 / (1 - fpKappa 5) < 407 / 2093 := by
    rw [div_lt_iff₀ h1k]
    linarith
  have hprod :
      2 * Real.cosh (1 / (5 + 1 : ℝ)) * (fpKappa 5 / (1 - fpKappa 5)) < 395 / 1000 := by
    calc 2 * Real.cosh (1 / (5 + 1 : ℝ)) * (fpKappa 5 / (1 - fpKappa 5))
        ≤ (126149 / 62208) * (fpKappa 5 / (1 - fpKappa 5)) :=
          mul_le_mul_of_nonneg_right hcosh (div_nonneg hk_nonneg h1k.le)
      _ < (126149 / 62208) * (407 / 2093) :=
          mul_lt_mul_of_pos_left hratio (by norm_num)
      _ < 395 / 1000 := by norm_num
  have hfinal :
      2 * Real.cosh (1 / (5 + 1 : ℝ)) * (fpKappa 5 / (1 - fpKappa 5)) * (1 / 10 ^ 12) <
        395 / 10 ^ 15 := by
    calc 2 * Real.cosh (1 / (5 + 1 : ℝ)) * (fpKappa 5 / (1 - fpKappa 5)) * (1 / 10 ^ 12)
        < (395 / 1000) * (1 / 10 ^ 12) := by gcongr
      _ = 395 / 10 ^ 15 := by norm_num
  exact hroot.trans hfinal

/-- Complex conjugate pairing `x_5 = starRingEnd ℂ x_1` and `x_4 = starRingEnd ℂ x_2` for the
nonreal zeros of `L_5`. -/
theorem le5_conjugate_pairs :
    fpZero 5 5 = starRingEnd ℂ (fpZero 5 1) ∧
      fpZero 5 4 = starRingEnd ℂ (fpZero 5 2) :=
  ⟨fpZero_symm (n := 5) (k := 1) (by omega) (by omega) (by omega),
    fpZero_symm (n := 5) (k := 2) (by omega) (by omega) (by omega)⟩

private lemma arsinh_one_div_four_bounds :
    1 / 5 < Real.arsinh (1 / 4) ∧ Real.arsinh (1 / 4) < 1 / 4 := by
  constructor
  · rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
    have h := two_mul_sinh_le_of_abs_le_one (x := 1 / 5) (by norm_num)
    have hnum : 2 * (1 / 5 : ℝ) + (1 / 5 : ℝ) ^ 3 / 3 + 5 / 48 * (1 / 5 : ℝ) ^ 4 < 1 / 2 := by
      norm_num
    linarith
  · rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
    have h := le_two_mul_sinh_of_abs_le_one (x := 1 / 4) (by norm_num)
    have hnum : (1 / 2 : ℝ) < 2 * (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 3 / 3 - 5 / 48 * (1 / 4 : ℝ) ^ 4 := by
      norm_num
    linarith

private lemma arsinh_sqrt_three_div_four_bounds :
    1 / 5 < Real.arsinh (√3 / 4) ∧ Real.arsinh (√3 / 4) < 1 / 2 := by
  have hsqrt_gt : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3)
  have hsqrt_lt : √3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor
  · exact arsinh_one_div_four_bounds.1.trans (Real.arsinh_strictMono (by linarith))
  · have hlt : Real.arsinh (√3 / 4) < Real.arsinh (1 / 2) :=
      Real.arsinh_strictMono (by linarith)
    refine hlt.trans ?_
    rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
    have h := le_two_mul_sinh_of_abs_le_one (x := 1 / 2) (by norm_num)
    have hnum : (1 : ℝ) < 2 * (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 3 / 3 - 5 / 48 * (1 / 2 : ℝ) ^ 4 := by
      norm_num
    linarith

private lemma fpRatio_five_lt_one_div_four :
    fpKappa 5 / (1 - fpKappa 5) < 1 / 4 := by
  have hk_lt : fpKappa 5 < 1628 / 10000 := fpKappa_five_bounds.2
  have h1k : 0 < 1 - fpKappa 5 := sub_pos.mpr (fpKappa_lt_one (by omega))
  rw [div_lt_iff₀ h1k]
  linarith

private lemma le5_branch_one_quadrant :
    0 < (fpZero 5 1).re ∧ 0 < (fpZero 5 1).im := by
  set y₁ : ℝ := Real.arsinh (1 / 4) / 6
  have hy₁_gt : 1 / 30 < y₁ := by
    dsimp [y₁]
    linarith [arsinh_one_div_four_bounds.1]
  have hy₁_lt : y₁ < 1 / 24 := by
    dsimp [y₁]
    linarith [arsinh_one_div_four_bounds.2]
  have hsin_pi6 : Complex.sin (fpCenter 5 1) = (1 / 2 : ℂ) := by
    rw [fpCenter_def]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [show (1 : ℂ) * Real.pi / (5 + 1 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_six]
    push_cast
    rfl
  have hiter1 : fpIter 5 (1 : ℕ) (fpCenter 5 1) 1 =
      Real.pi / 6 + (y₁ : ℂ) * Complex.I := by
    rw [fpIter_succ, fpIter_zero, fpMap_def, fpLambda_five, hsin_pi6]
    have harg : (-Complex.I / 2) * (1 / 2 : ℂ) = -Complex.I * ((1 / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.arcsin_neg_mul_I]
    have hpow : (-1 : ℂ) ^ ((1 : ℕ) : ℤ) = -1 := by norm_num
    rw [hpow]
    dsimp [y₁]
    push_cast
    ring
  have hdiff_norm : ‖fpIter 5 (1 : ℕ) (fpCenter 5 1) 1 - fpCenter 5 1‖ = y₁ := by
    rw [hiter1, fpCenter_def]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have hsub : (Real.pi : ℂ) / 6 + (y₁ : ℂ) * Complex.I - (1 : ℂ) * Real.pi / (5 + 1) =
        (y₁ : ℂ) * Complex.I := by ring
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg]
    linarith
  have herr := norm_fpIter_sub_fpFixedPoint_le (by omega : 1 ≤ 5) (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 5) (fpCenter_mem_fpDisk 5 1) 1
  rw [hdiff_norm, pow_one] at herr
  have herr_lt : ‖fpIter 5 (1 : ℕ) (fpCenter 5 1) 1 - fpFixedPoint 5 1‖ ≤ (1 / 4) * y₁ := by
    refine herr.trans ?_
    exact mul_le_mul_of_nonneg_right fpRatio_five_lt_one_div_four.le (by linarith)
  set θ := fpFixedPoint 5 1
  have him_abs : |θ.im - y₁| ≤ (1 / 4) * y₁ := by
    have h1 : θ.im - y₁ = (θ - fpIter 5 (1 : ℕ) (fpCenter 5 1) 1).im := by
      rw [Complex.sub_im, hiter1]
      simp
    rw [h1]
    exact (Complex.abs_im_le_norm _).trans (by rw [norm_sub_rev]; exact herr_lt)
  have him_pos : 0 < θ.im := by
    have hle := (abs_le.mp him_abs).1
    linarith
  have hre_abs : |θ.re - Real.pi / 6| ≤ (1 / 4) * y₁ := by
    have h1 : θ.re - Real.pi / 6 = (θ - fpIter 5 (1 : ℕ) (fpCenter 5 1) 1).re := by
      rw [Complex.sub_re, hiter1]
      simp
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_sub_rev]; exact herr_lt)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hre_pos : 0 < θ.re := by
    have hle := (abs_le.mp hre_abs).1
    linarith
  have hre_lt : θ.re < Real.pi / 2 := by
    have hle := (abs_le.mp hre_abs).2
    linarith
  have hsin_pos : 0 < Real.sin θ.re :=
    Real.sin_pos_of_pos_of_lt_pi hre_pos (by linarith)
  have hcos_pos : 0 < Real.cos θ.re :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hre_lt⟩
  have hsinh_pos : 0 < Real.sinh θ.im := Real.sinh_pos_iff.mpr him_pos
  have hcosh_pos : 0 < Real.cosh θ.im := Real.cosh_pos θ.im
  rw [re_fpZero, im_fpZero]
  exact ⟨mul_pos (mul_pos two_pos hsin_pos) hsinh_pos,
    mul_pos (mul_pos two_pos hcos_pos) hcosh_pos⟩

private lemma le5_branch_two_quadrant :
    (fpZero 5 2).re < 0 ∧ 0 < (fpZero 5 2).im := by
  set y₂ : ℝ := Real.arsinh (√3 / 4) / 6
  have hy₂_gt : 1 / 30 < y₂ := by
    dsimp [y₂]
    linarith [arsinh_sqrt_three_div_four_bounds.1]
  have hy₂_lt : y₂ < 1 / 12 := by
    dsimp [y₂]
    linarith [arsinh_sqrt_three_div_four_bounds.2]
  have hsin_pi3 : Complex.sin (fpCenter 5 2) = ((√3 / 2 : ℝ) : ℂ) := by
    rw [fpCenter_def]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℂ) * Real.pi / (5 + 1 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_three]
  have hiter1 : fpIter 5 (2 : ℕ) (fpCenter 5 2) 1 =
      Real.pi / 3 - (y₂ : ℂ) * Complex.I := by
    rw [fpIter_succ, fpIter_zero, fpMap_def, fpLambda_five, hsin_pi3]
    have harg : (-Complex.I / 2) * ((√3 / 2 : ℝ) : ℂ) =
        -Complex.I * ((√3 / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.arcsin_neg_mul_I]
    have hpow : (-1 : ℂ) ^ ((2 : ℕ) : ℤ) = 1 := by norm_num
    rw [hpow]
    dsimp [y₂]
    push_cast
    ring
  have hdiff_norm : ‖fpIter 5 (2 : ℕ) (fpCenter 5 2) 1 - fpCenter 5 2‖ = y₂ := by
    rw [hiter1, fpCenter_def]
    simp only [Nat.cast_ofNat]
    have hsub : (Real.pi : ℂ) / 3 - (y₂ : ℂ) * Complex.I - (2 : ℂ) * Real.pi / (5 + 1) =
        -((y₂ : ℂ) * Complex.I) := by ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg]
    linarith
  have herr := norm_fpIter_sub_fpFixedPoint_le (by omega : 1 ≤ 5) (by omega : 1 ≤ 2)
    (by omega : 2 ≤ 5) (fpCenter_mem_fpDisk 5 2) 1
  rw [hdiff_norm, pow_one] at herr
  have herr_lt : ‖fpIter 5 (2 : ℕ) (fpCenter 5 2) 1 - fpFixedPoint 5 2‖ ≤ (1 / 4) * y₂ := by
    refine herr.trans ?_
    exact mul_le_mul_of_nonneg_right fpRatio_five_lt_one_div_four.le (by linarith)
  set θ := fpFixedPoint 5 2
  have him_abs : |θ.im - (-y₂)| ≤ (1 / 4) * y₂ := by
    have h1 : θ.im - (-y₂) = (θ - fpIter 5 (2 : ℕ) (fpCenter 5 2) 1).im := by
      rw [Complex.sub_im, hiter1]
      simp
    rw [h1]
    exact (Complex.abs_im_le_norm _).trans (by rw [norm_sub_rev]; exact herr_lt)
  have him_neg : θ.im < 0 := by
    have hle := (abs_le.mp him_abs).2
    linarith
  have hre_abs : |θ.re - Real.pi / 3| ≤ (1 / 4) * y₂ := by
    have h1 : θ.re - Real.pi / 3 = (θ - fpIter 5 (2 : ℕ) (fpCenter 5 2) 1).re := by
      rw [Complex.sub_re, hiter1]
      simp
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_sub_rev]; exact herr_lt)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hre_pos : 0 < θ.re := by
    have hle := (abs_le.mp hre_abs).1
    linarith
  have hre_lt : θ.re < Real.pi / 2 := by
    have hle := (abs_le.mp hre_abs).2
    linarith
  have hsin_pos : 0 < Real.sin θ.re :=
    Real.sin_pos_of_pos_of_lt_pi hre_pos (by linarith)
  have hcos_pos : 0 < Real.cos θ.re :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hre_lt⟩
  have hsinh_neg : Real.sinh θ.im < 0 := Real.sinh_neg_iff.mpr him_neg
  have hcosh_pos : 0 < Real.cosh θ.im := Real.cosh_pos θ.im
  rw [re_fpZero, im_fpZero]
  exact ⟨mul_neg_of_pos_of_neg (mul_pos two_pos hsin_pos) hsinh_neg,
    mul_pos (mul_pos two_pos hcos_pos) hcosh_pos⟩

/-- Exact quadrant locations of all five zeros of `L_5`: `x_1` in Quadrant I, `x_2` in
Quadrant II, `x_3` on the positive real axis, `x_4` in Quadrant III, and `x_5` in Quadrant IV.
-/
theorem le5_root_quadrants :
    (0 < (fpZero 5 1).re ∧ 0 < (fpZero 5 1).im) ∧
      ((fpZero 5 2).re < 0 ∧ 0 < (fpZero 5 2).im) ∧
      ((fpZero 5 3).im = 0 ∧ 0 < (fpZero 5 3).re) ∧
      ((fpZero 5 4).re < 0 ∧ (fpZero 5 4).im < 0) ∧
      (0 < (fpZero 5 5).re ∧ (fpZero 5 5).im < 0) := by
  obtain ⟨h1re, h1im⟩ := le5_branch_one_quadrant
  obtain ⟨h2re, h2im⟩ := le5_branch_two_quadrant
  obtain ⟨h3im, h3re, _⟩ := fpZero_midpoint_pos_real (by decide : Odd 5)
  obtain ⟨h5conj, h4conj⟩ := le5_conjugate_pairs
  refine ⟨⟨h1re, h1im⟩, ⟨h2re, h2im⟩, ⟨by simpa using h3im, by simpa using h3re⟩, ?_, ?_⟩
  · rw [h4conj, Complex.conj_re, Complex.conj_im]
    exact ⟨h2re, neg_neg_of_pos h2im⟩
  · rw [h5conj, Complex.conj_re, Complex.conj_im]
    exact ⟨h1re, neg_neg_of_pos h1im⟩

/-! ### Degree 8 Specialization, Real Invariance, Error Bound, and Imaginary Pairs -/

/-- Explicit complex polynomial expression
`L_8(X) = 2 * X ^ 8 + 14 * X ^ 6 + 30 * X ^ 4 + 20 * X ^ 2 + 1`. -/
theorem leonardoPoly_eight_complex :
    Polynomial.leonardoPoly ℂ 8 =
      2 * Polynomial.X ^ 8 + 14 * Polynomial.X ^ 6 + 30 * Polynomial.X ^ 4 +
        20 * Polynomial.X ^ 2 + 1 :=
  Polynomial.leonardoPoly_eight ℂ

/-- Branch multiplier `fpLambda 8 = 1 / 2` for `n = 8`. -/
theorem fpLambda_eight : fpLambda 8 = 1 / 2 := by
  rw [fpLambda_def]
  have hI8 : Complex.I ^ 8 = 1 := by
    calc Complex.I ^ 8 = (Complex.I ^ 2) ^ 4 := by ring
      _ = (-1) ^ 4 := by rw [Complex.I_sq]
      _ = 1 := by ring
  rw [hI8]
  norm_num

/-- Exact contraction constant `fpKappa 8 = √61 / 72` for `n = 8`. -/
theorem fpKappa_eight_eq : fpKappa 8 = √61 / 72 := by
  rw [fpKappa_def]
  norm_num

/-- Four-decimal enclosure `1084 / 10000 < fpKappa 8 < 1085 / 10000`. -/
theorem fpKappa_eight_bounds :
    1084 / 10000 < fpKappa 8 ∧ fpKappa 8 < 1085 / 10000 := by
  rw [fpKappa_eight_eq]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [div_lt_iff₀ (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Real invariance along fixed-point iterations initialized at `fpCenter 8 k` for `n = 8`. -/
theorem fpIter_eight_center_im {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (r : ℕ) :
    (fpIter 8 k (fpCenter 8 k) r).im = 0 := by
  have hinv : ∀ m : ℕ,
      fpIter 8 k (fpCenter 8 k) m ∈ fpDisk 8 k ∧ (fpIter 8 k (fpCenter 8 k) m).im = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨fpCenter_mem_fpDisk 8 k, ?_⟩
      rw [fpIter_zero, fpCenter_def]
      simp only [Nat.cast_ofNat]
      rw [show (k : ℂ) * Real.pi / (8 + 1 : ℂ) =
        (((k : ℝ) * Real.pi / 9 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    | succ m ih =>
      rcases ih with ⟨hmem, him⟩
      refine ⟨?_, ?_⟩
      · rw [fpIter_succ]
        exact fpMap_mapsTo_fpDisk (by omega : 1 ≤ 8) hk1 hk8 hmem
      · rw [fpIter_succ]
        generalize hθ_eq : fpIter 8 (k : ℤ) (fpCenter 8 k) m = θ at him ⊢
        have hθ : θ = (θ.re : ℂ) := Complex.ext rfl him
        rw [hθ, fpMap_def, fpLambda_eight]
        have hsin : Complex.sin (θ.re : ℂ) = (Real.sin θ.re : ℂ) :=
          (Complex.ofReal_sin θ.re).symm
        have harg : (1 / 2 : ℂ) * Complex.sin (θ.re : ℂ) =
            ((1 / 2 * Real.sin θ.re : ℝ) : ℂ) := by
          rw [hsin]
          push_cast
          ring
        have habs : |1 / 2 * Real.sin θ.re| < 1 := by
          rw [abs_mul, abs_of_pos (by norm_num)]
          linarith [Real.abs_sin_le_one θ.re]
        rw [harg, ← Complex.ofReal_arcsin_of_abs_lt_one habs]
        have hpow : (-1 : ℂ) ^ (k : ℤ) = (((-1 : ℝ) ^ (k : ℤ) : ℝ) : ℂ) := by
          push_cast
          rfl
        have hk_cast : ((k : ℤ) : ℂ) = (k : ℂ) := Int.cast_natCast k
        rw [hpow, hk_cast]
        simp only [Nat.cast_ofNat]
        have hreal :
            ((k : ℂ) * Real.pi +
              (((-1 : ℝ) ^ (k : ℤ) : ℝ) : ℂ) * (Real.arcsin (1 / 2 * Real.sin θ.re) : ℂ)) /
              (8 + 1) =
            ((((k : ℝ) * Real.pi +
              (-1 : ℝ) ^ (k : ℤ) * Real.arcsin (1 / 2 * Real.sin θ.re)) / 9 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hreal, Complex.ofReal_im]
  exact (hinv r).2

/-- Reality of all eight branch fixed points `(fpFixedPoint 8 k).im = 0` (`1 ≤ k ≤ 8`). -/
theorem fpFixedPoint_eight_im {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    (fpFixedPoint 8 k).im = 0 := by
  have ht := tendsto_fpIter_fpFixedPoint (by omega : 1 ≤ 8) hk1 hk8 (fpCenter_mem_fpDisk 8 k)
  have him := Complex.continuous_im.continuousAt.tendsto.comp ht
  change Filter.Tendsto (fun r ↦ (fpIter 8 k (fpCenter 8 k) r).im) Filter.atTop
    (nhds (fpFixedPoint 8 k).im) at him
  have hconst : (fun r ↦ (fpIter 8 k (fpCenter 8 k) r).im) = fun _ ↦ (0 : ℝ) :=
    funext (fpIter_eight_center_im hk1 hk8)
  rw [hconst] at him
  exact tendsto_nhds_unique him tendsto_const_nhds

/-- A posteriori stopping-criterion root error bound for `n = 8`: if
`‖θ_{r+1}^{(k)} - θ_r^{(k)}‖ < 1 / 10 ^ 12`, then `‖x̂_k - x_k‖ < 245 / 10 ^ 15`. -/
theorem le8_stopping_error_bound {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    {θ₀ : ℂ} (hθ₀ : θ₀ ∈ fpDisk 8 k) (r : ℕ)
    (hstep : ‖fpIter 8 k θ₀ (r + 1) - fpIter 8 k θ₀ r‖ < 1 / 10 ^ 12) :
    ‖2 * Complex.I * Complex.cos (fpIter 8 k θ₀ (r + 1)) - fpZero 8 k‖ < 245 / 10 ^ 15 := by
  have hroot := aposteriori_root_error_lt_of_step_lt (by omega : 1 ≤ 8) hk1 hk8 hθ₀ r
    (by positivity) hstep
  have hcosh : 2 * Real.cosh (1 / (8 + 1 : ℝ)) ≤ 633749 / 314928 := by
    have h1 := two_mul_cosh_le_of_abs_le_one (x := 1 / 9) (by norm_num)
    have h2 : (2 : ℝ) + (1 / 9 : ℝ) ^ 2 + 5 / 48 * (1 / 9 : ℝ) ^ 4 = 633749 / 314928 := by
      norm_num
    rw [show (1 / (8 + 1 : ℝ)) = 1 / 9 by norm_num]
    linarith
  have hk_lt : fpKappa 8 < 1085 / 10000 := fpKappa_eight_bounds.2
  have hk_nonneg : 0 ≤ fpKappa 8 := fpKappa_nonneg 8
  have h1k : 0 < 1 - fpKappa 8 := sub_pos.mpr (fpKappa_lt_one (by omega))
  have hratio : fpKappa 8 / (1 - fpKappa 8) < 217 / 1783 := by
    rw [div_lt_iff₀ h1k]
    linarith
  have hprod :
      2 * Real.cosh (1 / (8 + 1 : ℝ)) * (fpKappa 8 / (1 - fpKappa 8)) < 245 / 1000 := by
    calc 2 * Real.cosh (1 / (8 + 1 : ℝ)) * (fpKappa 8 / (1 - fpKappa 8))
        ≤ (633749 / 314928) * (fpKappa 8 / (1 - fpKappa 8)) :=
          mul_le_mul_of_nonneg_right hcosh (div_nonneg hk_nonneg h1k.le)
      _ < (633749 / 314928) * (217 / 1783) :=
          mul_lt_mul_of_pos_left hratio (by norm_num)
      _ < 245 / 1000 := by norm_num
  have hfinal :
      2 * Real.cosh (1 / (8 + 1 : ℝ)) * (fpKappa 8 / (1 - fpKappa 8)) * (1 / 10 ^ 12) <
        245 / 10 ^ 15 := by
    calc 2 * Real.cosh (1 / (8 + 1 : ℝ)) * (fpKappa 8 / (1 - fpKappa 8)) * (1 / 10 ^ 12)
        < (245 / 1000) * (1 / 10 ^ 12) := by gcongr
      _ = 245 / 10 ^ 15 := by norm_num
  exact hroot.trans hfinal

private lemma im_fpFixedPoint_even {n k : ℕ} (hn1 : 1 ≤ n) (hne : Even n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : (fpFixedPoint n k).im = 0 := by
  obtain ⟨m, rfl⟩ := hne
  have hlam_conj : starRingEnd ℂ (fpLambda (m + m)) = fpLambda (m + m) := by
    rw [conj_fpLambda]
    have hpow : (-1 : ℂ) ^ (m + m) = 1 := by
      rw [show m + m = 2 * m by ring, pow_mul]
      norm_num
    rw [hpow, one_mul]
  set θ := fpFixedPoint (m + m) k
  have hmem : θ ∈ fpDisk (m + m) k := fpFixedPoint_mem_fpDisk hn1 hk1 hkn
  have hcenter_conj : starRingEnd ℂ (fpCenter (m + m) k) = fpCenter (m + m) k := by
    rw [fpCenter_def]
    simp
  have hconj_mem : starRingEnd ℂ θ ∈ fpDisk (m + m) k := by
    rw [mem_fpDisk_iff] at hmem ⊢
    rw [← hcenter_conj, ← map_sub, Complex.norm_conj]
    exact hmem
  have hw_lt : ‖fpLambda (m + m) * Complex.sin θ‖ < 1 :=
    (norm_fpLambda_mul_sin_le hn1 k hmem).trans_lt (by norm_num)
  have hconj_fp : fpMap (m + m) k (starRingEnd ℂ θ) = starRingEnd ℂ θ := by
    have harg : fpLambda (m + m) * Complex.sin (starRingEnd ℂ θ) =
        starRingEnd ℂ (fpLambda (m + m) * Complex.sin θ) := by
      rw [Complex.sin_conj, map_mul, hlam_conj]
    have hmap_conj :
        fpMap (m + m) k (starRingEnd ℂ θ) = starRingEnd ℂ (fpMap (m + m) k θ) := by
      rw [fpMap_def, fpMap_def, harg, Complex.arcsin_conj_of_norm_lt_one hw_lt]
      simp only [map_div₀, map_add, map_mul, map_intCast, Complex.conj_ofReal, map_zpow₀, map_neg,
        map_one, map_natCast]
    rw [hmap_conj, fpMap_fpFixedPoint hn1 hk1 hkn]
  have hconj_eq : starRingEnd ℂ θ = θ :=
    fpFixedPoint_unique hn1 hk1 hkn hconj_mem hconj_fp
  have him := congr_arg Complex.im hconj_eq
  simp only [Complex.conj_im] at him
  linarith

private lemma re_fpFixedPoint_bounds {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((k : ℝ) * Real.pi - 1) / (n + 1 : ℝ) ≤ (fpFixedPoint n k).re ∧
      (fpFixedPoint n k).re ≤ ((k : ℝ) * Real.pi + 1) / (n + 1 : ℝ) := by
  have hmem := fpFixedPoint_mem_fpDisk hn1 hk1 hkn
  rw [mem_fpDisk_iff] at hmem
  have hre : |(fpFixedPoint n k).re - (k : ℝ) * Real.pi / (n + 1 : ℝ)| ≤ 1 / (n + 1 : ℝ) := by
    have hcenter_re : (fpCenter n k).re = (k : ℝ) * Real.pi / (n + 1 : ℝ) := by
      rw [fpCenter_def, show (k : ℂ) * Real.pi / (n + 1 : ℂ) =
        (((k : ℝ) * Real.pi / (n + 1 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [← hcenter_re, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hmem
  rcases abs_le.mp hre with ⟨hl, hr⟩
  constructor <;> linarith [show ((k : ℝ) * Real.pi - 1) / (n + 1 : ℝ) =
    (k : ℝ) * Real.pi / (n + 1 : ℝ) - 1 / (n + 1 : ℝ) by ring,
    show ((k : ℝ) * Real.pi + 1) / (n + 1 : ℝ) =
    (k : ℝ) * Real.pi / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) by ring]

private lemma fpZero_even_im_order {m : ℕ} (hm : 1 ≤ m) :
    (∀ k : ℕ, 1 ≤ k → k ≤ m → 0 < (fpZero (2 * m) k).im ∧ (fpZero (2 * m) k).im < 2) ∧
      (∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ < k₂ → k₂ ≤ m →
        (fpZero (2 * m) k₂).im < (fpZero (2 * m) k₁).im) := by
  have hm2 : 1 ≤ 2 * m := by omega
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have him_zero : ∀ k : ℕ, 1 ≤ k → k ≤ m → (fpFixedPoint (2 * m) k).im = 0 :=
    fun k hk1 hkm ↦ im_fpFixedPoint_even hm2 ⟨m, two_mul m⟩ hk1 (by omega)
  have him_eq : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (fpZero (2 * m) k).im = 2 * Real.cos (fpFixedPoint (2 * m) k).re := by
    intro k hk1 hkm
    rw [im_fpZero, him_zero k hk1 hkm, Real.cosh_zero, mul_one]
  have hre_range : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      0 < (fpFixedPoint (2 * m) k).re ∧ (fpFixedPoint (2 * m) k).re < Real.pi / 2 := by
    intro k hk1 hkm
    rcases re_fpFixedPoint_bounds hm2 hk1 (by omega) with ⟨hl, hr⟩
    have hden : (0 : ℝ) < (2 * m : ℕ) + 1 := by positivity
    have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    have hkm' : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
    constructor
    · have hnum : 0 < (k : ℝ) * Real.pi - 1 := by nlinarith
      exact lt_of_lt_of_le (div_pos hnum hden) hl
    · have hnum : (k : ℝ) * Real.pi + 1 ≤ (m : ℝ) * Real.pi + 1 := by nlinarith
      have hmid : ((m : ℝ) * Real.pi + 1) / ((2 * m : ℕ) + 1 : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hden (by norm_num)]
        have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
        push_cast
        nlinarith
      exact lt_of_le_of_lt (hr.trans (div_le_div_of_nonneg_right hnum hden.le)) hmid
  constructor
  · intro k hk1 hkm
    rcases hre_range k hk1 hkm with ⟨h0, hpi2⟩
    refine ⟨?_, ?_⟩
    · rw [him_eq k hk1 hkm]
      exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi2⟩)
    · exact lt_of_abs_lt (fpZero_even_purely_imaginary hm2 ⟨m, two_mul m⟩ hk1 (by omega)).2
  · intro k₁ k₂ hk1 hlt hkm
    rcases hre_range k₁ hk1 (by omega) with ⟨h0₁, hpi2₁⟩
    rcases hre_range k₂ (by omega) hkm with ⟨h0₂, hpi2₂⟩
    rcases re_fpFixedPoint_bounds hm2 (k := k₁) hk1 (by omega) with ⟨_, hr₁⟩
    rcases re_fpFixedPoint_bounds hm2 (k := k₂) (by omega) (by omega) with ⟨hl₂, _⟩
    have hden : (0 : ℝ) < (2 * m : ℕ) + 1 := by positivity
    have hdiff : (1 : ℝ) ≤ (k₂ : ℝ) - k₁ := by
      have : k₁ + 1 ≤ k₂ := hlt
      have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast this
      linarith
    have hnum : (k₁ : ℝ) * Real.pi + 1 < (k₂ : ℝ) * Real.pi - 1 := by nlinarith
    have hre_lt : (fpFixedPoint (2 * m) k₁).re < (fpFixedPoint (2 * m) k₂).re :=
      hr₁.trans_lt ((div_lt_div_of_pos_right hnum hden).trans_le hl₂)
    rw [him_eq k₂ (by omega) hkm, him_eq k₁ hk1 (by omega)]
    have hcos_lt := Real.strictAntiOn_cos
      ⟨h0₁.le, (by linarith : (fpFixedPoint (2 * m) k₁).re ≤ Real.pi)⟩
      ⟨h0₂.le, (by linarith : (fpFixedPoint (2 * m) k₂).re ≤ Real.pi)⟩ hre_lt
    linarith

/-- Purely imaginary four-pair structure and strict imaginary-part ordering of all eight zeros of
`L_8`: `(fpZero 8 k).re = 0`, `fpZero 8 (9 - k) = -fpZero 8 k`, and
`2 > (fpZero 8 1).im > (fpZero 8 2).im > (fpZero 8 3).im > (fpZero 8 4).im > 0`. -/
theorem le8_imaginary_pairs :
    (∀ k : ℕ, 1 ≤ k → k ≤ 8 → (fpZero 8 k).re = 0 ∧ fpZero 8 (9 - k) = -fpZero 8 k) ∧
      2 > (fpZero 8 1).im ∧ (fpZero 8 1).im > (fpZero 8 2).im ∧
      (fpZero 8 2).im > (fpZero 8 3).im ∧ (fpZero 8 3).im > (fpZero 8 4).im ∧
      (fpZero 8 4).im > 0 := by
  have hord := fpZero_even_im_order (m := 4) (by omega)
  rw [show 2 * 4 = 8 from rfl] at hord
  have heven : Even 8 := ⟨4, rfl⟩
  refine ⟨fun k hk1 hk8 ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (fpZero_even_purely_imaginary (by omega : 1 ≤ 8) heven hk1 hk8).1
  · exact fpZero_even_neg (by omega : 1 ≤ 8) heven hk1 hk8
  · exact (hord.1 1 (by omega) (by omega)).2
  · exact hord.2 1 2 (by omega) (by omega) (by omega)
  · exact hord.2 2 3 (by omega) (by omega) (by omega)
  · exact hord.2 3 4 (by omega) (by omega) (by omega)
  · exact (hord.1 4 (by omega) (by omega)).1

/-! ### Higher-Degree Root Distributions (`n = 12`, `47`, `99`) -/

private lemma abs_sinh_im_le_norm_sin (w : ℂ) :
    |Real.sinh w.im| ≤ ‖Complex.sin w‖ := by
  have hsq : Real.sinh w.im ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hsin : Complex.sin w =
        ((Real.sin w.re * Real.cosh w.im : ℝ) : ℂ) +
          ((Real.cos w.re * Real.sinh w.im : ℝ) : ℂ) * Complex.I := by
      have h := Complex.sin_add_mul_I w.re w.im
      rw [Complex.re_add_im] at h
      rw [h]
      push_cast [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_cosh, Complex.ofReal_sinh]
      ring
    rw [hsin, Complex.normSq_add_mul_I]
    have htrig : Real.sin w.re ^ 2 + Real.cos w.re ^ 2 = 1 := Real.sin_sq_add_cos_sq w.re
    have hcosh : Real.cosh w.im ^ 2 = 1 + Real.sinh w.im ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq w.im]
    have hsin_nonneg : 0 ≤ Real.sin w.re ^ 2 := sq_nonneg _
    calc Real.sinh w.im ^ 2
        ≤ Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := le_add_of_nonneg_left hsin_nonneg
      _ = Real.sin w.re ^ 2 + (Real.sin w.re ^ 2 + Real.cos w.re ^ 2) * Real.sinh w.im ^ 2 := by
          rw [htrig, one_mul]
      _ = Real.sin w.re ^ 2 * (1 + Real.sinh w.im ^ 2) +
            Real.cos w.re ^ 2 * Real.sinh w.im ^ 2 := by ring
      _ = (Real.sin w.re * Real.cosh w.im) ^ 2 + (Real.cos w.re * Real.sinh w.im) ^ 2 := by
          rw [← hcosh]
          ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))

private lemma norm_sin_le_cosh_aux (w : ℂ) : ‖Complex.sin w‖ ≤ Real.cosh w.im := by
  have hsq : ‖Complex.sin w‖ ^ 2 ≤ Real.cosh w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hsin : Complex.sin w =
        ((Real.sin w.re * Real.cosh w.im : ℝ) : ℂ) +
          ((Real.cos w.re * Real.sinh w.im : ℝ) : ℂ) * Complex.I := by
      have h := Complex.sin_add_mul_I w.re w.im
      rw [Complex.re_add_im] at h
      rw [h]
      push_cast [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_cosh, Complex.ofReal_sinh]
      ring
    rw [hsin, Complex.normSq_add_mul_I]
    have h1 : Real.sin w.re ^ 2 ≤ 1 := Real.sin_sq_le_one w.re
    have h3 : 0 ≤ Real.sinh w.im ^ 2 := sq_nonneg _
    have htrig : Real.sin w.re ^ 2 + Real.cos w.re ^ 2 = 1 := Real.sin_sq_add_cos_sq w.re
    have hcosh : Real.cosh w.im ^ 2 = 1 + Real.sinh w.im ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq w.im]
    calc (Real.sin w.re * Real.cosh w.im) ^ 2 + (Real.cos w.re * Real.sinh w.im) ^ 2
        = Real.sin w.re ^ 2 * Real.cosh w.im ^ 2 + Real.cos w.re ^ 2 * Real.sinh w.im ^ 2 := by
          ring
      _ = Real.sin w.re ^ 2 * (1 + Real.sinh w.im ^ 2) +
            Real.cos w.re ^ 2 * Real.sinh w.im ^ 2 := by rw [hcosh]
      _ = Real.sin w.re ^ 2 + (Real.sin w.re ^ 2 + Real.cos w.re ^ 2) * Real.sinh w.im ^ 2 := by
          ring
      _ = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by rw [htrig, one_mul]
      _ ≤ 1 + Real.sinh w.im ^ 2 := add_le_add_left h1 _
      _ = Real.cosh w.im ^ 2 := hcosh.symm
  exact (abs_le_of_sq_le_sq' hsq (Real.cosh_pos w.im).le).2

private lemma abs_re_zero_lt_of_forty_seven_le {n : ℕ} (hn47 : 47 ≤ n) {z : ℂ}
    (hz : (Polynomial.leonardoPoly ℂ n).eval z = 0) :
    |z.re| ≤ 2 * Real.sinh (1 / (n + 1 : ℝ)) ∧
      |z.re| < 2 * Real.sinh (1 / (2 * (n + 1 : ℝ))) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨abs_re_le_of_eval_leonardoPoly_eq_zero hn1 hz, ?_⟩
  have hz_img : z ∈ (fpZero n) '' Set.Icc 1 n := by
    rw [← leonardoPoly_zeroSet_eq_image_fpZero hn1]
    exact hz
  rcases hz_img with ⟨k, ⟨hk1, hkn⟩, rfl⟩
  set θ := fpFixedPoint n k
  have hmem : θ ∈ fpDisk n k := fpFixedPoint_mem_fpDisk hn1 hk1 hkn
  have hw_lt : ‖fpLambda n * Complex.sin θ‖ < 1 :=
    (norm_fpLambda_mul_sin_le hn1 k hmem).trans_lt (by norm_num)
  have hsin_eq : Complex.sin ((n + 1 : ℕ) * θ) = fpLambda n * Complex.sin θ :=
    (sin_eq_fpLambda_mul_sin_iff_exists_fpMap n hw_lt).mpr
      ⟨(k : ℤ), (fpMap_fpFixedPoint hn1 hk1 hkn).symm⟩
  have him_disk : |θ.im| ≤ 1 / (n + 1 : ℝ) := by
    rw [mem_fpDisk_iff] at hmem
    have him : |θ.im| = |(θ - fpCenter n k).im| := by
      rw [Complex.sub_im, fpCenter_def]
      have hre : ((k : ℂ) * Real.pi / (n + 1 : ℂ)).im = 0 := by
        rw [show (k : ℂ) * Real.pi / (n + 1 : ℂ) =
          (((k : ℝ) * Real.pi / (n + 1 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
      rw [hre, sub_zero]
    rw [him]
    exact (Complex.abs_im_le_norm _).trans hmem
  have hn48 : (48 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 48 ≤ n + 1)
  have him_48 : |θ.im| ≤ 1 / 48 := him_disk.trans (one_div_le_one_div_of_le (by norm_num) hn48)
  have hcosh_48 : Real.cosh θ.im ≤ 1001 / 1000 := by
    have h1 : Real.cosh θ.im ≤ Real.cosh (1 / 48) := by
      calc Real.cosh θ.im = Real.cosh |θ.im| := (Real.cosh_abs θ.im).symm
        _ ≤ Real.cosh (1 / 48) := Real.cosh_le_cosh.mpr (by simpa using him_48)
    have h2 := two_mul_cosh_le_of_abs_le_one (x := 1 / 48) (by norm_num)
    have hnum : (2 : ℝ) + (1 / 48 : ℝ) ^ 2 + 5 / 48 * (1 / 48 : ℝ) ^ 4 ≤ 2002 / 1000 := by
      norm_num
    linarith
  have hsinh_mul : Real.sinh ((n + 1 : ℝ) * |θ.im|) ≤ 1001 / 2000 := by
    have him_eq : (((n + 1 : ℕ) : ℂ) * θ).im = (n + 1 : ℝ) * θ.im := by
      push_cast
      simp
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : Real.sinh ((n + 1 : ℝ) * |θ.im|) = |Real.sinh (((n + 1 : ℕ) : ℂ) * θ).im| := by
      rw [him_eq, Real.abs_sinh, abs_mul, abs_of_pos hn_pos]
    rw [h1]
    calc |Real.sinh (((n + 1 : ℕ) : ℂ) * θ).im|
        ≤ ‖Complex.sin (((n + 1 : ℕ) : ℂ) * θ)‖ := abs_sinh_im_le_norm_sin _
      _ = ‖fpLambda n * Complex.sin θ‖ := by rw [hsin_eq]
      _ = (1 / 2 : ℝ) * ‖Complex.sin θ‖ := by rw [norm_mul, norm_fpLambda]
      _ ≤ (1 / 2 : ℝ) * Real.cosh θ.im := by gcongr; exact norm_sin_le_cosh_aux θ
      _ ≤ (1 / 2 : ℝ) * (1001 / 1000) := by gcongr
      _ = 1001 / 2000 := by norm_num
  have hsinh_half : (1001 / 2000 : ℝ) < Real.sinh (1 / 2) := by
    have h := le_two_mul_sinh_of_abs_le_one (x := 1 / 2) (by norm_num)
    have hnum : (1001 / 1000 : ℝ) <
        2 * (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 3 / 3 - 5 / 48 * (1 / 2 : ℝ) ^ 4 := by
      norm_num
    linarith
  have harg_lt : (n + 1 : ℝ) * |θ.im| < 1 / 2 :=
    Real.sinh_lt_sinh.mp (hsinh_mul.trans_lt hsinh_half)
  have him_lt : |θ.im| < 1 / (2 * (n + 1 : ℝ)) := by
    rw [lt_div_iff₀' (by positivity)]
    linarith
  rw [re_fpZero, abs_mul, abs_mul, abs_of_pos (by norm_num), Real.abs_sinh]
  have hsin_le : |Real.sin θ.re| ≤ 1 := Real.abs_sin_le_one θ.re
  have hsinh_lt : Real.sinh |θ.im| < Real.sinh (1 / (2 * (n + 1 : ℝ))) :=
    Real.sinh_strictMono him_lt
  calc 2 * |Real.sin θ.re| * Real.sinh |θ.im|
      ≤ 2 * 1 * Real.sinh |θ.im| := by gcongr
    _ = 2 * Real.sinh |θ.im| := by ring
    _ < 2 * Real.sinh (1 / (2 * (n + 1 : ℝ))) := by linarith

/-- Complete zero distribution of `L_{12}`: 12 distinct simple purely imaginary zeros in six
symmetric pairs `fpZero 12 (13 - k) = -fpZero 12 k` with strictly ordered imaginary parts in
`(0, 2)`. -/
theorem le12_root_distribution :
    Set.InjOn (fpZero 12) (Set.Icc 1 12) ∧
      {z : ℂ | (Polynomial.leonardoPoly ℂ 12).eval z = 0} = (fpZero 12) '' Set.Icc 1 12 ∧
      (∀ z : ℂ, (Polynomial.leonardoPoly ℂ 12).eval z = 0 →
        (Polynomial.leonardoPoly ℂ 12).rootMultiplicity z = 1 ∧ z.re = 0 ∧ |z.im| < 2) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 12 → (fpZero 12 k).re = 0 ∧ fpZero 12 (13 - k) = -fpZero 12 k) ∧
      0 < (fpZero 12 6).im ∧ (fpZero 12 6).im < (fpZero 12 5).im ∧
      (fpZero 12 5).im < (fpZero 12 4).im ∧ (fpZero 12 4).im < (fpZero 12 3).im ∧
      (fpZero 12 3).im < (fpZero 12 2).im ∧ (fpZero 12 2).im < (fpZero 12 1).im ∧
      (fpZero 12 1).im < 2 := by
  have hn1 : 1 ≤ 12 := by omega
  have heven : Even 12 := ⟨6, rfl⟩
  have hm : 1 ≤ 6 := by omega
  have hord := fpZero_even_im_order (m := 6) hm
  rw [show 2 * 6 = 12 from rfl] at hord
  refine ⟨fpZero_injOn hn1, leonardoPoly_zeroSet_eq_image_fpZero hn1, ?_, ?_, ?_⟩
  · intro z hz
    have hz6 : (Polynomial.leonardoPoly ℂ (2 * 6)).eval z = 0 := by
      rwa [show 2 * 6 = 12 from rfl]
    rcases even_zero_re_eq_zero_and_abs_im_lt_two hm hz6 with ⟨hre, him⟩
    exact ⟨leonardoPoly_rootMultiplicity_eq_one hn1 hz, hre, him⟩
  · intro k hk1 hk12
    exact ⟨(fpZero_even_purely_imaginary hn1 heven hk1 hk12).1,
      fpZero_even_neg hn1 heven hk1 hk12⟩
  · exact ⟨(hord.1 6 (by omega) (by omega)).1,
      hord.2 5 6 (by omega) (by omega) (by omega),
      hord.2 4 5 (by omega) (by omega) (by omega),
      hord.2 3 4 (by omega) (by omega) (by omega),
      hord.2 2 3 (by omega) (by omega) (by omega),
      hord.2 1 2 (by omega) (by omega) (by omega),
      (hord.1 1 (by omega) (by omega)).2⟩

/-- Complete zero distribution of `L_{47}`: 47 distinct simple zeros consisting of one unique
positive real zero `fpZero 47 24 = (leonardoPosRoot 47 : ℂ)` satisfying
`2 * Real.sinh (Real.log Real.goldenRatio / 48) < leonardoPosRoot 47 < 1 / 48` and 46 nonreal
conjugate-paired zeros, all within the strip `|z.re| ≤ 2 * Real.sinh (1 / 48)` and
`|z.re| < 21 / 1000`. -/
theorem le47_root_distribution :
    Set.InjOn (fpZero 47) (Set.Icc 1 47) ∧
      {z : ℂ | (Polynomial.leonardoPoly ℂ 47).eval z = 0} = (fpZero 47) '' Set.Icc 1 47 ∧
      (∀ z : ℂ, (Polynomial.leonardoPoly ℂ 47).eval z = 0 →
        (Polynomial.leonardoPoly ℂ 47).rootMultiplicity z = 1) ∧
      (∃! x : ℝ, (Polynomial.leonardoPoly ℝ 47).eval x = 0) ∧
      fpZero 47 24 = (leonardoPosRoot 47 : ℂ) ∧
      (2 * Real.sinh (Real.log Real.goldenRatio / 48) < leonardoPosRoot 47 ∧
        leonardoPosRoot 47 < 1 / 48) ∧
      (let remRoots := (Polynomial.leonardoPoly ℂ 47).roots.erase (leonardoPosRoot 47 : ℂ);
        remRoots.card = 46 ∧
          (∀ z ∈ remRoots, z.re ≠ 0 ∧ z.im ≠ 0) ∧
          (∀ z : ℂ, remRoots.count (starRingEnd ℂ z) = remRoots.count z)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 47 → fpZero 47 (48 - k) = starRingEnd ℂ (fpZero 47 k)) ∧
      (∀ z : ℂ, (Polynomial.leonardoPoly ℂ 47).eval z = 0 →
        |z.re| ≤ 2 * Real.sinh (1 / 48) ∧ |z.re| < 21 / 1000) := by
  have hn1 : 1 ≤ 47 := by omega
  have hodd : Odd 47 := ⟨23, rfl⟩
  have huniq : ∃! x : ℝ, (Polynomial.leonardoPoly ℝ 47).eval x = 0 := by
    rw [show (47 : ℕ) = 2 * 23 + 1 from rfl]
    exact odd_real_zero_exists_unique 23
  have hmid : fpZero 47 24 = (leonardoPosRoot 47 : ℂ) := by
    rw [show (24 : ℕ) = (47 + 1) / 2 from rfl]
    exact fpZero_midpoint_eq_leonardoPosRoot hodd
  have hpos_bounds :
      2 * Real.sinh (Real.log Real.goldenRatio / 48) < leonardoPosRoot 47 ∧
        leonardoPosRoot 47 < 1 / 48 := by
    have hlow := two_mul_sinh_log_goldenRatio_div_lt_leonardoPosRoot hodd
    have hhigh := leonardoPosRoot_lt_of_three_le hodd (by omega)
    rw [show ((47 : ℕ) : ℝ) + 1 = 48 by norm_num] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  have hrem := odd_remaining_zeros (m := 23) (by omega)
  rw [show 2 * 23 + 1 = 47 from rfl, show 2 * 23 = 46 from rfl] at hrem
  have hstrip : ∀ z : ℂ, (Polynomial.leonardoPoly ℂ 47).eval z = 0 →
      |z.re| ≤ 2 * Real.sinh (1 / 48) ∧ |z.re| < 21 / 1000 := by
    intro z hz
    rcases abs_re_zero_lt_of_forty_seven_le (n := 47) (by omega) hz with ⟨hle, hlt⟩
    rw [show ((47 : ℕ) : ℝ) + 1 = 48 by norm_num] at hle hlt
    rw [show 2 * (48 : ℝ) = 96 by norm_num] at hlt
    have hsinh_lt : 2 * Real.sinh (1 / 96) < 21 / 1000 := by
      have h := two_mul_sinh_le_of_abs_le_one (x := 1 / 96) (by norm_num)
      have hnum : 2 * (1 / 96 : ℝ) + (1 / 96 : ℝ) ^ 3 / 3 + 5 / 48 * (1 / 96 : ℝ) ^ 4 <
          21 / 1000 := by
        norm_num
      linarith
    exact ⟨hle, hlt.trans hsinh_lt⟩
  exact ⟨fpZero_injOn hn1, leonardoPoly_zeroSet_eq_image_fpZero hn1,
    fun _ hz ↦ leonardoPoly_rootMultiplicity_eq_one hn1 hz, huniq, hmid, hpos_bounds, hrem,
    fun _ hk1 hk47 ↦ fpZero_symm hn1 hk1 hk47, hstrip⟩

/-- Complete zero distribution of `L_{99}`: 99 distinct simple zeros consisting of one unique
positive real zero `fpZero 99 50 = (leonardoPosRoot 99 : ℂ)` satisfying
`2 * Real.sinh (Real.log Real.goldenRatio / 100) < leonardoPosRoot 99 < 1 / 100` and 98 nonreal
conjugate-paired zeros, all within the strip `|z.re| ≤ 2 * Real.sinh (1 / 100)` and
`|z.re| < 11 / 1000`. -/
theorem le99_root_distribution :
    Set.InjOn (fpZero 99) (Set.Icc 1 99) ∧
      {z : ℂ | (Polynomial.leonardoPoly ℂ 99).eval z = 0} = (fpZero 99) '' Set.Icc 1 99 ∧
      (∀ z : ℂ, (Polynomial.leonardoPoly ℂ 99).eval z = 0 →
        (Polynomial.leonardoPoly ℂ 99).rootMultiplicity z = 1) ∧
      (∃! x : ℝ, (Polynomial.leonardoPoly ℝ 99).eval x = 0) ∧
      fpZero 99 50 = (leonardoPosRoot 99 : ℂ) ∧
      (2 * Real.sinh (Real.log Real.goldenRatio / 100) < leonardoPosRoot 99 ∧
        leonardoPosRoot 99 < 1 / 100) ∧
      (let remRoots := (Polynomial.leonardoPoly ℂ 99).roots.erase (leonardoPosRoot 99 : ℂ);
        remRoots.card = 98 ∧
          (∀ z ∈ remRoots, z.re ≠ 0 ∧ z.im ≠ 0) ∧
          (∀ z : ℂ, remRoots.count (starRingEnd ℂ z) = remRoots.count z)) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 99 → fpZero 99 (100 - k) = starRingEnd ℂ (fpZero 99 k)) ∧
      (∀ z : ℂ, (Polynomial.leonardoPoly ℂ 99).eval z = 0 →
        |z.re| ≤ 2 * Real.sinh (1 / 100) ∧ |z.re| < 11 / 1000) := by
  have hn1 : 1 ≤ 99 := by omega
  have hodd : Odd 99 := ⟨49, rfl⟩
  have huniq : ∃! x : ℝ, (Polynomial.leonardoPoly ℝ 99).eval x = 0 := by
    rw [show (99 : ℕ) = 2 * 49 + 1 from rfl]
    exact odd_real_zero_exists_unique 49
  have hmid : fpZero 99 50 = (leonardoPosRoot 99 : ℂ) := by
    rw [show (50 : ℕ) = (99 + 1) / 2 from rfl]
    exact fpZero_midpoint_eq_leonardoPosRoot hodd
  have hpos_bounds :
      2 * Real.sinh (Real.log Real.goldenRatio / 100) < leonardoPosRoot 99 ∧
        leonardoPosRoot 99 < 1 / 100 := by
    have hlow := two_mul_sinh_log_goldenRatio_div_lt_leonardoPosRoot hodd
    have hhigh := leonardoPosRoot_lt_of_three_le hodd (by omega)
    rw [show ((99 : ℕ) : ℝ) + 1 = 100 by norm_num] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  have hrem := odd_remaining_zeros (m := 49) (by omega)
  rw [show 2 * 49 + 1 = 99 from rfl, show 2 * 49 = 98 from rfl] at hrem
  have hstrip : ∀ z : ℂ, (Polynomial.leonardoPoly ℂ 99).eval z = 0 →
      |z.re| ≤ 2 * Real.sinh (1 / 100) ∧ |z.re| < 11 / 1000 := by
    intro z hz
    rcases abs_re_zero_lt_of_forty_seven_le (n := 99) (by omega) hz with ⟨hle, hlt⟩
    rw [show ((99 : ℕ) : ℝ) + 1 = 100 by norm_num] at hle hlt
    rw [show 2 * (100 : ℝ) = 200 by norm_num] at hlt
    have hsinh_lt : 2 * Real.sinh (1 / 200) < 11 / 1000 := by
      have h := two_mul_sinh_le_of_abs_le_one (x := 1 / 200) (by norm_num)
      have hnum : 2 * (1 / 200 : ℝ) + (1 / 200 : ℝ) ^ 3 / 3 + 5 / 48 * (1 / 200 : ℝ) ^ 4 <
          11 / 1000 := by
        norm_num
      linarith
    exact ⟨hle, hlt.trans hsinh_lt⟩
  exact ⟨fpZero_injOn hn1, leonardoPoly_zeroSet_eq_image_fpZero hn1,
    fun _ hz ↦ leonardoPoly_rootMultiplicity_eq_one hn1 hz, huniq, hmid, hpos_bounds, hrem,
    fun _ hk1 hk99 ↦ fpZero_symm hn1 hk1 hk99, hstrip⟩

end Papers.arxiv_2610_14080

end
