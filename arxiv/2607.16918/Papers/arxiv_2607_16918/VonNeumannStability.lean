module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Pingyao Feng, Vadim A.
   Kolotilov, Alexander Kurganov, Vladimir V. Ostapenko, "Novel Adaptive Methods for Hyperbolic
   Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes",
   arXiv:2607.16918, https://arxiv.org/abs/2607.16918v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16918.QuasiLinear1DFlux
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Von Neumann Stability Analysis of Quasi-Linear Odd-Order, Seventh-Order, and Ninth-Order Schemes

This module formalizes the Fourier von Neumann stability analysis of the one-dimensional
three-stage quasi-linear (QL) odd-order schemes of order $r = 2\ell - 1$ applied to the unit-speed
linear advection equation $\psi_t + \psi_x = 0$, together with complete analytical stability and
instability proofs for the seventh-order ($\ell = 4$) and ninth-order ($\ell = 5$) schemes, all
proved under standard Lean axioms.

## Main declarations

* **General Fourier modes, symbols, amplification factor, and eigenfunction action**:
  `fourierMode`, `qlImagSymbol`, `qlFourierDelta`, `qlFourierDelta_eq_neg_sum_exp`,
  `qlFourierTheta`, `qlFourierTheta_eq_neg_pow_sin_half`, `qlAmpFactor`,
  `qlStep1D_id_fourierMode`, `qlFluxStep1D_id_fourierMode`, `iterate_qlStep1D_id_fourierMode`,
  `iterate_qlFluxStep1D_id_fourierMode`, `one_sub_norm_qlAmpFactor_sq`,
  `norm_qlAmpFactor_le_one_iff`.
* **Nyquist-mode damping, optimal artificial viscosity, and discrete sample grid**:
  `qlOptimalB`, `qlOptimalB_eq_inv_two_pow_order_succ`, `qlFourierDelta_pi`, `qlFourierTheta_pi`,
  `qlAmpFactor_pi`, `qlAmpFactor_zero_viscosity_pi`, `norm_qlAmpFactor_zero_viscosity_pi`,
  `qlAmpFactor_pi_eq_zero_iff`, `qlAmpFactor_optimalB_pi`, `IsVonNeumannStable`,
  `mem_Icc_of_isVonNeumannStable`, `neumannSampleAngle`.
* **Seventh-order ($\ell = 4$, $r = 7$) von Neumann stability and instability**:
  `qlFourierDelta_four_eq_exp`, `qlFourierDelta_four_eq`, `qlImagSymbol_four_eq`,
  `qlImagSymbol_four_eq_sin_mul`, `qlFourierTheta_four_eq_exp`, `qlFourierTheta_four_eq`,
  `qlFourierTheta_four_eq_sin_half`, `qlOptimalB_four`, `qlAmpFactor_four_optimal_pi`,
  `norm_qlAmpFactor_four_half_le_one`, `norm_qlAmpFactor_four_half_lt_one`,
  `isVonNeumannStable_four_half_of_mem_Icc`, `norm_qlAmpFactor_four_half_B008_sample20`,
  `not_isVonNeumannStable_four_half_B008`, `norm_qlAmpFactor_four_optimal_le_one`,
  `norm_qlAmpFactor_four_optimal_lt_one`, `isVonNeumannStable_four_optimal_of_mem_Icc`,
  `one_lt_norm_qlAmpFactor_four_one_optimal_sample15`, `not_isVonNeumannStable_four_one_optimal`.
* **Ninth-order ($\ell = 5$, $r = 9$) von Neumann stability and instability**:
  `qlFourierDelta_five_eq_exp`, `qlFourierDelta_five_eq`, `qlImagSymbol_five_eq`,
  `qlImagSymbol_five_eq_sin_mul`, `qlFourierTheta_five_eq_exp`, `qlFourierTheta_five_eq`,
  `qlFourierTheta_five_eq_sin_half`, `qlOptimalB_five`, `qlAmpFactor_five_optimal_pi`,
  `norm_qlAmpFactor_five_half_le_one`, `norm_qlAmpFactor_five_half_lt_one`,
  `isVonNeumannStable_five_half_of_mem_Icc`, `norm_qlAmpFactor_five_half_B0002_sample20`,
  `not_isVonNeumannStable_five_half_B0002`, `norm_qlAmpFactor_five_optimal_le_one`,
  `norm_qlAmpFactor_five_optimal_lt_one`, `isVonNeumannStable_five_optimal_of_mem_Icc`,
  `one_lt_norm_qlAmpFactor_five_one_optimal_sample15`, `not_isVonNeumannStable_five_one_optimal`.

## Source correspondence

`Chu_Feng_Kolotilov_Kurganov_Ostapenko.tex`:
* `\label{sec2b}`, `\label{fig5}`:
  general Fourier mode action, amplification factor, Nyquist optimal viscosity $B_* = 1/256$, and
  seventh-order stability/instability theorems.
* `\label{sec2c}`, and line
  570 ($B_* = 1 / 2^{r + 1}$): general optimal viscosity formula $B_* = 1 / 2^{2\ell}$,
  $B_* = 1/1024$ for $\ell = 5$, and ninth-order stability/instability theorems.

## Formalization Notes

None in the von Neumann stability subsections formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_16918

/-! ### 1. Discrete Fourier Modes, General Symbols, Eigenfunction Action, and Nyquist Damping -/

section GeneralVonNeumann

/-- Discrete spatial Fourier mode $e^{i j \alpha}$ at wavenumber $\alpha \in \mathbb{R}$ and grid
index $j \in \mathbb{Z}$. -/
noncomputable def fourierMode (α : ℝ) (j : ℤ) : ℂ :=
  Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))

lemma fourierMode_def (α : ℝ) (j : ℤ) :
    fourierMode α j = Complex.exp (Complex.I * (j : ℂ) * (α : ℂ)) := rfl

@[simp, grind =] theorem fourierMode_zero_right (α : ℝ) : fourierMode α 0 = 1 := by
  simp [fourierMode]

@[simp, grind =] theorem fourierMode_zero_left (j : ℤ) : fourierMode 0 j = 1 := by
  simp [fourierMode]

/-- Index-shift multiplicative law $e^{i(j+k)\alpha} = e^{ik\alpha} e^{ij\alpha}$ for discrete
Fourier modes. -/
theorem fourierMode_add (α : ℝ) (j k : ℤ) :
    fourierMode α (j + k) = Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) * fourierMode α j := by
  rw [fourierMode, fourierMode, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Negative index-shift law $e^{i(j-k)\alpha} = e^{-ik\alpha} e^{ij\alpha}$ for discrete Fourier
modes. -/
theorem fourierMode_sub (α : ℝ) (j k : ℤ) :
    fourierMode α (j - k) = Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) * fourierMode α j := by
  rw [fourierMode, fourierMode, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Every discrete Fourier mode has unit complex norm $\|e^{i j \alpha}\| = 1$. -/
@[simp, grind =] theorem norm_fourierMode (α : ℝ) (j : ℤ) : ‖fourierMode α j‖ = 1 := by
  rw [fourierMode, show Complex.I * (j : ℂ) * (α : ℂ) = (((j : ℝ) * α : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I ((j : ℝ) * α)

private lemma sin_nat_mul_pi (m : ℕ) : Real.sin ((m : ℝ) * Real.pi) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add_pi, ih, neg_zero]

/-- Real imaginary-part symbol $\mathrm{Im}\,\delta(\alpha) = -2 \sum_{m=1}^\ell a_m \sin(m\alpha)$
of the $(2\ell)$-th order central difference operator. -/
noncomputable def qlImagSymbol (ℓ : ℕ) (α : ℝ) : ℝ :=
  -2 * ∑ m ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ m * Real.sin ((m : ℝ) * α)

lemma qlImagSymbol_def (ℓ : ℕ) (α : ℝ) :
    qlImagSymbol ℓ α = -2 * ∑ m ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ m * Real.sin ((m : ℝ) * α) := rfl

@[simp, grind =] theorem qlImagSymbol_zero (ℓ : ℕ) : qlImagSymbol ℓ 0 = 0 := by
  simp [qlImagSymbol]

theorem qlImagSymbol_neg (ℓ : ℕ) (α : ℝ) : qlImagSymbol ℓ (-α) = -qlImagSymbol ℓ α := by
  simp only [qlImagSymbol, mul_neg, Real.sin_neg, Finset.sum_neg_distrib]

@[simp, grind =] theorem qlImagSymbol_pi (ℓ : ℕ) : qlImagSymbol ℓ Real.pi = 0 := by
  rw [qlImagSymbol, Finset.sum_eq_zero fun m _ ↦ by rw [sin_nat_mul_pi, mul_zero], mul_zero]

@[simp, grind =] theorem qlImagSymbol_two_pi (ℓ : ℕ) : qlImagSymbol ℓ (2 * Real.pi) = 0 := by
  rw [qlImagSymbol, Finset.sum_eq_zero fun m _ ↦ by
    rw [show (m : ℝ) * (2 * Real.pi) = (((2 * m : ℕ) : ℝ) * Real.pi) by push_cast; ring,
      sin_nat_mul_pi, mul_zero], mul_zero]

/-- Purely imaginary Fourier symbol $\delta(\alpha) = i\,\mathrm{qlImagSymbol}(\ell, \alpha)$ of
the negative unscaled central difference stencil. -/
noncomputable def qlFourierDelta (ℓ : ℕ) (α : ℝ) : ℂ :=
  Complex.I * (qlImagSymbol ℓ α : ℂ)

lemma qlFourierDelta_def (ℓ : ℕ) (α : ℝ) :
    qlFourierDelta ℓ α = Complex.I * (qlImagSymbol ℓ α : ℂ) := rfl

@[simp, grind =] theorem qlFourierDelta_zero (ℓ : ℕ) : qlFourierDelta ℓ 0 = 0 := by
  simp [qlFourierDelta]

@[simp, grind =] theorem qlFourierDelta_pi (ℓ : ℕ) : qlFourierDelta ℓ Real.pi = 0 := by
  simp [qlFourierDelta]

@[simp, grind =] theorem qlFourierDelta_two_pi (ℓ : ℕ) : qlFourierDelta ℓ (2 * Real.pi) = 0 := by
  simp [qlFourierDelta]

private lemma exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_neg_I_mul_ofReal (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  rw [show -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
    exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma exp_sub_exp_neg_eq_two_I_sin (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  rw [exp_I_mul_ofReal, exp_neg_I_mul_ofReal]; ring

private lemma exp_add_exp_neg_eq_two_cos (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := by
  rw [exp_I_mul_ofReal, exp_neg_I_mul_ofReal]; ring

private lemma exp_nat_mul_I_add (k : ℕ) (α : ℝ) :
    Complex.exp ((k : ℂ) * Complex.I * (α : ℂ)) + Complex.exp (-(k : ℂ) * Complex.I * (α : ℂ)) =
      2 * (Real.cos ((k : ℝ) * α) : ℂ) := by
  rw [show (k : ℂ) * Complex.I * (α : ℂ) = Complex.I * (((k : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
    show -(k : ℂ) * Complex.I * (α : ℂ) = -Complex.I * (((k : ℝ) * α : ℝ) : ℂ) by push_cast; ring]
  exact exp_add_exp_neg_eq_two_cos ((k : ℝ) * α)

/-- Complex-exponential stencil representation
$\delta(\alpha) = -\sum_{m=1}^\ell a_m (e^{m i \alpha} - e^{-m i \alpha})$ for every $\ell$. -/
theorem qlFourierDelta_eq_neg_sum_exp (ℓ : ℕ) (α : ℝ) :
    qlFourierDelta ℓ α = -∑ m ∈ Finset.Icc 1 ℓ,
      (qlDiffWeight ℓ m : ℂ) *
        (Complex.exp ((m : ℕ) * Complex.I * α) - Complex.exp (-((m : ℕ) * Complex.I * α))) := by
  rw [qlFourierDelta, qlImagSymbol, Complex.ofReal_mul, Complex.ofReal_sum, ← mul_assoc,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.ofReal_mul,
    show (m : ℂ) * Complex.I * (α : ℂ) = Complex.I * (((m : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
    ← neg_mul Complex.I, exp_sub_exp_neg_eq_two_I_sin]
  push_cast; ring

/-- Real Fourier viscosity symbol
$\Theta(\alpha) = -(-1)^\ell \sum_{q=0}^{2\ell} (-1)^q \binom{2\ell}{q} \cos((q - \ell)\alpha)$
associated with the $(2\ell)$-th order artificial-viscosity operator. -/
noncomputable def qlFourierTheta (ℓ : ℕ) (α : ℝ) : ℝ :=
  -(-1 : ℝ) ^ ℓ * ∑ q ∈ Finset.range (2 * ℓ + 1),
    (-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ) * Real.cos (((q : ℝ) - (ℓ : ℝ)) * α)

lemma qlFourierTheta_def (ℓ : ℕ) (α : ℝ) :
    qlFourierTheta ℓ α =
      -(-1 : ℝ) ^ ℓ * ∑ q ∈ Finset.range (2 * ℓ + 1),
        (-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ) * Real.cos (((q : ℝ) - (ℓ : ℝ)) * α) := rfl

private lemma sum_alternating_choose_exp_eq (ℓ : ℕ) (α : ℝ) :
    (∑ q ∈ Finset.range (2 * ℓ + 1), (-1 : ℂ) ^ q * (Nat.choose (2 * ℓ) q : ℂ) *
      Complex.exp (Complex.I * ((q : ℂ) - (ℓ : ℂ)) * (α : ℂ))) =
      ((-1 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ) * Real.sin (α / 2) ^ (2 * ℓ) : ℝ) := by
  let a : ℂ := -Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))
  let b : ℂ := Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ))
  have hbinom : (a + b) ^ (2 * ℓ) = ∑ q ∈ Finset.range (2 * ℓ + 1),
      (-1 : ℂ) ^ q * (Nat.choose (2 * ℓ) q : ℂ) *
        Complex.exp (Complex.I * ((q : ℂ) - (ℓ : ℂ)) * (α : ℂ)) := by
    rw [add_pow]; refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hle : q ≤ 2 * ℓ := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
    have ha : a ^ q = (-1 : ℂ) ^ q * Complex.exp ((q : ℕ) * (Complex.I * ((α / 2 : ℝ) : ℂ))) := by
      dsimp only [a]; rw [neg_pow, ← Complex.exp_nat_mul]
    have hb : b ^ (2 * ℓ - q) =
        Complex.exp ((2 * ℓ - q : ℕ) * (-Complex.I * ((α / 2 : ℝ) : ℂ))) := by
      dsimp only [b]; rw [← Complex.exp_nat_mul]
    rw [ha, hb, mul_assoc ((-1 : ℂ) ^ q), ← Complex.exp_add,
      show (q : ℂ) * (Complex.I * ((α / 2 : ℝ) : ℂ)) +
          ((2 * ℓ - q : ℕ) : ℂ) * (-Complex.I * ((α / 2 : ℝ) : ℂ)) =
        Complex.I * ((q : ℂ) - (ℓ : ℂ)) * (α : ℂ) by rw [Nat.cast_sub hle]; push_cast; ring]; ring
  have hab : a + b = -2 * Complex.I * (Real.sin (α / 2) : ℂ) := by
    dsimp only [a, b]; linear_combination -exp_sub_exp_neg_eq_two_I_sin (α / 2)
  have hpow : (-2 * Complex.I * (Real.sin (α / 2) : ℂ)) ^ (2 * ℓ) =
      ((-1 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ) * Real.sin (α / 2) ^ (2 * ℓ) : ℝ) := by
    rw [pow_mul, show (-2 * Complex.I * (Real.sin (α / 2) : ℂ)) ^ 2 =
        (-1 : ℂ) * (2 : ℂ) ^ 2 * (Real.sin (α / 2) : ℂ) ^ 2 by
      calc (-2 * Complex.I * (Real.sin (α / 2) : ℂ)) ^ 2
          = 4 * Complex.I ^ 2 * (Real.sin (α / 2) : ℂ) ^ 2 := by ring
        _ = (-1 : ℂ) * (2 : ℂ) ^ 2 * (Real.sin (α / 2) : ℂ) ^ 2 := by rw [Complex.I_sq]; ring,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul]; push_cast; rfl
  rw [← hbinom, hab, hpow]

/-- Exact universal half-angle identity $\Theta(\alpha) = -2^{2\ell} \sin^{2\ell}(\alpha / 2)$ for
all stencil half-widths $\ell \in \mathbb{N}$ and wavenumbers $\alpha \in \mathbb{R}$. -/
theorem qlFourierTheta_eq_neg_pow_sin_half (ℓ : ℕ) (α : ℝ) :
    qlFourierTheta ℓ α = -(2 : ℝ) ^ (2 * ℓ) * Real.sin (α / 2) ^ (2 * ℓ) := by
  have hre := congrArg Complex.re (sum_alternating_choose_exp_eq ℓ α)
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  have hterm : ∀ q ∈ Finset.range (2 * ℓ + 1),
      ((-1 : ℂ) ^ q * (Nat.choose (2 * ℓ) q : ℂ) *
        Complex.exp (Complex.I * ((q : ℂ) - (ℓ : ℂ)) * (α : ℂ))).re =
      (-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ) * Real.cos (((q : ℝ) - (ℓ : ℝ)) * α) :=
    fun q _ ↦ by
      have hexp : Complex.exp (Complex.I * ((q : ℂ) - (ℓ : ℂ)) * (α : ℂ)) =
          (Real.cos (((q : ℝ) - (ℓ : ℝ)) * α) : ℂ) +
            (Real.sin (((q : ℝ) - (ℓ : ℝ)) * α) : ℂ) * Complex.I := by
        rw [show Complex.I * ((q : ℂ) - (ℓ : ℂ)) * (α : ℂ) =
          Complex.I * ((((q : ℝ) - (ℓ : ℝ)) * α : ℝ) : ℂ) by push_cast; ring, exp_I_mul_ofReal]
      have hcoef : (-1 : ℂ) ^ q * (Nat.choose (2 * ℓ) q : ℂ) =
          (((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcoef, hexp, show (((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ) : ℝ) : ℂ) *
            ((Real.cos (((q : ℝ) - (ℓ : ℝ)) * α) : ℂ) +
              (Real.sin (((q : ℝ) - (ℓ : ℝ)) * α) : ℂ) * Complex.I) =
          (((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ) *
              Real.cos (((q : ℝ) - (ℓ : ℝ)) * α) : ℝ) : ℂ) +
            (((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ) *
              Real.sin (((q : ℝ) - (ℓ : ℝ)) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  rw [Finset.sum_congr rfl hterm] at hre
  have hsign : (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ ℓ = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [qlFourierTheta, hre]
  linear_combination -(2 : ℝ) ^ (2 * ℓ) * Real.sin (α / 2) ^ (2 * ℓ) * hsign

theorem qlFourierTheta_nonpos (ℓ : ℕ) (α : ℝ) : qlFourierTheta ℓ α ≤ 0 := by
  rw [qlFourierTheta_eq_neg_pow_sin_half, neg_mul, neg_nonpos, pow_mul (Real.sin (α / 2)) 2 ℓ]
  positivity

@[simp, grind =] theorem qlFourierTheta_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : qlFourierTheta ℓ 0 = 0 := by
  rw [qlFourierTheta_eq_neg_pow_sin_half, zero_div, Real.sin_zero,
    zero_pow (by omega : 2 * ℓ ≠ 0), mul_zero]

@[simp, grind =] theorem qlFourierTheta_two_pi {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    qlFourierTheta ℓ (2 * Real.pi) = 0 := by
  rw [qlFourierTheta_eq_neg_pow_sin_half, show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi,
    zero_pow (by omega : 2 * ℓ ≠ 0), mul_zero]

/-- Von Neumann amplification factor
$g(\lambda, B, \alpha) = \frac{1}{3} + \frac{2}{3}(1 + \lambda \delta(\alpha))
(1 + \frac{1}{2}\lambda \delta(\alpha) + \frac{1}{4}\lambda^2 \delta(\alpha)^2) + B\Theta(\alpha)$
of the one-dimensional quasi-linear $(2\ell - 1)$-th order scheme. -/
noncomputable def qlAmpFactor (ℓ : ℕ) (lam B α : ℝ) : ℂ :=
  (1 / 3 : ℂ) + (2 / 3 : ℂ) * (1 + (lam : ℂ) * qlFourierDelta ℓ α) *
    (1 + (1 / 2 : ℂ) * (lam : ℂ) * qlFourierDelta ℓ α +
      (1 / 4 : ℂ) * (lam : ℂ) ^ 2 * qlFourierDelta ℓ α ^ 2) + (B * qlFourierTheta ℓ α : ℂ)

lemma qlAmpFactor_def (ℓ : ℕ) (lam B α : ℝ) :
    qlAmpFactor ℓ lam B α =
      (1 / 3 : ℂ) + (2 / 3 : ℂ) * (1 + (lam : ℂ) * qlFourierDelta ℓ α) *
        (1 + (1 / 2 : ℂ) * (lam : ℂ) * qlFourierDelta ℓ α +
          (1 / 4 : ℂ) * (lam : ℂ) ^ 2 * qlFourierDelta ℓ α ^ 2) + (B * qlFourierTheta ℓ α : ℂ) :=
  rfl

private lemma qlCentralFluxDeriv_id_mul_fourierMode (ℓ : ℕ) (dx : ℝ) (c : ℂ) (α : ℝ) (j : ℤ) :
    qlCentralFluxDeriv ℓ dx (id : ℂ → ℂ) (fun k ↦ c * fourierMode α k) j =
      -(dx⁻¹ : ℂ) * qlFourierDelta ℓ α * (c * fourierMode α j) := by
  rw [qlCentralFluxDeriv_def, Complex.real_smul, qlFourierDelta_eq_neg_sum_exp]
  simp only [id_eq, Complex.real_smul]
  have hsum : ∑ i ∈ Finset.Icc 1 ℓ, (qlDiffWeight ℓ i : ℂ) *
        (c * fourierMode α (j + (i : ℤ)) - c * fourierMode α (j - (i : ℤ))) =
      (∑ m ∈ Finset.Icc 1 ℓ, (qlDiffWeight ℓ m : ℂ) *
        (Complex.exp ((m : ℕ) * Complex.I * (α : ℂ)) -
          Complex.exp (-((m : ℕ) * Complex.I * (α : ℂ))))) * (c * fourierMode α j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fourierMode_add, fourierMode_sub, Int.cast_natCast,
      show Complex.I * (m : ℂ) * (α : ℂ) = (m : ℂ) * Complex.I * (α : ℂ) by ring,
      show -Complex.I * (m : ℂ) * (α : ℂ) = -((m : ℂ) * Complex.I * (α : ℂ)) by ring]; ring
  rw [hsum]; push_cast; ring

private lemma qlViscosityDiff_mul_fourierMode (ℓ : ℕ) (dx : ℝ) (c : ℂ) (α : ℝ) (j : ℤ) :
    qlViscosityDiff ℓ dx (fun k ↦ c * fourierMode α k) j =
      ((dx ^ (2 * ℓ))⁻¹ : ℂ) * (-(-1 : ℂ) ^ ℓ * (qlFourierTheta ℓ α : ℂ)) *
        (c * fourierMode α j) := by
  rw [qlViscosityDiff_def, Complex.real_smul]; simp only [Complex.real_smul]
  have hsum : ∑ q ∈ Finset.range (2 * ℓ + 1),
        (((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ) : ℝ) : ℂ) *
          (c * fourierMode α (j + (q : ℤ) - (ℓ : ℤ))) =
      (∑ q ∈ Finset.range (2 * ℓ + 1), (-1 : ℂ) ^ q * (Nat.choose (2 * ℓ) q : ℂ) *
        Complex.exp (Complex.I * ((q : ℂ) - (ℓ : ℂ)) * (α : ℂ))) * (c * fourierMode α j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show j + (q : ℤ) - (ℓ : ℤ) = j + ((q : ℤ) - (ℓ : ℤ)) by ring, fourierMode_add]
    push_cast; ring
  have htheta : (∑ q ∈ Finset.range (2 * ℓ + 1), (-1 : ℂ) ^ q * (Nat.choose (2 * ℓ) q : ℂ) *
      Complex.exp (Complex.I * ((q : ℂ) - (ℓ : ℂ)) * (α : ℂ))) =
      -(-1 : ℂ) ^ ℓ * (qlFourierTheta ℓ α : ℂ) := by
    rw [sum_alternating_choose_exp_eq, qlFourierTheta_eq_neg_pow_sin_half]; push_cast; ring
  rw [hsum, htheta]; push_cast; ring

private lemma qlStep1D_id_mul_fourierMode (ℓ : ℕ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (B : ℝ) (c : ℂ) (α : ℝ) (j : ℤ) :
    qlStep1D ℓ dt dx B (id : ℂ → ℂ) (fun k ↦ c * fourierMode α k) j =
      qlAmpFactor ℓ (dt / dx) B α * (c * fourierMode α j) := by
  have hI : qlStageI1D ℓ dt dx (id : ℂ → ℂ) (fun k ↦ c * fourierMode α k) =
      fun k ↦ ((1 + ((dt / dx : ℝ) : ℂ) * qlFourierDelta ℓ α) * c) * fourierMode α k := by
    ext k; rw [qlStageI1D_def, qlCentralFluxDeriv_id_mul_fourierMode, Complex.real_smul]
    push_cast; rw [div_eq_mul_inv]; ring
  have hII : qlStageII1D ℓ dt dx (id : ℂ → ℂ) (fun k ↦ c * fourierMode α k) =
      fun k ↦ ((1 + (1 / 2 : ℂ) * ((dt / dx : ℝ) : ℂ) * qlFourierDelta ℓ α +
        (1 / 4 : ℂ) * ((dt / dx : ℝ) : ℂ) ^ 2 * qlFourierDelta ℓ α ^ 2) * c) *
          fourierMode α k := by
    ext k; rw [qlStageII1D_def, hI, qlCentralFluxDeriv_id_mul_fourierMode]
    simp only [Complex.real_smul]; push_cast; rw [div_eq_mul_inv]; ring
  rw [qlStep1D_def, hII, qlCentralFluxDeriv_id_mul_fourierMode, qlViscosityDiff_mul_fourierMode]
  simp only [Complex.real_smul, qlAmpFactor_def]
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hdxC : (dx : ℂ) ^ (2 * ℓ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hdx)
  have hsign : (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ ℓ = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  push_cast
  have hvisc : (dt : ℂ) * ((-1 : ℂ) ^ ℓ * (3 * (dx : ℂ) ^ (2 * ℓ) / (2 * (dt : ℂ))) * (B : ℂ) *
        (((dx : ℂ) ^ (2 * ℓ))⁻¹ * (-(-1 : ℂ) ^ ℓ * (qlFourierTheta ℓ α : ℂ)) *
          (c * fourierMode α j))) =
      -(3 / 2 : ℂ) * (B : ℂ) * (qlFourierTheta ℓ α : ℂ) * (c * fourierMode α j) := by
    calc (dt : ℂ) * ((-1 : ℂ) ^ ℓ * (3 * (dx : ℂ) ^ (2 * ℓ) / (2 * (dt : ℂ))) * (B : ℂ) *
            (((dx : ℂ) ^ (2 * ℓ))⁻¹ * (-(-1 : ℂ) ^ ℓ * (qlFourierTheta ℓ α : ℂ)) *
              (c * fourierMode α j)))
        = -((-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ ℓ) *
            ((3 * (dt : ℂ) * (dx : ℂ) ^ (2 * ℓ)) / (2 * (dt : ℂ) * (dx : ℂ) ^ (2 * ℓ))) *
              (B : ℂ) * (qlFourierTheta ℓ α : ℂ) * (c * fourierMode α j) := by
            field_simp [hdtC, hdxC]
      _ = -(3 / 2 : ℂ) * (B : ℂ) * (qlFourierTheta ℓ α : ℂ) * (c * fourierMode α j) := by
            rw [hsign]; field_simp [hdtC, hdxC]
  rw [mul_add (dt : ℂ), hvisc, div_eq_mul_inv (dt : ℂ) (dx : ℂ)]; ring

/-- Exact Fourier eigenfunction theorem for `qlStep1D`: for unit-speed linear advection `F = id`,
applying one step of the quasi-linear scheme to $e^{i j \alpha}$ multiplies it by the amplification
factor $g(\Delta t / \Delta x, B, \alpha)$. -/
theorem qlStep1D_id_fourierMode (ℓ : ℕ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (B α : ℝ) (j : ℤ) :
    qlStep1D ℓ dt dx B (id : ℂ → ℂ) (fourierMode α) j =
      qlAmpFactor ℓ (dt / dx) B α * fourierMode α j := by
  simpa only [one_mul] using qlStep1D_id_mul_fourierMode ℓ hdt hdx B 1 α j

/-- Exact Fourier eigenfunction theorem for the conservative flux-difference update `qlFluxStep1D`:
for $\ell \ge 1$ and $\lambda \neq 0$, applying `qlFluxStep1D` with `F = id` to $e^{i j \alpha}$
multiplies it by $g(\lambda, B, \alpha)$. -/
theorem qlFluxStep1D_id_fourierMode {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {lam : ℝ} (hlam : lam ≠ 0)
    (B α : ℝ) (j : ℤ) :
    qlFluxStep1D ℓ B lam (id : ℂ → ℂ) (fourierMode α) j =
      qlAmpFactor ℓ lam B α * fourierMode α j := by
  have heq := congrFun (qlFluxStep1D_eq_qlStep1D hℓ hlam one_ne_zero B (id : ℂ → ℂ) (fourierMode α))
    j
  rw [div_one] at heq
  rw [heq, qlStep1D_id_fourierMode ℓ hlam one_ne_zero B α j, div_one]

/-- Iterating $n$ steps of `qlStep1D` on $e^{i j \alpha}$ yields the exact plane-wave solution
$\psi_j^n = g(\Delta t / \Delta x, B, \alpha)^n e^{i j \alpha}$. -/
theorem iterate_qlStep1D_id_fourierMode (ℓ : ℕ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (B α : ℝ) (n : ℕ) (j : ℤ) :
    ((qlStep1D ℓ dt dx B (id : ℂ → ℂ))^[n] (fourierMode α)) j =
      qlAmpFactor ℓ (dt / dx) B α ^ n * fourierMode α j := by
  have hiter : ∀ m : ℕ, (qlStep1D ℓ dt dx B (id : ℂ → ℂ))^[m] (fourierMode α) =
      fun k ↦ qlAmpFactor ℓ (dt / dx) B α ^ m * fourierMode α k := fun m ↦ by
    induction m with
    | zero => ext k; simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      ext k; rw [qlStep1D_id_mul_fourierMode ℓ hdt hdx B _ α k, pow_succ']; ring
  rw [hiter n]

/-- Iterating $n$ steps of `qlFluxStep1D` on $e^{i j \alpha}$ yields the exact plane-wave solution
$\psi_j^n = g(\lambda, B, \alpha)^n e^{i j \alpha}$. -/
theorem iterate_qlFluxStep1D_id_fourierMode {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {lam : ℝ} (hlam : lam ≠ 0)
    (B α : ℝ) (n : ℕ) (j : ℤ) :
    ((qlFluxStep1D ℓ B lam (id : ℂ → ℂ))^[n] (fourierMode α)) j =
      qlAmpFactor ℓ lam B α ^ n * fourierMode α j := by
  have hstep : qlFluxStep1D ℓ B lam (id : ℂ → ℂ) = qlStep1D ℓ lam 1 B (id : ℂ → ℂ) := by
    ext U k
    simpa only [div_one] using
      congrFun (qlFluxStep1D_eq_qlStep1D hℓ hlam one_ne_zero B (id : ℂ → ℂ) U) k
  rw [hstep, iterate_qlStep1D_id_fourierMode ℓ hlam one_ne_zero B α n j, div_one]

/-- Optimal artificial-viscosity coefficient $B_* = 1 / 2^{2\ell}$ annihilating the Nyquist grid
oscillation mode $\alpha = \pi$. -/
noncomputable def qlOptimalB (ℓ : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (2 * ℓ)

lemma qlOptimalB_def (ℓ : ℕ) : qlOptimalB ℓ = 1 / (2 : ℝ) ^ (2 * ℓ) := rfl

theorem qlOptimalB_pos (ℓ : ℕ) : 0 < qlOptimalB ℓ := by rw [qlOptimalB]; positivity

/-- For spatial odd accuracy order $r = 2\ell - 1$ ($\ell \ge 1$), the optimal viscosity satisfies
$B_* = 1 / 2^{r + 1}$. -/
theorem qlOptimalB_eq_inv_two_pow_order_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    qlOptimalB ℓ = 1 / (2 : ℝ) ^ ((2 * ℓ - 1) + 1) := by
  rw [qlOptimalB, show (2 * ℓ - 1) + 1 = 2 * ℓ by omega]

/-- At the Nyquist frequency $\alpha = \pi$, the viscosity symbol attains its global minimum
$\Theta(\pi) = -2^{2\ell}$. -/
@[simp, grind =] theorem qlFourierTheta_pi (ℓ : ℕ) :
    qlFourierTheta ℓ Real.pi = -(2 : ℝ) ^ (2 * ℓ) := by
  rw [qlFourierTheta_eq_neg_pow_sin_half, Real.sin_pi_div_two, one_pow, mul_one]

/-- Exact evaluation of the amplification factor at the Nyquist mode $\alpha = \pi$:
$g(\lambda, B, \pi) = 1 - B \cdot 2^{2\ell}$, independent of the Courant number $\lambda$. -/
theorem qlAmpFactor_pi (ℓ : ℕ) (lam B : ℝ) :
    qlAmpFactor ℓ lam B Real.pi = ((1 - B * (2 : ℝ) ^ (2 * ℓ) : ℝ) : ℂ) := by
  rw [qlAmpFactor, qlFourierDelta_pi, qlFourierTheta_pi]; push_cast; ring

/-- Without artificial viscosity ($B = 0$), the Nyquist mode $\alpha = \pi$ is completely undamped:
$g(\lambda, 0, \pi) = 1$. -/
@[simp, grind =] theorem qlAmpFactor_zero_viscosity_pi (ℓ : ℕ) (lam : ℝ) :
    qlAmpFactor ℓ lam 0 Real.pi = 1 := by
  rw [qlAmpFactor_pi, zero_mul, sub_zero, Complex.ofReal_one]

/-- Without artificial viscosity ($B = 0$), the Nyquist amplification factor has unit modulus
$\|g(\lambda, 0, \pi)\| = 1$. -/
@[grind =] theorem norm_qlAmpFactor_zero_viscosity_pi (ℓ : ℕ) (lam : ℝ) :
    ‖qlAmpFactor ℓ lam 0 Real.pi‖ = 1 := by
  rw [qlAmpFactor_zero_viscosity_pi, norm_one]

/-- Unique optimal artificial viscosity theorem: the Nyquist mode $\alpha = \pi$ is completely
annihilated ($g(\lambda, B, \pi) = 0$) if and only if $B = B_* = 1 / 2^{2\ell}$, independent of
$\lambda$. -/
theorem qlAmpFactor_pi_eq_zero_iff (ℓ : ℕ) (lam B : ℝ) :
    qlAmpFactor ℓ lam B Real.pi = 0 ↔ B = qlOptimalB ℓ := by
  rw [qlAmpFactor_pi, Complex.ofReal_eq_zero, qlOptimalB]
  have hpow : (2 : ℝ) ^ (2 * ℓ) ≠ 0 := by positivity
  exact ⟨fun h ↦ (eq_div_iff hpow).mpr (by linarith),
    fun h ↦ by rw [h, div_mul_cancel₀ 1 hpow, sub_self]⟩

@[simp, grind =] theorem qlAmpFactor_optimalB_pi (ℓ : ℕ) (lam : ℝ) :
    qlAmpFactor ℓ lam (qlOptimalB ℓ) Real.pi = 0 :=
  (qlAmpFactor_pi_eq_zero_iff ℓ lam (qlOptimalB ℓ)).mpr rfl

private lemma qlAmpFactor_eq_re_add_im_mul_I (ℓ : ℕ) (lam B α : ℝ) :
    let σ : ℝ := lam * qlImagSymbol ℓ α
    qlAmpFactor ℓ lam B α =
      ((1 - (1 / 2 : ℝ) * σ ^ 2 + B * qlFourierTheta ℓ α : ℝ) : ℂ) +
        ((σ - (1 / 6 : ℝ) * σ ^ 3 : ℝ) : ℂ) * Complex.I := by
  intro σ
  have hz : (lam : ℂ) * qlFourierDelta ℓ α = (σ : ℂ) * Complex.I := by
    dsimp only [σ]; rw [qlFourierDelta]; push_cast; ring
  rw [qlAmpFactor, hz,
    show (1 / 2 : ℂ) * (lam : ℂ) * qlFourierDelta ℓ α = (1 / 2 : ℂ) * ((σ : ℂ) * Complex.I) by
      rw [← hz]; ring,
    show (1 / 4 : ℂ) * (lam : ℂ) ^ 2 * qlFourierDelta ℓ α ^ 2 =
        (1 / 4 : ℂ) * ((σ : ℂ) * Complex.I) ^ 2 by rw [← hz]; ring]
  calc (1 / 3 : ℂ) + (2 / 3 : ℂ) * (1 + (σ : ℂ) * Complex.I) *
          (1 + (1 / 2 : ℂ) * ((σ : ℂ) * Complex.I) + (1 / 4 : ℂ) * ((σ : ℂ) * Complex.I) ^ 2) +
          (B * qlFourierTheta ℓ α : ℂ)
      = (1 / 3 : ℂ) + (2 / 3 : ℂ) *
          (1 + (3 / 2 : ℂ) * (σ : ℂ) * Complex.I + (3 / 4 : ℂ) * (σ : ℂ) ^ 2 * Complex.I ^ 2 +
            (1 / 4 : ℂ) * (σ : ℂ) ^ 3 * Complex.I ^ 2 * Complex.I) +
          (B * qlFourierTheta ℓ α : ℂ) := by ring
    _ = ((1 - (1 / 2 : ℝ) * σ ^ 2 + B * qlFourierTheta ℓ α : ℝ) : ℂ) +
          ((σ - (1 / 6 : ℝ) * σ ^ 3 : ℝ) : ℂ) * Complex.I := by
        rw [Complex.I_sq]; push_cast; ring

/-- Real part of the amplification factor:
$\mathrm{Re}\,g(\lambda, B, \alpha) = 1 - \frac{1}{2}\lambda^2 (\mathrm{Im}\,\delta(\alpha))^2
+ B\Theta(\alpha)$. -/
theorem qlAmpFactor_re (ℓ : ℕ) (lam B α : ℝ) :
    (qlAmpFactor ℓ lam B α).re =
      1 - (1 / 2 : ℝ) * (lam ^ 2 * qlImagSymbol ℓ α ^ 2) + B * qlFourierTheta ℓ α := by
  rw [qlAmpFactor_eq_re_add_im_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
    add_zero]
  ring

/-- Imaginary part of the amplification factor:
$\mathrm{Im}\,g(\lambda, B, \alpha) = \lambda\,\mathrm{Im}\,\delta(\alpha)
- \frac{1}{6}\lambda^3 (\mathrm{Im}\,\delta(\alpha))^3$. -/
theorem qlAmpFactor_im (ℓ : ℕ) (lam B α : ℝ) :
    (qlAmpFactor ℓ lam B α).im =
      lam * qlImagSymbol ℓ α - (1 / 6 : ℝ) * (lam * qlImagSymbol ℓ α) ^ 3 := by
  rw [qlAmpFactor_eq_re_add_im_mul_I, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]

/-- Exact unit-disk defect identity for the three-stage RK3 + viscosity amplification factor:
setting $s = \lambda^2 (\mathrm{Im}\,\delta(\alpha))^2$ and $D = -B\Theta(\alpha)$,
$1 - \|g(\lambda, B, \alpha)\|^2 = \frac{s^2 (3 - s)}{36} + D (2 - s - D)$. -/
theorem one_sub_norm_qlAmpFactor_sq (ℓ : ℕ) (lam B α : ℝ) :
    let s : ℝ := lam ^ 2 * qlImagSymbol ℓ α ^ 2
    let D : ℝ := -B * qlFourierTheta ℓ α
    1 - ‖qlAmpFactor ℓ lam B α‖ ^ 2 = s ^ 2 * (3 - s) / 36 + D * (2 - s - D) := by
  intro s D
  rw [Complex.sq_norm, Complex.normSq_apply, qlAmpFactor_re, qlAmpFactor_im]
  dsimp only [s, D]; ring

/-- Equivalence between unit-disk amplification bound $\|g\| \le 1$ and nonnegativity of
$1 - \|g\|^2$. -/
theorem norm_qlAmpFactor_le_one_iff (ℓ : ℕ) (lam B α : ℝ) :
    ‖qlAmpFactor ℓ lam B α‖ ≤ 1 ↔ 0 ≤ 1 - ‖qlAmpFactor ℓ lam B α‖ ^ 2 := by
  have hnn : 0 ≤ ‖qlAmpFactor ℓ lam B α‖ := norm_nonneg _
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Equivalence between strict interior damping $\|g\| < 1$ and strict positivity of
$1 - \|g\|^2$. -/
theorem norm_qlAmpFactor_lt_one_iff (ℓ : ℕ) (lam B α : ℝ) :
    ‖qlAmpFactor ℓ lam B α‖ < 1 ↔ 0 < 1 - ‖qlAmpFactor ℓ lam B α‖ ^ 2 := by
  have hnn : 0 ≤ ‖qlAmpFactor ℓ lam B α‖ := norm_nonneg _
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Von Neumann linear stability predicate $\|g(\lambda, B, \alpha)\| \le 1$ for all wavenumbers
$\alpha \in [0, 2\pi]$. -/
def IsVonNeumannStable (ℓ : ℕ) (lam B : ℝ) : Prop :=
  ∀ α ∈ Set.Icc 0 (2 * Real.pi), ‖qlAmpFactor ℓ lam B α‖ ≤ 1

lemma isVonNeumannStable_def (ℓ : ℕ) (lam B : ℝ) :
    IsVonNeumannStable ℓ lam B =
      (∀ α ∈ Set.Icc 0 (2 * Real.pi), ‖qlAmpFactor ℓ lam B α‖ ≤ 1) := rfl

@[simp, grind =] theorem isVonNeumannStable_iff {ℓ : ℕ} {lam B : ℝ} :
    IsVonNeumannStable ℓ lam B ↔
      ∀ α ∈ Set.Icc 0 (2 * Real.pi), ‖qlAmpFactor ℓ lam B α‖ ≤ 1 := Iff.rfl

/-- Under von Neumann stability, $n$-step time iteration of `qlStep1D` never amplifies the norm of
any Fourier mode $\alpha \in [0, 2\pi]$. -/
theorem norm_iterate_qlStep1D_fourierMode_le_one {ℓ : ℕ} {dt dx B : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) (hstab : IsVonNeumannStable ℓ (dt / dx) B)
    {α : ℝ} (hα : α ∈ Set.Icc 0 (2 * Real.pi)) (n : ℕ) (j : ℤ) :
    ‖((qlStep1D ℓ dt dx B (id : ℂ → ℂ))^[n] (fourierMode α)) j‖ ≤ 1 := by
  rw [iterate_qlStep1D_id_fourierMode ℓ hdt hdx B α n j, norm_mul, norm_pow, norm_fourierMode,
    mul_one]
  exact pow_le_one₀ (norm_nonneg _) (hstab α hα)

/-- Necessary Nyquist viscosity interval for von Neumann stability: if the scheme is stable at
Courant number $\lambda$, then $0 \le B \le 2 / 2^{2\ell}$. -/
theorem mem_Icc_of_isVonNeumannStable {ℓ : ℕ} {lam B : ℝ}
    (h : IsVonNeumannStable ℓ lam B) :
    B ∈ Set.Icc 0 (2 / (2 : ℝ) ^ (2 * ℓ)) := by
  have hpi := h Real.pi ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩
  rw [qlAmpFactor_pi, Complex.norm_real, Real.norm_eq_abs, abs_le] at hpi
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * ℓ) := by positivity
  refine ⟨?_, (le_div_iff₀ hpow).mpr (by linarith [hpi.1])⟩
  by_contra hB
  linarith [hpi.2, mul_neg_of_neg_of_pos (lt_of_not_ge hB) hpow]

/-- Discrete 41-point sample wavenumber grid $\alpha_k = \pi k / 20$ ($0 \le k \le 40$) spanning
$[0, 2\pi]$. -/
noncomputable def neumannSampleAngle (k : ℕ) : ℝ :=
  Real.pi * (k : ℝ) / 20

lemma neumannSampleAngle_def (k : ℕ) : neumannSampleAngle k = Real.pi * (k : ℝ) / 20 := rfl

@[simp, grind =] theorem neumannSampleAngle_zero : neumannSampleAngle 0 = 0 := by
  simp [neumannSampleAngle]

@[simp, grind =] theorem neumannSampleAngle_fifteen :
    neumannSampleAngle 15 = 3 * Real.pi / 4 := by
  rw [neumannSampleAngle]; norm_num; ring

@[simp, grind =] theorem neumannSampleAngle_twenty : neumannSampleAngle 20 = Real.pi := by
  rw [neumannSampleAngle]; norm_num

@[simp, grind =] theorem neumannSampleAngle_forty : neumannSampleAngle 40 = 2 * Real.pi := by
  rw [neumannSampleAngle]; norm_num; ring

theorem neumannSampleAngle_mem_Icc {k : ℕ} (hk : k ≤ 40) :
    neumannSampleAngle k ∈ Set.Icc 0 (2 * Real.pi) := by
  have hk_le : (k : ℝ) ≤ 40 := by exact_mod_cast hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [neumannSampleAngle]
  exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hk_le (le_of_lt Real.pi_pos)]⟩

private lemma not_isVonNeumannStable_of_sample {ℓ k : ℕ} {lam B : ℝ} (hk : k ≤ 40)
    (hgt : 1 < ‖qlAmpFactor ℓ lam B (neumannSampleAngle k)‖) :
    ¬ IsVonNeumannStable ℓ lam B := fun hstab ↦
  not_le_of_gt hgt (hstab (neumannSampleAngle k) (neumannSampleAngle_mem_Icc hk))

private lemma amp_defect_cubic_id (s D : ℝ) :
    let u : ℝ := 12 / 5 - s - (3 / 2 : ℝ) * D
    let v : ℝ := 2 - s
    let w : ℝ := s + D - 2
    s ^ 2 * (3 - s) / 36 + D * (2 - s - D) =
      (125 / 72 : ℝ) * u ^ 3 + (125 / 48 : ℝ) * u ^ 2 * v + (125 / 16 : ℝ) * u ^ 2 * w +
        (35 / 32 : ℝ) * u * v ^ 2 + (85 / 16 : ℝ) * u * v * w + (295 / 32 : ℝ) * u * w ^ 2 +
        (9 / 64 : ℝ) * v ^ 3 + (25 / 64 : ℝ) * v ^ 2 * w + (55 / 64 : ℝ) * v * w ^ 2 +
        (135 / 64 : ℝ) * w ^ 3 := by intros; ring

private lemma amp_defect_nonneg_of_bounds {s D : ℝ}
    (hs2 : s ≤ 2) (hD0 : 0 ≤ D) (hu : s + (3 / 2 : ℝ) * D ≤ 12 / 5) :
    0 ≤ s ^ 2 * (3 - s) / 36 + D * (2 - s - D) := by
  by_cases hw : 0 ≤ 2 - s - D
  · have h3 : 0 ≤ 3 - s := by linarith
    positivity
  · have hu0 : 0 ≤ 12 / 5 - s - (3 / 2 : ℝ) * D := by linarith
    have hv0 : 0 ≤ 2 - s := by linarith
    have hw0 : 0 ≤ s + D - 2 := by linarith
    rw [amp_defect_cubic_id]; positivity

private lemma amp_defect_pos_of_bounds {s D : ℝ}
    (hs2 : s ≤ 2) (hD_pos : 0 < D) (hD1 : D ≤ 1) (hu : s + (3 / 2 : ℝ) * D ≤ 12 / 5) :
    0 < s ^ 2 * (3 - s) / 36 + D * (2 - s - D) := by
  rcases lt_trichotomy (2 - s - D) 0 with hneg | hzero | hpos
  · let u : ℝ := 12 / 5 - s - (3 / 2 : ℝ) * D
    let v : ℝ := 2 - s
    let w : ℝ := s + D - 2
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hw_pos : 0 < w := by dsimp only [w]; linarith
    have hw3 : 0 < (135 / 64 : ℝ) * w ^ 3 := by positivity
    have hrest : 0 ≤ (125 / 72 : ℝ) * u ^ 3 + (125 / 48 : ℝ) * u ^ 2 * v +
        (125 / 16 : ℝ) * u ^ 2 * w + (35 / 32 : ℝ) * u * v ^ 2 + (85 / 16 : ℝ) * u * v * w +
        (295 / 32 : ℝ) * u * w ^ 2 + (9 / 64 : ℝ) * v ^ 3 + (25 / 64 : ℝ) * v ^ 2 * w +
        (55 / 64 : ℝ) * v * w ^ 2 := by positivity
    rw [amp_defect_cubic_id]; dsimp only [u, v, w] at hw3 hrest; linarith
  · have hs1 : 1 ≤ s := by linarith [hD1]
    have h3 : 1 ≤ 3 - s := by linarith
    rw [hzero, mul_zero, add_zero]; positivity
  · have h3 : 0 ≤ 3 - s := by linarith
    have ht1 : 0 ≤ s ^ 2 * (3 - s) / 36 := by positivity
    linarith [mul_pos hD_pos hpos]

private lemma cos_eq_one_sub_two_sin_half_sq (α : ℝ) :
    Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
  have h2 : α = 2 * (α / 2) := by ring
  conv_lhs => rw [h2]
  rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (α / 2)]

private lemma sin_sq_eq_four_sin_half_sq_mul (α : ℝ) :
    Real.sin α ^ 2 = 4 * Real.sin (α / 2) ^ 2 * (1 - Real.sin (α / 2) ^ 2) := by
  have hsc := Real.sin_sq_add_cos_sq α
  rw [cos_eq_one_sub_two_sin_half_sq] at hsc; linear_combination hsc

private lemma sin_three_mul_eq (α : ℝ) :
    Real.sin (3 * α) = Real.sin α * (4 * Real.cos α ^ 2 - 1) := by
  rw [show 3 * α = 2 * α + α by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring

private lemma sin_four_mul_eq (α : ℝ) :
    Real.sin (4 * α) = 4 * Real.sin α * Real.cos α * (2 * Real.cos α ^ 2 - 1) := by
  rw [show 4 * α = 2 * (2 * α) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]; ring

private lemma sin_five_mul_eq (α : ℝ) :
    Real.sin (5 * α) = Real.sin α * (16 * Real.cos α ^ 4 - 12 * Real.cos α ^ 2 + 1) := by
  have hc4 : Real.cos (4 * α) = 8 * Real.cos α ^ 4 - 8 * Real.cos α ^ 2 + 1 := by
    rw [show 4 * α = 2 * (2 * α) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring
  rw [show 5 * α = 4 * α + α by ring, Real.sin_add, sin_four_mul_eq, hc4]; ring

private lemma trig_sample15_values :
    Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 ∧
      Real.sin (2 * (3 * Real.pi / 4)) = -1 ∧
      Real.sin (3 * (3 * Real.pi / 4)) = Real.sqrt 2 / 2 ∧
      Real.sin (4 * (3 * Real.pi / 4)) = 0 ∧
      Real.sin (5 * (3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) ∧
      Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
      Real.cos (2 * (3 * Real.pi / 4)) = 0 ∧
      Real.cos (3 * (3 * Real.pi / 4)) = Real.sqrt 2 / 2 ∧
      Real.cos (4 * (3 * Real.pi / 4)) = -1 ∧
      Real.cos (5 * (3 * Real.pi / 4)) = Real.sqrt 2 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  · rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  · rw [show 3 * (3 * Real.pi / 4) = Real.pi / 4 + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi_div_four]
  · rw [show 4 * (3 * Real.pi / 4) = ((3 : ℕ) : ℝ) * Real.pi by push_cast; ring, sin_nat_mul_pi]
  · rw [show 5 * (3 * Real.pi / 4) = -(Real.pi / 4) + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_four]
  · rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  · rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  · rw [show 3 * (3 * Real.pi / 4) = Real.pi / 4 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi_div_four]
  · rw [show 4 * (3 * Real.pi / 4) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi]
  · rw [show 5 * (3 * Real.pi / 4) = -(Real.pi / 4) + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_four]

private lemma sin_half_sq_mem_Icc (α : ℝ) : Real.sin (α / 2) ^ 2 ∈ Set.Icc 0 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one (α / 2)⟩

private lemma sin_half_sq_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.sin (α / 2) ^ 2 ∈ Set.Ioc 0 1 :=
  ⟨sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])),
    Real.sin_sq_le_one (α / 2)⟩

end GeneralVonNeumann

/-! ### 2. Seventh-Order ($\ell = 4$, $r = 7$) Von Neumann Stability Analysis -/

section SeventhOrderVonNeumann

/-- Explicit complex-exponential formula for the seventh-order ($\ell = 4$) central symbol
$\delta(\alpha)$. -/
theorem qlFourierDelta_four_eq_exp (α : ℝ) :
    qlFourierDelta 4 α =
      (1 / 280 : ℂ) * (Complex.exp (4 * Complex.I * α) - Complex.exp (-4 * Complex.I * α)) -
        (4 / 105 : ℂ) * (Complex.exp (3 * Complex.I * α) - Complex.exp (-3 * Complex.I * α)) +
        (1 / 5 : ℂ) * (Complex.exp (2 * Complex.I * α) - Complex.exp (-2 * Complex.I * α)) -
        (4 / 5 : ℂ) * (Complex.exp (Complex.I * α) - Complex.exp (-Complex.I * α)) := by
  have hw := qlDiffWeight_four_values
  have hset : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [qlFourierDelta_eq_neg_sum_exp, hset]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  push_cast; ring_nf

/-- Explicit sine-harmonic formula for the seventh-order ($\ell = 4$) imaginary symbol
$\mathrm{Im}\,\delta(\alpha) = \frac{1}{140}\sin(4\alpha) - \frac{8}{105}\sin(3\alpha)
+ \frac{2}{5}\sin(2\alpha) - \frac{8}{5}\sin\alpha$. -/
theorem qlImagSymbol_four_eq (α : ℝ) :
    qlImagSymbol 4 α =
      (1 / 140 : ℝ) * Real.sin (4 * α) - (8 / 105 : ℝ) * Real.sin (3 * α) +
        (2 / 5 : ℝ) * Real.sin (2 * α) - (8 / 5 : ℝ) * Real.sin α := by
  have hw := qlDiffWeight_four_values
  have hset : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [qlImagSymbol_def, hset]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  push_cast; rw [one_mul]; ring

/-- Explicit trigonometric formula for the seventh-order ($\ell = 4$) complex symbol
$\delta(\alpha) = i(\frac{1}{140}\sin(4\alpha) - \frac{8}{105}\sin(3\alpha)
+ \frac{2}{5}\sin(2\alpha) - \frac{8}{5}\sin\alpha)$. -/
theorem qlFourierDelta_four_eq (α : ℝ) :
    qlFourierDelta 4 α = Complex.I *
      (((1 / 140 : ℝ) * Real.sin (4 * α) - (8 / 105 : ℝ) * Real.sin (3 * α) +
        (2 / 5 : ℝ) * Real.sin (2 * α) - (8 / 5 : ℝ) * Real.sin α : ℝ) : ℂ) := by
  rw [qlFourierDelta_def, qlImagSymbol_four_eq]

/-- Positive-coefficient half-angle polynomial factorization of the seventh-order imaginary symbol:
with $y = \sin^2(\alpha / 2)$, $\mathrm{Im}\,\delta(\alpha) = -\sin\alpha
(1 + \frac{2}{3}y + \frac{8}{15}y^2 + \frac{16}{35}y^3)$. -/
theorem qlImagSymbol_four_eq_sin_mul (α : ℝ) :
    let y : ℝ := Real.sin (α / 2) ^ 2
    qlImagSymbol 4 α =
      -Real.sin α * (1 + (2 / 3 : ℝ) * y + (8 / 15 : ℝ) * y ^ 2 + (16 / 35 : ℝ) * y ^ 3) := by
  intro y
  rw [qlImagSymbol_four_eq, sin_four_mul_eq, sin_three_mul_eq, Real.sin_two_mul,
    cos_eq_one_sub_two_sin_half_sq]
  dsimp only [y]; ring

private noncomputable def polyQ4 (y : ℝ) : ℝ :=
  4 * y * (1 - y) * (1 + (2 / 3 : ℝ) * y + (8 / 15 : ℝ) * y ^ 2 + (16 / 35 : ℝ) * y ^ 3) ^ 2

private lemma polyQ4_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ polyQ4 y := by
  have : 0 ≤ 1 - y := by linarith
  dsimp only [polyQ4]; positivity

private lemma qlImagSymbol_four_sq_eq (α : ℝ) :
    qlImagSymbol 4 α ^ 2 = polyQ4 (Real.sin (α / 2) ^ 2) := by
  rw [qlImagSymbol_four_eq_sin_mul]; dsimp only [polyQ4]
  linear_combination (1 + (2 / 3 : ℝ) * Real.sin (α / 2) ^ 2 +
    (8 / 15 : ℝ) * (Real.sin (α / 2) ^ 2) ^ 2 + (16 / 35 : ℝ) * (Real.sin (α / 2) ^ 2) ^ 3) ^ 2 *
    sin_sq_eq_four_sin_half_sq_mul α

/-- Explicit cosine-harmonic formula for the seventh-order ($\ell = 4$) viscosity symbol
$\Theta(\alpha) = -2\cos(4\alpha) + 16\cos(3\alpha) - 56\cos(2\alpha) + 112\cos\alpha - 70$. -/
theorem qlFourierTheta_four_eq (α : ℝ) :
    qlFourierTheta 4 α =
      -2 * Real.cos (4 * α) + 16 * Real.cos (3 * α) - 56 * Real.cos (2 * α) +
        112 * Real.cos α - 70 := by
  rw [qlFourierTheta_def, show 2 * 4 + 1 = 9 by norm_num]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]; ring

/-- Explicit complex-exponential formula for the seventh-order ($\ell = 4$) viscosity symbol
$\Theta(\alpha)$. -/
theorem qlFourierTheta_four_eq_exp (α : ℝ) :
    (qlFourierTheta 4 α : ℂ) =
      -(Complex.exp (4 * Complex.I * α) + Complex.exp (-4 * Complex.I * α)) +
        8 * (Complex.exp (3 * Complex.I * α) + Complex.exp (-3 * Complex.I * α)) -
        28 * (Complex.exp (2 * Complex.I * α) + Complex.exp (-2 * Complex.I * α)) +
        56 * (Complex.exp (Complex.I * α) + Complex.exp (-Complex.I * α)) - 70 := by
  have he2 : Complex.exp (2 * Complex.I * (α : ℂ)) + Complex.exp (-2 * Complex.I * (α : ℂ)) =
      2 * (Real.cos (2 * α) : ℂ) := by simpa using exp_nat_mul_I_add 2 α
  have he3 : Complex.exp (3 * Complex.I * (α : ℂ)) + Complex.exp (-3 * Complex.I * (α : ℂ)) =
      2 * (Real.cos (3 * α) : ℂ) := by simpa using exp_nat_mul_I_add 3 α
  have he4 : Complex.exp (4 * Complex.I * (α : ℂ)) + Complex.exp (-4 * Complex.I * (α : ℂ)) =
      2 * (Real.cos (4 * α) : ℂ) := by simpa using exp_nat_mul_I_add 4 α
  rw [he4, he3, he2, exp_add_exp_neg_eq_two_cos, qlFourierTheta_four_eq]; push_cast; ring

/-- Exact eighth-power half-angle formula $\Theta(\alpha) = -256 \sin^8(\alpha / 2)$ for the
seventh-order ($\ell = 4$) viscosity symbol. -/
theorem qlFourierTheta_four_eq_sin_half (α : ℝ) :
    qlFourierTheta 4 α = -256 * Real.sin (α / 2) ^ 8 := by
  rw [qlFourierTheta_eq_neg_pow_sin_half]; norm_num

/-- Optimal Nyquist artificial-viscosity coefficient $B_* = 1 / 256$ for the seventh-order
($\ell = 4$) quasi-linear scheme. -/
@[simp, grind =] theorem qlOptimalB_four : qlOptimalB 4 = 1 / 256 := by
  rw [qlOptimalB_def]; norm_num

/-- Nyquist annihilation $g(\lambda, 1/256, \pi) = 0$ for the optimal seventh-order scheme. -/
@[grind =] theorem qlAmpFactor_four_optimal_pi (lam : ℝ) :
    qlAmpFactor 4 lam (1 / 256) Real.pi = 0 := by
  rw [← qlOptimalB_four]; exact qlAmpFactor_optimalB_pi 4 lam

private lemma bernstein_four_half_margin {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 / 4 ≤ 2 - (1 / 4 : ℝ) * polyQ4 y - (192 / 125 : ℝ) * y ^ 4 := by
  let z : ℝ := 1 - y
  have hz0 : 0 ≤ z := by dsimp only [z]; linarith
  have hid : 7 / 4 - (1 / 4 : ℝ) * polyQ4 y - (192 / 125 : ℝ) * y ^ 4 =
      (7 / 4 : ℝ) * z ^ 8 + (13 : ℝ) * y * z ^ 7 + (125 / 3 : ℝ) * y ^ 2 * z ^ 6 +
      (3367 / 45 : ℝ) * y ^ 3 * z ^ 5 + (1259383 / 15750 : ℝ) * y ^ 4 * z ^ 4 +
      (383401 / 7875 : ℝ) * y ^ 5 * z ^ 3 + (12181 / 875 : ℝ) * y ^ 6 * z ^ 2 +
      (4873 / 6125 : ℝ) * y ^ 7 * z + (107 / 500 : ℝ) * y ^ 8 := by dsimp only [polyQ4, z]; ring
  have hnn : 0 ≤ 7 / 4 - (1 / 4 : ℝ) * polyQ4 y - (192 / 125 : ℝ) * y ^ 4 := by rw [hid]; positivity
  linarith

/-- Unconditional unit-disk stability bound $\|g(1/2, B, \alpha)\| \le 1$ for the seventh-order
scheme across all wavenumbers $\alpha \in \mathbb{R}$ and all $B \in [0, 3 / 500]$ ($B \le 0.006$).
-/
theorem norm_qlAmpFactor_four_half_le_one {B : ℝ} (hB : B ∈ Set.Icc 0 (3 / 500)) (α : ℝ) :
    ‖qlAmpFactor 4 (1 / 2) B α‖ ≤ 1 := by
  rw [norm_qlAmpFactor_le_one_iff, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hy0, hy1⟩ := sin_half_sq_mem_Icc α
  let y : ℝ := Real.sin (α / 2) ^ 2
  have hs_eq : (1 / 2 : ℝ) ^ 2 * qlImagSymbol 4 α ^ 2 = (1 / 4 : ℝ) * polyQ4 y := by
    rw [qlImagSymbol_four_sq_eq]; dsimp only [y]; ring
  have hD_eq : -B * qlFourierTheta 4 α = B * 256 * y ^ 4 := by
    rw [qlFourierTheta_four_eq_sin_half]; dsimp only [y]; ring
  have hB0 : 0 ≤ B := hB.1
  have hD_nn : 0 ≤ -B * qlFourierTheta 4 α := by rw [hD_eq]; positivity
  have hD_le : B * 256 * y ^ 4 ≤ (192 / 125 : ℝ) * y ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith [hB.2]) (by positivity)
  have hmargin := bernstein_four_half_margin hy0 hy1
  have h2_nn : 0 ≤ 2 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 4 α ^ 2) - (-B * qlFourierTheta 4 α) := by
    rw [hs_eq, hD_eq]; linarith
  have h3_nn : 0 ≤ 3 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 4 α ^ 2) := by
    rw [hs_eq]; have : 0 ≤ (192 / 125 : ℝ) * y ^ 4 := by positivity
    linarith
  positivity

/-- Strict interior damping $\|g(1/2, B, \alpha)\| < 1$ for the seventh-order scheme on all
nontrivial wavenumbers $\alpha \in (0, 2\pi)$ whenever $B \in (0, 3 / 500]$. -/
theorem norm_qlAmpFactor_four_half_lt_one {B : ℝ} (hB : B ∈ Set.Ioc 0 (3 / 500))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * Real.pi)) :
    ‖qlAmpFactor 4 (1 / 2) B α‖ < 1 := by
  rw [norm_qlAmpFactor_lt_one_iff, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hy_pos, hy1⟩ := sin_half_sq_mem_Ioc hα
  let y : ℝ := Real.sin (α / 2) ^ 2
  have hs_eq : (1 / 2 : ℝ) ^ 2 * qlImagSymbol 4 α ^ 2 = (1 / 4 : ℝ) * polyQ4 y := by
    rw [qlImagSymbol_four_sq_eq]; dsimp only [y]; ring
  have hD_eq : -B * qlFourierTheta 4 α = B * 256 * y ^ 4 := by
    rw [qlFourierTheta_four_eq_sin_half]; dsimp only [y]; ring
  have hB_pos : 0 < B := hB.1
  have hD_pos : 0 < -B * qlFourierTheta 4 α := by rw [hD_eq]; positivity
  have hD_le : B * 256 * y ^ 4 ≤ (192 / 125 : ℝ) * y ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith [hB.2]) (by positivity)
  have hmargin := bernstein_four_half_margin (le_of_lt hy_pos) hy1
  have h2_pos : 0 < 2 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 4 α ^ 2) - (-B * qlFourierTheta 4 α) := by
    rw [hs_eq, hD_eq]; linarith
  have h3_nn : 0 ≤ 3 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 4 α ^ 2) := by
    rw [hs_eq]; have : 0 ≤ (192 / 125 : ℝ) * y ^ 4 := by positivity
    linarith
  have ht1 : 0 ≤ ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 4 α ^ 2) ^ 2 *
      (3 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 4 α ^ 2)) / 36 := by positivity
  linarith [mul_pos hD_pos h2_pos]

/-- Von Neumann stability of the seventh-order scheme at $\lambda = 1/2$ for every viscosity
parameter $B \in [0, 3 / 500]$, simultaneously covering $B = 0$, $B = 2 / 1000$, $B = 1 / 256$, and
$B = 6 / 1000$. -/
theorem isVonNeumannStable_four_half_of_mem_Icc {B : ℝ} (hB : B ∈ Set.Icc 0 (3 / 500)) :
    IsVonNeumannStable 4 (1 / 2) B := fun α _ ↦
  norm_qlAmpFactor_four_half_le_one hB α

theorem isVonNeumannStable_four_half_B0 : IsVonNeumannStable 4 (1 / 2) 0 :=
  isVonNeumannStable_four_half_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_four_half_B002 : IsVonNeumannStable 4 (1 / 2) (2 / 1000) :=
  isVonNeumannStable_four_half_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_four_half_optimal : IsVonNeumannStable 4 (1 / 2) (1 / 256) :=
  isVonNeumannStable_four_half_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_four_half_B006 : IsVonNeumannStable 4 (1 / 2) (6 / 1000) :=
  isVonNeumannStable_four_half_of_mem_Icc ⟨by norm_num, by norm_num⟩

/-- Exact Nyquist amplification norm $\|g(1/2, 8/1000, \alpha_{20})\| = 131 / 125 = 1.048 > 1$
certifying over-damped Nyquist instability at $B = 0.008$. -/
theorem norm_qlAmpFactor_four_half_B008_sample20 :
    ‖qlAmpFactor 4 (1 / 2) (8 / 1000) (neumannSampleAngle 20)‖ = 131 / 125 := by
  rw [neumannSampleAngle_twenty, qlAmpFactor_pi, Complex.norm_real, Real.norm_eq_abs]; norm_num

/-- Von Neumann instability of the seventh-order scheme at $\lambda = 1/2$ and $B = 8 / 1000$
($0.008$). -/
theorem not_isVonNeumannStable_four_half_B008 :
    ¬ IsVonNeumannStable 4 (1 / 2) (8 / 1000) :=
  not_isVonNeumannStable_of_sample (by decide : 20 ≤ 40)
    (by rw [norm_qlAmpFactor_four_half_B008_sample20]; norm_num)

private lemma bernstein_four_optimal_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (9 / 16 : ℝ) * polyQ4 y ≤ 2 ∧ (9 / 16 : ℝ) * polyQ4 y + (3 / 2 : ℝ) * y ^ 4 ≤ 12 / 5 := by
  let z : ℝ := 1 - y
  have hz0 : 0 ≤ z := by dsimp only [z]; linarith
  have hs2_id : 2 - (9 / 16 : ℝ) * polyQ4 y =
      (2 : ℝ) * z ^ 10 + (71 / 4 : ℝ) * y * z ^ 9 + (69 : ℝ) * y ^ 2 * z ^ 8 +
      (763 / 5 : ℝ) * y ^ 3 * z ^ 7 + (7243 / 35 : ℝ) * y ^ 4 * z ^ 6 +
      (59571 / 350 : ℝ) * y ^ 5 * z ^ 5 + (527 / 7 : ℝ) * y ^ 6 * z ^ 4 +
      (12983 / 1225 : ℝ) * y ^ 7 * z ^ 3 + (9 / 245 : ℝ) * y ^ 8 * z ^ 2 +
      (20159 / 4900 : ℝ) * y ^ 9 * z + (2 : ℝ) * y ^ 10 := by dsimp only [polyQ4, z]; ring
  have hu_id : 12 / 5 - (9 / 16 : ℝ) * polyQ4 y - (3 / 2 : ℝ) * y ^ 4 =
      (12 / 5 : ℝ) * z ^ 15 + (135 / 4 : ℝ) * y * z ^ 14 + (879 / 4 : ℝ) * y ^ 2 * z ^ 13 +
      (8771 / 10 : ℝ) * y ^ 3 * z ^ 12 + (83718 / 35 : ℝ) * y ^ 4 * z ^ 11 +
      (3287457 / 700 : ℝ) * y ^ 5 * z ^ 10 + (952557 / 140 : ℝ) * y ^ 6 * z ^ 9 +
      (17926611 / 2450 : ℝ) * y ^ 7 * z ^ 8 + (202098 / 35 : ℝ) * y ^ 8 * z ^ 7 +
      (2261067 / 700 : ℝ) * y ^ 9 * z ^ 6 + (828627 / 700 : ℝ) * y ^ 10 * z ^ 5 +
      (3231 / 14 : ℝ) * y ^ 11 * z ^ 4 + (1124 / 175 : ℝ) * y ^ 12 * z ^ 3 +
      (3 / 28 : ℝ) * y ^ 13 * z ^ 2 + (17709 / 4900 : ℝ) * y ^ 14 * z + (9 / 10 : ℝ) * y ^ 15 :=
    by dsimp only [polyQ4, z]; ring
  have hs2_nn : 0 ≤ 2 - (9 / 16 : ℝ) * polyQ4 y := by rw [hs2_id]; positivity
  have hu_nn : 0 ≤ 12 / 5 - (9 / 16 : ℝ) * polyQ4 y - (3 / 2 : ℝ) * y ^ 4 := by
    rw [hu_id]; positivity
  exact ⟨by linarith, by linarith⟩

/-- Unconditional unit-disk stability bound $\|g(\lambda, 1/256, \alpha)\| \le 1$ for the optimal
seventh-order scheme across all wavenumbers $\alpha \in \mathbb{R}$ and all Courant numbers
$\lambda \in [0, 3 / 4]$. -/
theorem norm_qlAmpFactor_four_optimal_le_one {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (3 / 4)) (α : ℝ) :
    ‖qlAmpFactor 4 lam (1 / 256) α‖ ≤ 1 := by
  rw [norm_qlAmpFactor_le_one_iff, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hy0, hy1⟩ := sin_half_sq_mem_Icc α
  have hs_le : lam ^ 2 * polyQ4 (Real.sin (α / 2) ^ 2) ≤
      (9 / 16 : ℝ) * polyQ4 (Real.sin (α / 2) ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hlam.1, hlam.2]) (polyQ4_nonneg hy0 hy1)
  obtain ⟨hb1, hb2⟩ := bernstein_four_optimal_bounds hy0 hy1
  have hD_eq : -(1 / 256 : ℝ) * qlFourierTheta 4 α = (Real.sin (α / 2) ^ 2) ^ 4 := by
    rw [qlFourierTheta_four_eq_sin_half]; ring
  rw [qlImagSymbol_four_sq_eq, hD_eq]
  exact amp_defect_nonneg_of_bounds (hs_le.trans hb1) (by positivity) (by linarith)

/-- Strict interior damping $\|g(\lambda, 1/256, \alpha)\| < 1$ for the optimal seventh-order
scheme on all nontrivial wavenumbers $\alpha \in (0, 2\pi)$ and all $\lambda \in [0, 3 / 4]$. -/
theorem norm_qlAmpFactor_four_optimal_lt_one {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (3 / 4))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * Real.pi)) :
    ‖qlAmpFactor 4 lam (1 / 256) α‖ < 1 := by
  rw [norm_qlAmpFactor_lt_one_iff, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hy_pos, hy1⟩ := sin_half_sq_mem_Ioc hα
  have hs_le : lam ^ 2 * polyQ4 (Real.sin (α / 2) ^ 2) ≤
      (9 / 16 : ℝ) * polyQ4 (Real.sin (α / 2) ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hlam.1, hlam.2])
      (polyQ4_nonneg (le_of_lt hy_pos) hy1)
  obtain ⟨hb1, hb2⟩ := bernstein_four_optimal_bounds (le_of_lt hy_pos) hy1
  have hD_eq : -(1 / 256 : ℝ) * qlFourierTheta 4 α = (Real.sin (α / 2) ^ 2) ^ 4 := by
    rw [qlFourierTheta_four_eq_sin_half]; ring
  rw [qlImagSymbol_four_sq_eq, hD_eq]
  exact amp_defect_pos_of_bounds (hs_le.trans hb1) (by positivity)
    (pow_le_one₀ (le_of_lt hy_pos) hy1) (by linarith)

/-- Von Neumann stability of the optimal seventh-order scheme ($B_* = 1 / 256$) for all Courant
numbers $\lambda \in [0, 3 / 4]$, simultaneously covering $\lambda \in \{1/4, 2/5, 1/2, 3/4\}$. -/
theorem isVonNeumannStable_four_optimal_of_mem_Icc {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (3 / 4)) :
    IsVonNeumannStable 4 lam (1 / 256) := fun α _ ↦
  norm_qlAmpFactor_four_optimal_le_one hlam α

theorem isVonNeumannStable_four_lam025_optimal : IsVonNeumannStable 4 (1 / 4) (1 / 256) :=
  isVonNeumannStable_four_optimal_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_four_lam04_optimal : IsVonNeumannStable 4 (2 / 5) (1 / 256) :=
  isVonNeumannStable_four_optimal_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_four_lam075_optimal : IsVonNeumannStable 4 (3 / 4) (1 / 256) :=
  isVonNeumannStable_four_optimal_of_mem_Icc ⟨by norm_num, by norm_num⟩

/-- Explicit instability witness for the optimal seventh-order scheme at unit Courant number
$\lambda = 1$ on the discrete grid angle $\alpha_{15} = 3\pi / 4$:
$\|g(1, 1/256, \alpha_{15})\| > 1$. -/
theorem one_lt_norm_qlAmpFactor_four_one_optimal_sample15 :
    1 < ‖qlAmpFactor 4 1 (1 / 256) (neumannSampleAngle 15)‖ := by
  have hnn : 0 ≤ ‖qlAmpFactor 4 1 (1 / 256) (neumannSampleAngle 15)‖ := norm_nonneg _
  suffices hneg : 1 - ‖qlAmpFactor 4 1 (1 / 256) (neumannSampleAngle 15)‖ ^ 2 < 0 by nlinarith
  rw [neumannSampleAngle_fifteen, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hs1, hs2, hs3, hs4, _, hc1, hc2, hc3, hc4, _⟩ := trig_sample15_values
  have him : qlImagSymbol 4 (3 * Real.pi / 4) = -2 / 5 - (88 / 105 : ℝ) * Real.sqrt 2 := by
    rw [qlImagSymbol_four_eq, hs4, hs3, hs2, hs1]; ring
  have hth : -(1 / 256 : ℝ) * qlFourierTheta 4 (3 * Real.pi / 4) =
      17 / 64 + (3 / 16 : ℝ) * Real.sqrt 2 := by
    rw [qlFourierTheta_four_eq, hc4, hc3, hc2, hc1]; ring
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hrt2_lo : 7 / 5 < Real.sqrt 2 := by nlinarith [hrt2_sq, hrt2_nn]
  have hrt2_hi : Real.sqrt 2 < 3 / 2 := by nlinarith [hrt2_sq, hrt2_nn]
  let s : ℝ := (1 : ℝ) ^ 2 * qlImagSymbol 4 (3 * Real.pi / 4) ^ 2
  let D : ℝ := -(1 / 256 : ℝ) * qlFourierTheta 4 (3 * Real.pi / 4)
  have hs_lo : 12 / 5 < s := by
    dsimp only [s]; rw [him]
    have hlt : -2 / 5 - (88 / 105 : ℝ) * Real.sqrt 2 < -118 / 75 := by linarith
    nlinarith
  have hs_hi : s < 3 := by
    dsimp only [s]; rw [him]
    have hgt : -58 / 35 < -2 / 5 - (88 / 105 : ℝ) * Real.sqrt 2 := by linarith
    have hneg_im : -2 / 5 - (88 / 105 : ℝ) * Real.sqrt 2 < 0 := by linarith
    nlinarith
  have hD_lo : 1 / 2 < D := by dsimp only [D]; rw [hth]; linarith
  have ht1 : s ^ 2 * (3 - s) / 36 < 1 / 4 := by
    have hs_sq : s ^ 2 < 9 := by nlinarith
    nlinarith
  have ht2 : D * (2 - s - D) < -9 / 20 := by nlinarith
  change s ^ 2 * (3 - s) / 36 + D * (2 - s - D) < 0; linarith

/-- Von Neumann instability of the optimal seventh-order scheme at Courant number $\lambda = 1$. -/
theorem not_isVonNeumannStable_four_one_optimal :
    ¬ IsVonNeumannStable 4 1 (1 / 256) :=
  not_isVonNeumannStable_of_sample (by decide : 15 ≤ 40)
    one_lt_norm_qlAmpFactor_four_one_optimal_sample15

end SeventhOrderVonNeumann

/-! ### 3. Ninth-Order ($\ell = 5$, $r = 9$) Von Neumann Stability Analysis -/

section NinthOrderVonNeumann

/-- Explicit complex-exponential formula for the ninth-order ($\ell = 5$) central symbol
$\delta(\alpha)$. -/
theorem qlFourierDelta_five_eq_exp (α : ℝ) :
    qlFourierDelta 5 α =
      -(1 / 1260 : ℂ) * (Complex.exp (5 * Complex.I * α) - Complex.exp (-5 * Complex.I * α)) +
        (5 / 504 : ℂ) * (Complex.exp (4 * Complex.I * α) - Complex.exp (-4 * Complex.I * α)) -
        (5 / 84 : ℂ) * (Complex.exp (3 * Complex.I * α) - Complex.exp (-3 * Complex.I * α)) +
        (5 / 21 : ℂ) * (Complex.exp (2 * Complex.I * α) - Complex.exp (-2 * Complex.I * α)) -
        (5 / 6 : ℂ) * (Complex.exp (Complex.I * α) - Complex.exp (-Complex.I * α)) := by
  have hw := qlDiffWeight_five_values
  have hset : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [qlFourierDelta_eq_neg_sum_exp, hset]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2]
  push_cast; ring_nf

/-- Explicit sine-harmonic formula for the ninth-order ($\ell = 5$) imaginary symbol
$\mathrm{Im}\,\delta(\alpha) = -(\frac{1}{630}\sin(5\alpha) - \frac{5}{252}\sin(4\alpha)
+ \frac{5}{42}\sin(3\alpha) - \frac{10}{21}\sin(2\alpha) + \frac{5}{3}\sin\alpha)$. -/
theorem qlImagSymbol_five_eq (α : ℝ) :
    qlImagSymbol 5 α =
      -((1 / 630 : ℝ) * Real.sin (5 * α) - (5 / 252 : ℝ) * Real.sin (4 * α) +
        (5 / 42 : ℝ) * Real.sin (3 * α) - (10 / 21 : ℝ) * Real.sin (2 * α) +
        (5 / 3 : ℝ) * Real.sin α) := by
  have hw := qlDiffWeight_five_values
  have hset : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rw [qlImagSymbol_def, hset]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2]
  push_cast; rw [one_mul]; ring

/-- Explicit trigonometric formula for the ninth-order ($\ell = 5$) complex symbol
$\delta(\alpha) = -i(\frac{1}{630}\sin(5\alpha) - \frac{5}{252}\sin(4\alpha)
+ \frac{5}{42}\sin(3\alpha) - \frac{10}{21}\sin(2\alpha) + \frac{5}{3}\sin\alpha)$. -/
theorem qlFourierDelta_five_eq (α : ℝ) :
    qlFourierDelta 5 α = -Complex.I *
      (((1 / 630 : ℝ) * Real.sin (5 * α) - (5 / 252 : ℝ) * Real.sin (4 * α) +
        (5 / 42 : ℝ) * Real.sin (3 * α) - (10 / 21 : ℝ) * Real.sin (2 * α) +
        (5 / 3 : ℝ) * Real.sin α : ℝ) : ℂ) := by
  rw [qlFourierDelta_def, qlImagSymbol_five_eq]; push_cast; ring

/-- Positive-coefficient half-angle polynomial factorization of the ninth-order imaginary symbol:
with $y = \sin^2(\alpha / 2)$, $\mathrm{Im}\,\delta(\alpha) = -\sin\alpha
(1 + \frac{2}{3}y + \frac{8}{15}y^2 + \frac{16}{35}y^3 + \frac{128}{315}y^4)$. -/
theorem qlImagSymbol_five_eq_sin_mul (α : ℝ) :
    let y : ℝ := Real.sin (α / 2) ^ 2
    qlImagSymbol 5 α =
      -Real.sin α * (1 + (2 / 3 : ℝ) * y + (8 / 15 : ℝ) * y ^ 2 + (16 / 35 : ℝ) * y ^ 3 +
        (128 / 315 : ℝ) * y ^ 4) := by
  intro y
  rw [qlImagSymbol_five_eq, sin_five_mul_eq, sin_four_mul_eq, sin_three_mul_eq, Real.sin_two_mul,
    cos_eq_one_sub_two_sin_half_sq]
  dsimp only [y]; ring

private noncomputable def polyQ5 (y : ℝ) : ℝ :=
  4 * y * (1 - y) *
    (1 + (2 / 3 : ℝ) * y + (8 / 15 : ℝ) * y ^ 2 + (16 / 35 : ℝ) * y ^ 3 +
      (128 / 315 : ℝ) * y ^ 4) ^ 2

private lemma polyQ5_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ polyQ5 y := by
  have : 0 ≤ 1 - y := by linarith
  dsimp only [polyQ5]; positivity

private lemma qlImagSymbol_five_sq_eq (α : ℝ) :
    qlImagSymbol 5 α ^ 2 = polyQ5 (Real.sin (α / 2) ^ 2) := by
  rw [qlImagSymbol_five_eq_sin_mul]; dsimp only [polyQ5]
  linear_combination (1 + (2 / 3 : ℝ) * Real.sin (α / 2) ^ 2 +
    (8 / 15 : ℝ) * (Real.sin (α / 2) ^ 2) ^ 2 + (16 / 35 : ℝ) * (Real.sin (α / 2) ^ 2) ^ 3 +
    (128 / 315 : ℝ) * (Real.sin (α / 2) ^ 2) ^ 4) ^ 2 * sin_sq_eq_four_sin_half_sq_mul α

/-- Explicit cosine-harmonic formula for the ninth-order ($\ell = 5$) viscosity symbol
$\Theta(\alpha) = 2\cos(5\alpha) - 20\cos(4\alpha) + 90\cos(3\alpha) - 240\cos(2\alpha)
+ 420\cos\alpha - 252$. -/
theorem qlFourierTheta_five_eq (α : ℝ) :
    qlFourierTheta 5 α =
      2 * Real.cos (5 * α) - 20 * Real.cos (4 * α) + 90 * Real.cos (3 * α) -
        240 * Real.cos (2 * α) + 420 * Real.cos α - 252 := by
  rw [qlFourierTheta_def, show 2 * 5 + 1 = 11 by norm_num]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]; ring

/-- Explicit complex-exponential formula for the ninth-order ($\ell = 5$) viscosity symbol
$\Theta(\alpha)$. -/
theorem qlFourierTheta_five_eq_exp (α : ℝ) :
    (qlFourierTheta 5 α : ℂ) =
      Complex.exp (5 * Complex.I * α) + Complex.exp (-5 * Complex.I * α) -
        10 * (Complex.exp (4 * Complex.I * α) + Complex.exp (-4 * Complex.I * α)) +
        45 * (Complex.exp (3 * Complex.I * α) + Complex.exp (-3 * Complex.I * α)) -
        120 * (Complex.exp (2 * Complex.I * α) + Complex.exp (-2 * Complex.I * α)) +
        210 * (Complex.exp (Complex.I * α) + Complex.exp (-Complex.I * α)) - 252 := by
  have he2 : Complex.exp (2 * Complex.I * (α : ℂ)) + Complex.exp (-2 * Complex.I * (α : ℂ)) =
      2 * (Real.cos (2 * α) : ℂ) := by simpa using exp_nat_mul_I_add 2 α
  have he3 : Complex.exp (3 * Complex.I * (α : ℂ)) + Complex.exp (-3 * Complex.I * (α : ℂ)) =
      2 * (Real.cos (3 * α) : ℂ) := by simpa using exp_nat_mul_I_add 3 α
  have he4 : Complex.exp (4 * Complex.I * (α : ℂ)) + Complex.exp (-4 * Complex.I * (α : ℂ)) =
      2 * (Real.cos (4 * α) : ℂ) := by simpa using exp_nat_mul_I_add 4 α
  have he5 : Complex.exp (5 * Complex.I * (α : ℂ)) + Complex.exp (-5 * Complex.I * (α : ℂ)) =
      2 * (Real.cos (5 * α) : ℂ) := by simpa using exp_nat_mul_I_add 5 α
  rw [he5, he4, he3, he2, exp_add_exp_neg_eq_two_cos, qlFourierTheta_five_eq]; push_cast; ring

/-- Exact tenth-power half-angle formula $\Theta(\alpha) = -1024 \sin^{10}(\alpha / 2)$ for the
ninth-order ($\ell = 5$) viscosity symbol. -/
theorem qlFourierTheta_five_eq_sin_half (α : ℝ) :
    qlFourierTheta 5 α = -1024 * Real.sin (α / 2) ^ 10 := by
  rw [qlFourierTheta_eq_neg_pow_sin_half]; norm_num

/-- Optimal Nyquist artificial-viscosity coefficient $B_* = 1 / 1024$ for the ninth-order
($\ell = 5$) quasi-linear scheme. -/
@[simp, grind =] theorem qlOptimalB_five : qlOptimalB 5 = 1 / 1024 := by
  rw [qlOptimalB_def]; norm_num

/-- Nyquist annihilation $g(\lambda, 1/1024, \pi) = 0$ for the optimal ninth-order scheme. -/
@[grind =] theorem qlAmpFactor_five_optimal_pi (lam : ℝ) :
    qlAmpFactor 5 lam (1 / 1024) Real.pi = 0 := by
  rw [← qlOptimalB_five]; exact qlAmpFactor_optimalB_pi 5 lam

private lemma bernstein_five_half_margin {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 / 5 ≤ 2 - (1 / 4 : ℝ) * polyQ5 y - (192 / 125 : ℝ) * y ^ 5 := by
  let z : ℝ := 1 - y
  have hz0 : 0 ≤ z := by dsimp only [z]; linarith
  have hid : 9 / 5 - (1 / 4 : ℝ) * polyQ5 y - (192 / 125 : ℝ) * y ^ 5 =
      (9 / 5 : ℝ) * z ^ 10 + (17 : ℝ) * y * z ^ 9 + (215 / 3 : ℝ) * y ^ 2 * z ^ 8 +
      (7972 / 45 : ℝ) * y ^ 3 * z ^ 7 + (89242 / 315 : ℝ) * y ^ 4 * z ^ 6 +
      (2385314 / 7875 : ℝ) * y ^ 5 * z ^ 5 + (1007942 / 4725 : ℝ) * y ^ 6 * z ^ 4 +
      (3034588 / 33075 : ℝ) * y ^ 7 * z ^ 3 + (646343 / 33075 : ℝ) * y ^ 8 * z ^ 2 +
      (92777 / 99225 : ℝ) * y ^ 9 * z + (33 / 125 : ℝ) * y ^ 10 := by dsimp only [polyQ5, z]; ring
  have hnn : 0 ≤ 9 / 5 - (1 / 4 : ℝ) * polyQ5 y - (192 / 125 : ℝ) * y ^ 5 := by rw [hid]; positivity
  linarith

/-- Unconditional unit-disk stability bound $\|g(1/2, B, \alpha)\| \le 1$ for the ninth-order
scheme across all wavenumbers $\alpha \in \mathbb{R}$ and all $B \in [0, 3 / 2000]$
($B \le 0.0015$). -/
theorem norm_qlAmpFactor_five_half_le_one {B : ℝ} (hB : B ∈ Set.Icc 0 (3 / 2000)) (α : ℝ) :
    ‖qlAmpFactor 5 (1 / 2) B α‖ ≤ 1 := by
  rw [norm_qlAmpFactor_le_one_iff, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hy0, hy1⟩ := sin_half_sq_mem_Icc α
  let y : ℝ := Real.sin (α / 2) ^ 2
  have hs_eq : (1 / 2 : ℝ) ^ 2 * qlImagSymbol 5 α ^ 2 = (1 / 4 : ℝ) * polyQ5 y := by
    rw [qlImagSymbol_five_sq_eq]; dsimp only [y]; ring
  have hD_eq : -B * qlFourierTheta 5 α = B * 1024 * y ^ 5 := by
    rw [qlFourierTheta_five_eq_sin_half]; dsimp only [y]; ring
  have hB0 : 0 ≤ B := hB.1
  have hD_nn : 0 ≤ -B * qlFourierTheta 5 α := by rw [hD_eq]; positivity
  have hD_le : B * 1024 * y ^ 5 ≤ (192 / 125 : ℝ) * y ^ 5 :=
    mul_le_mul_of_nonneg_right (by linarith [hB.2]) (by positivity)
  have hmargin := bernstein_five_half_margin hy0 hy1
  have h2_nn : 0 ≤ 2 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 5 α ^ 2) - (-B * qlFourierTheta 5 α) := by
    rw [hs_eq, hD_eq]; linarith
  have h3_nn : 0 ≤ 3 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 5 α ^ 2) := by
    rw [hs_eq]; have : 0 ≤ (192 / 125 : ℝ) * y ^ 5 := by positivity
    linarith
  positivity

/-- Strict interior damping $\|g(1/2, B, \alpha)\| < 1$ for the ninth-order scheme on all
nontrivial wavenumbers $\alpha \in (0, 2\pi)$ whenever $B \in (0, 3 / 2000]$. -/
theorem norm_qlAmpFactor_five_half_lt_one {B : ℝ} (hB : B ∈ Set.Ioc 0 (3 / 2000))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * Real.pi)) :
    ‖qlAmpFactor 5 (1 / 2) B α‖ < 1 := by
  rw [norm_qlAmpFactor_lt_one_iff, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hy_pos, hy1⟩ := sin_half_sq_mem_Ioc hα
  let y : ℝ := Real.sin (α / 2) ^ 2
  have hs_eq : (1 / 2 : ℝ) ^ 2 * qlImagSymbol 5 α ^ 2 = (1 / 4 : ℝ) * polyQ5 y := by
    rw [qlImagSymbol_five_sq_eq]; dsimp only [y]; ring
  have hD_eq : -B * qlFourierTheta 5 α = B * 1024 * y ^ 5 := by
    rw [qlFourierTheta_five_eq_sin_half]; dsimp only [y]; ring
  have hB_pos : 0 < B := hB.1
  have hD_pos : 0 < -B * qlFourierTheta 5 α := by rw [hD_eq]; positivity
  have hD_le : B * 1024 * y ^ 5 ≤ (192 / 125 : ℝ) * y ^ 5 :=
    mul_le_mul_of_nonneg_right (by linarith [hB.2]) (by positivity)
  have hmargin := bernstein_five_half_margin (le_of_lt hy_pos) hy1
  have h2_pos : 0 < 2 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 5 α ^ 2) - (-B * qlFourierTheta 5 α) := by
    rw [hs_eq, hD_eq]; linarith
  have h3_nn : 0 ≤ 3 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 5 α ^ 2) := by
    rw [hs_eq]; have : 0 ≤ (192 / 125 : ℝ) * y ^ 5 := by positivity
    linarith
  have ht1 : 0 ≤ ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 5 α ^ 2) ^ 2 *
      (3 - ((1 / 2 : ℝ) ^ 2 * qlImagSymbol 5 α ^ 2)) / 36 := by positivity
  linarith [mul_pos hD_pos h2_pos]

/-- Von Neumann stability of the ninth-order scheme at $\lambda = 1/2$ for every viscosity
parameter $B \in [0, 3 / 2000]$, simultaneously covering $B = 0$, $B = 5 / 10000$, $B = 1 / 1024$,
and $B = 15 / 10000$. -/
theorem isVonNeumannStable_five_half_of_mem_Icc {B : ℝ} (hB : B ∈ Set.Icc 0 (3 / 2000)) :
    IsVonNeumannStable 5 (1 / 2) B := fun α _ ↦
  norm_qlAmpFactor_five_half_le_one hB α

theorem isVonNeumannStable_five_half_B0 : IsVonNeumannStable 5 (1 / 2) 0 :=
  isVonNeumannStable_five_half_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_five_half_B00005 : IsVonNeumannStable 5 (1 / 2) (5 / 10000) :=
  isVonNeumannStable_five_half_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_five_half_optimal : IsVonNeumannStable 5 (1 / 2) (1 / 1024) :=
  isVonNeumannStable_five_half_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_five_half_B00015 : IsVonNeumannStable 5 (1 / 2) (15 / 10000) :=
  isVonNeumannStable_five_half_of_mem_Icc ⟨by norm_num, by norm_num⟩

/-- Exact Nyquist amplification norm $\|g(1/2, 2/1000, \alpha_{20})\| = 131 / 125 = 1.048 > 1$
certifying over-damped Nyquist instability at $B = 0.002$. -/
theorem norm_qlAmpFactor_five_half_B0002_sample20 :
    ‖qlAmpFactor 5 (1 / 2) (2 / 1000) (neumannSampleAngle 20)‖ = 131 / 125 := by
  rw [neumannSampleAngle_twenty, qlAmpFactor_pi, Complex.norm_real, Real.norm_eq_abs]; norm_num

/-- Von Neumann instability of the ninth-order scheme at $\lambda = 1/2$ and $B = 2 / 1000$
($0.002$). -/
theorem not_isVonNeumannStable_five_half_B0002 :
    ¬ IsVonNeumannStable 5 (1 / 2) (2 / 1000) :=
  not_isVonNeumannStable_of_sample (by decide : 20 ≤ 40)
    (by rw [norm_qlAmpFactor_five_half_B0002_sample20]; norm_num)

private lemma bernstein_five_optimal_s_le_two {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (9 / 16 : ℝ) * polyQ5 y ≤ 2 := by
  rcases le_total y (1 / 2) with hleft | hright
  · let u : ℝ := 2 * y
    let v : ℝ := 1 - u
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hv0 : 0 ≤ v := by dsimp only [v, u]; linarith
    have hy_eq : y = u / 2 := by dsimp only [u]; ring
    have hid : 2 - (9 / 16 : ℝ) * polyQ5 (u / 2) =
        (2 : ℝ) * v ^ 11 + (167 / 8 : ℝ) * u * v ^ 10 + (1577 / 16 : ℝ) * u ^ 2 * v ^ 9 +
        (22211 / 80 : ℝ) * u ^ 3 * v ^ 8 + (289987 / 560 : ℝ) * u ^ 4 * v ^ 7 +
        (1877349 / 2800 : ℝ) * u ^ 5 * v ^ 6 + (5155307 / 8400 : ℝ) * u ^ 6 * v ^ 5 +
        (4658167 / 11760 : ℝ) * u ^ 7 * v ^ 4 + (2070241 / 11760 : ℝ) * u ^ 8 * v ^ 3 +
        (1802411 / 35280 : ℝ) * u ^ 9 * v ^ 2 + (31867 / 3675 : ℝ) * u ^ 10 * v +
        (7166 / 11025 : ℝ) * u ^ 11 := by dsimp only [polyQ5, v]; ring
    have hnn : 0 ≤ 2 - (9 / 16 : ℝ) * polyQ5 (u / 2) := by rw [hid]; positivity
    rw [hy_eq]; linarith
  · let u : ℝ := 2 * y - 1
    let v : ℝ := 1 - u
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hv0 : 0 ≤ v := by dsimp only [v, u]; linarith
    have hy_eq : y = (1 + u) / 2 := by dsimp only [u]; ring
    have hid : 2 - (9 / 16 : ℝ) * polyQ5 ((1 + u) / 2) =
        (7166 / 11025 : ℝ) * v ^ 11 + (62051 / 11025 : ℝ) * u * v ^ 10 +
        (80979 / 3920 : ℝ) * u ^ 2 * v ^ 9 + (478561 / 11760 : ℝ) * u ^ 3 * v ^ 8 +
        (73361 / 1680 : ℝ) * u ^ 4 * v ^ 7 + (57369 / 2800 : ℝ) * u ^ 5 * v ^ 6 +
        (549 / 2800 : ℝ) * u ^ 6 * v ^ 5 + (105727 / 11760 : ℝ) * u ^ 7 * v ^ 4 +
        (106579 / 3920 : ℝ) * u ^ 8 * v ^ 3 + (183457 / 7056 : ℝ) * u ^ 9 * v ^ 2 +
        (40367 / 3528 : ℝ) * u ^ 10 * v + (2 : ℝ) * u ^ 11 := by dsimp only [polyQ5, v]; ring
    have hnn : 0 ≤ 2 - (9 / 16 : ℝ) * polyQ5 ((1 + u) / 2) := by rw [hid]; positivity
    rw [hy_eq]; linarith

private lemma bernstein_five_optimal_linear_cap {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (9 / 16 : ℝ) * polyQ5 y + (3 / 2 : ℝ) * y ^ 5 ≤ 12 / 5 := by
  rcases le_total y (3 / 4) with hleft | hright
  · let u : ℝ := (4 / 3 : ℝ) * y
    let v : ℝ := 1 - u
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hv0 : 0 ≤ v := by dsimp only [v, u]; linarith
    have hy_eq : y = (3 / 4 : ℝ) * u := by dsimp only [u]; ring
    have hid : 12 / 5 - (9 / 16 : ℝ) * polyQ5 ((3 / 4 : ℝ) * u) -
          (3 / 2 : ℝ) * ((3 / 4 : ℝ) * u) ^ 5 =
        (12 / 5 : ℝ) * v ^ 19 + (3513 / 80 : ℝ) * u * v ^ 18 +
        (121473 / 320 : ℝ) * u ^ 2 * v ^ 17 + (659223 / 320 : ℝ) * u ^ 3 * v ^ 16 +
        (70472583 / 8960 : ℝ) * u ^ 4 * v ^ 15 + (8040598353 / 358400 : ℝ) * u ^ 5 * v ^ 14 +
        (8878620771 / 179200 : ℝ) * u ^ 6 * v ^ 13 +
        (217304840061 / 2508800 : ℝ) * u ^ 7 * v ^ 12 +
        (152411811327 / 1254400 : ℝ) * u ^ 8 * v ^ 11 +
        (345590872701 / 2508800 : ℝ) * u ^ 9 * v ^ 10 +
        (15867051591 / 125440 : ℝ) * u ^ 10 * v ^ 9 +
        (47076715323 / 501760 : ℝ) * u ^ 11 * v ^ 8 +
        (6997226589 / 125440 : ℝ) * u ^ 12 * v ^ 7 + (1879533459 / 71680 : ℝ) * u ^ 13 * v ^ 6 +
        (2392873677 / 250880 : ℝ) * u ^ 14 * v ^ 5 +
        (6518355219 / 2508800 : ℝ) * u ^ 15 * v ^ 4 +
        (632202363 / 1254400 : ℝ) * u ^ 16 * v ^ 3 +
        (161083539 / 2508800 : ℝ) * u ^ 17 * v ^ 2 + (1464657 / 313600 : ℝ) * u ^ 18 * v +
        (364809 / 2508800 : ℝ) * u ^ 19 := by dsimp only [polyQ5, v]; ring
    have hnn : 0 ≤ 12 / 5 - (9 / 16 : ℝ) * polyQ5 ((3 / 4 : ℝ) * u) -
        (3 / 2 : ℝ) * ((3 / 4 : ℝ) * u) ^ 5 := by rw [hid]; positivity
    rw [hy_eq]; linarith
  · let u : ℝ := 4 * y - 3
    let v : ℝ := 1 - u
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hv0 : 0 ≤ v := by dsimp only [v, u]; linarith
    have hy_eq : y = 3 / 4 + (1 / 4 : ℝ) * u := by dsimp only [u]; ring
    have hid : 12 / 5 - (9 / 16 : ℝ) * polyQ5 (3 / 4 + (1 / 4 : ℝ) * u) -
          (3 / 2 : ℝ) * (3 / 4 + (1 / 4 : ℝ) * u) ^ 5 =
        (364809 / 2508800 : ℝ) * v ^ 19 + (1334019 / 627200 : ℝ) * u * v ^ 18 +
        (35062059 / 2508800 : ℝ) * u ^ 2 * v ^ 17 + (67211633 / 1254400 : ℝ) * u ^ 3 * v ^ 16 +
        (323162659 / 2508800 : ℝ) * u ^ 4 * v ^ 15 + (33759109 / 179200 : ℝ) * u ^ 5 * v ^ 14 +
        (143816101 / 1075200 : ℝ) * u ^ 6 * v ^ 13 + (779189 / 67200 : ℝ) * u ^ 7 * v ^ 12 +
        (243861091 / 1075200 : ℝ) * u ^ 8 * v ^ 11 + (530275289 / 403200 : ℝ) * u ^ 9 * v ^ 10 +
        (1160048691 / 358400 : ℝ) * u ^ 10 * v ^ 9 + (902306887 / 179200 : ℝ) * u ^ 11 * v ^ 8 +
        (5976780193 / 1075200 : ℝ) * u ^ 12 * v ^ 7 +
        (814950637 / 179200 : ℝ) * u ^ 13 * v ^ 6 +
        (7005131087 / 2508800 : ℝ) * u ^ 14 * v ^ 5 +
        (480832693 / 376320 : ℝ) * u ^ 15 * v ^ 4 + (1997111 / 4704 : ℝ) * u ^ 16 * v ^ 3 +
        (4566871 / 47040 : ℝ) * u ^ 17 * v ^ 2 + (483193 / 35280 : ℝ) * u ^ 18 * v +
        (9 / 10 : ℝ) * u ^ 19 := by dsimp only [polyQ5, v]; ring
    have hnn : 0 ≤ 12 / 5 - (9 / 16 : ℝ) * polyQ5 (3 / 4 + (1 / 4 : ℝ) * u) -
        (3 / 2 : ℝ) * (3 / 4 + (1 / 4 : ℝ) * u) ^ 5 := by rw [hid]; positivity
    rw [hy_eq]; linarith

/-- Unconditional unit-disk stability bound $\|g(\lambda, 1/1024, \alpha)\| \le 1$ for the optimal
ninth-order scheme across all wavenumbers $\alpha \in \mathbb{R}$ and all Courant numbers
$\lambda \in [0, 3 / 4]$ ($\lambda \le 0.75$). -/
theorem norm_qlAmpFactor_five_optimal_le_one {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (3 / 4)) (α : ℝ) :
    ‖qlAmpFactor 5 lam (1 / 1024) α‖ ≤ 1 := by
  rw [norm_qlAmpFactor_le_one_iff, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hy0, hy1⟩ := sin_half_sq_mem_Icc α
  have hs_le : lam ^ 2 * polyQ5 (Real.sin (α / 2) ^ 2) ≤
      (9 / 16 : ℝ) * polyQ5 (Real.sin (α / 2) ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hlam.1, hlam.2]) (polyQ5_nonneg hy0 hy1)
  have hb1 := bernstein_five_optimal_s_le_two hy0 hy1
  have hb2 := bernstein_five_optimal_linear_cap hy0 hy1
  have hD_eq : -(1 / 1024 : ℝ) * qlFourierTheta 5 α = (Real.sin (α / 2) ^ 2) ^ 5 := by
    rw [qlFourierTheta_five_eq_sin_half]; ring
  rw [qlImagSymbol_five_sq_eq, hD_eq]
  exact amp_defect_nonneg_of_bounds (hs_le.trans hb1) (by positivity) (by linarith)

/-- Strict interior damping $\|g(\lambda, 1/1024, \alpha)\| < 1$ for the optimal ninth-order
scheme on all nontrivial wavenumbers $\alpha \in (0, 2\pi)$ and all $\lambda \in [0, 3 / 4]$. -/
theorem norm_qlAmpFactor_five_optimal_lt_one {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (3 / 4))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * Real.pi)) :
    ‖qlAmpFactor 5 lam (1 / 1024) α‖ < 1 := by
  rw [norm_qlAmpFactor_lt_one_iff, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hy_pos, hy1⟩ := sin_half_sq_mem_Ioc hα
  have hs_le : lam ^ 2 * polyQ5 (Real.sin (α / 2) ^ 2) ≤
      (9 / 16 : ℝ) * polyQ5 (Real.sin (α / 2) ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hlam.1, hlam.2])
      (polyQ5_nonneg (le_of_lt hy_pos) hy1)
  have hb1 := bernstein_five_optimal_s_le_two (le_of_lt hy_pos) hy1
  have hb2 := bernstein_five_optimal_linear_cap (le_of_lt hy_pos) hy1
  have hD_eq : -(1 / 1024 : ℝ) * qlFourierTheta 5 α = (Real.sin (α / 2) ^ 2) ^ 5 := by
    rw [qlFourierTheta_five_eq_sin_half]; ring
  rw [qlImagSymbol_five_sq_eq, hD_eq]
  exact amp_defect_pos_of_bounds (hs_le.trans hb1) (by positivity)
    (pow_le_one₀ (le_of_lt hy_pos) hy1) (by linarith)

/-- Von Neumann stability of the optimal ninth-order scheme ($B_* = 1 / 1024$) for all Courant
numbers $\lambda \in [0, 3 / 4]$, simultaneously covering $\lambda \in \{1/4, 1/2, 3/4\}$. -/
theorem isVonNeumannStable_five_optimal_of_mem_Icc {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (3 / 4)) :
    IsVonNeumannStable 5 lam (1 / 1024) := fun α _ ↦
  norm_qlAmpFactor_five_optimal_le_one hlam α

theorem isVonNeumannStable_five_lam025_optimal : IsVonNeumannStable 5 (1 / 4) (1 / 1024) :=
  isVonNeumannStable_five_optimal_of_mem_Icc ⟨by norm_num, by norm_num⟩

theorem isVonNeumannStable_five_lam075_optimal : IsVonNeumannStable 5 (3 / 4) (1 / 1024) :=
  isVonNeumannStable_five_optimal_of_mem_Icc ⟨by norm_num, by norm_num⟩

/-- Explicit instability witness for the optimal ninth-order scheme at unit Courant number
$\lambda = 1$ on the discrete grid angle $\alpha_{15} = 3\pi / 4$:
$\|g(1, 1/1024, \alpha_{15})\| > 1$. -/
theorem one_lt_norm_qlAmpFactor_five_one_optimal_sample15 :
    1 < ‖qlAmpFactor 5 1 (1 / 1024) (neumannSampleAngle 15)‖ := by
  have hnn : 0 ≤ ‖qlAmpFactor 5 1 (1 / 1024) (neumannSampleAngle 15)‖ := norm_nonneg _
  suffices hneg : 1 - ‖qlAmpFactor 5 1 (1 / 1024) (neumannSampleAngle 15)‖ ^ 2 < 0 by nlinarith
  rw [neumannSampleAngle_fifteen, one_sub_norm_qlAmpFactor_sq]
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hc1, hc2, hc3, hc4, hc5⟩ := trig_sample15_values
  have him : qlImagSymbol 5 (3 * Real.pi / 4) = -10 / 21 - (281 / 315 : ℝ) * Real.sqrt 2 := by
    rw [qlImagSymbol_five_eq, hs5, hs4, hs3, hs2, hs1]; ring
  have hth : -(1 / 1024 : ℝ) * qlFourierTheta 5 (3 * Real.pi / 4) =
      29 / 128 + (41 / 256 : ℝ) * Real.sqrt 2 := by
    rw [qlFourierTheta_five_eq, hc5, hc4, hc3, hc2, hc1]; ring
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hrt2_lo : 141 / 100 < Real.sqrt 2 := by nlinarith [hrt2_sq, hrt2_nn]
  let s : ℝ := (1 : ℝ) ^ 2 * qlImagSymbol 5 (3 * Real.pi / 4) ^ 2
  let D : ℝ := -(1 / 1024 : ℝ) * qlFourierTheta 5 (3 * Real.pi / 4)
  have hs_gt3 : 3 < s := by
    dsimp only [s]; rw [him]
    have hlt : -10 / 21 - (281 / 315 : ℝ) * Real.sqrt 2 < -867 / 500 := by linarith
    nlinarith
  have hD_pos : 0 < D := by dsimp only [D]; rw [hth]; linarith
  have ht1 : s ^ 2 * (3 - s) / 36 < 0 := by have : 0 < s ^ 2 := by positivity
                                            nlinarith
  have ht2 : D * (2 - s - D) < 0 := by nlinarith
  change s ^ 2 * (3 - s) / 36 + D * (2 - s - D) < 0; linarith

/-- Von Neumann instability of the optimal ninth-order scheme at Courant number $\lambda = 1$. -/
theorem not_isVonNeumannStable_five_one_optimal :
    ¬ IsVonNeumannStable 5 1 (1 / 1024) :=
  not_isVonNeumannStable_of_sample (by decide : 15 ≤ 40)
    one_lt_norm_qlAmpFactor_five_one_optimal_sample15

end NinthOrderVonNeumann

end Papers.arxiv_2607_16918
