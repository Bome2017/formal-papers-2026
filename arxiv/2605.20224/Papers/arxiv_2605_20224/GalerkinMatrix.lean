module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiva Groskin, "High-Precision
   Approximation of Riemann Zeros via the Truncated Weil Form", arXiv:2605.20224,
   https://arxiv.org/abs/2605.20224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncated Weil Kernel, Connes–van Suijlekom Galerkin Matrix, and CCM Equivalence

This module formalizes the analytic and algebraic setup of the truncated Weil quadratic form on
`[0, L]` (`L = log c`), the Connes–van Suijlekom (`CvS`) `ψ`-transform and finite-dimensional
Galerkin matrix, its exact entrywise coincidence with the Connes–Consani–Moscovici (`CCM`) matrix,
the convolution representation over the complex Fourier orthonormal basis, the numerically stable
trigonometric quadrature kernel with Taylor remainder bounds, and prime-cutoff step invariance in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_20224.archimedeanMultiplier`,
  `Papers.arxiv_2605_20224.oddArchimedeanMultiplier`,
  `Papers.arxiv_2605_20224.digamma_conj`,
  `Papers.arxiv_2605_20224.archimedeanMultiplier_neg`,
  `Papers.arxiv_2605_20224.oddArchimedeanMultiplier_neg`,
  `Papers.arxiv_2605_20224.archimedeanMultiplier_add_oddArchimedeanMultiplier`,
  `Papers.arxiv_2605_20224.archimedeanMultiplier_zero_add_oddArchimedeanMultiplier_zero`:
  even and odd archimedean Mellin multipliers built from `Complex.digamma`, their evenness via
  conjugate symmetry of `digamma`, and Legendre duplication identities.
* `Papers.arxiv_2605_20224.weilKernelDecomp`, `Papers.arxiv_2605_20224.primePieceSum`,
  `Papers.arxiv_2605_20224.primesUpTo`,
  `Papers.arxiv_2605_20224.primesUpTo_14_eq_primesUpTo_13`,
  `Papers.arxiv_2605_20224.primeCounting_14_eq_primeCounting_13`:
  three-term decomposition `D = D_∞ + D_pole + D_prime`, prime-power sum, and composite-cutoff
  prime-set invariance at `c = 13 → 14`.
* `Papers.arxiv_2605_20224.cvsPsi`, `Papers.arxiv_2605_20224.hasDerivAt_cvsPsi`,
  `Papers.arxiv_2605_20224.deriv_cvsPsi`, `Papers.arxiv_2605_20224.cvsEntry`,
  `Papers.arxiv_2605_20224.fourierMode`, `Papers.arxiv_2605_20224.cvsGalerkinMatrix`,
  `Papers.arxiv_2605_20224.isSymm_cvsGalerkinMatrix`,
  `Papers.arxiv_2605_20224.isHermitian_cvsGalerkinMatrix`,
  `Papers.arxiv_2605_20224.isCentrosymmetric_cvsGalerkinMatrix`:
  the `CvS` `ψ`-transform, differentiation under the integral sign, divided-difference Galerkin
  entries, symmetric mode indexing on `Fin (2 * N + 1)`, and real symmetry and centrosymmetry.
* `Papers.arxiv_2605_20224.fourierBasisFun`,
  `Papers.arxiv_2605_20224.integral_star_fourierBasisFun_mul`,
  `Papers.arxiv_2605_20224.integral_fourierBasisFun_convolution_eq_cvsEntry`:
  the complex Fourier system `U_n(x) = L^{-1/2} exp(2π i n x / L)`, its `L²([0, L])`
  orthonormality, and the double-integral convolution identity for `cvsEntry`.
* `Papers.arxiv_2605_20224.ccmB`, `Papers.arxiv_2605_20224.ccmEntry`,
  `Papers.arxiv_2605_20224.ccmGalerkinMatrix`,
  `Papers.arxiv_2605_20224.ccmGalerkinMatrix_eq_cvsGalerkinMatrix`:
  exact entrywise equality between the `CCM` and `CvS` Galerkin matrices.
* `Papers.arxiv_2605_20224.unstableTrigKernel`, `Papers.arxiv_2605_20224.stableTrigKernel`,
  `Papers.arxiv_2605_20224.trigKernelTaylor`,
  `Papers.arxiv_2605_20224.unstableTrigKernel_eq_stableTrigKernel`,
  `Papers.arxiv_2605_20224.norm_unstableTrigKernel_sub_trigKernelTaylor_le`,
  `Papers.arxiv_2605_20224.norm_unstableTrigKernel_sub_trigKernelTaylor_five_lt`:
  cancellation-free trigonometric kernel reformulation, Taylor remainder bound, and concrete
  `10^{-136}` error certification at `|β| ≤ 10^{-55}` on `0 ≤ L ≤ 5`.

## Source correspondence

* `\label{sec:setup}`, `\label{eq:h-plus}`:
  `weilKernelDecomp`, `archimedeanMultiplier`, `oddArchimedeanMultiplier`, `primePieceSum`.
* `\label{eq:psi-def}`, `\label{eq:q-mn}`:
  `cvsPsi`, `hasDerivAt_cvsPsi`, `deriv_cvsPsi`, `cvsEntry`, `cvsGalerkinMatrix`,
  `fourierBasisFun`, `integral_fourierBasisFun_convolution_eq_cvsEntry`.
* `\label{eq:ccm-matrix}`, `\label{eq:sin-identity}`:
  `ccmB`, `sin_two_pi_int_one_sub`, `cvsPsi_int_eq_ccmB`, `ccmEntry`, `ccmGalerkinMatrix`,
  `ccmEntry_eq_cvsEntry_of_ne`, `ccmEntry_eq_cvsEntry`, `ccmGalerkinMatrix_eq_cvsGalerkinMatrix`.
* `\label{sec:implementation}`, `\label{eq:stable-kernel}`:
  `unstableTrigKernel`, `stableTrigKernel`, `unstableTrigKernel_eq_stableTrigKernel`,
  `integral_cexp_I_mul_eq_unstableTrigKernel`, `trigKernelTaylor`,
  `norm_unstableTrigKernel_sub_trigKernelTaylor_le`,
  `norm_unstableTrigKernel_sub_trigKernelTaylor_five_lt`.
* `\label{sec:per-prime}`:
  `primesUpTo`, `primesUpTo_14_eq_primesUpTo_13`, `primeCounting_14`, `primeCounting_13`,
  `primeCounting_14_eq_primeCounting_13`, `log_13_lt_log_14`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real Interval Topology

namespace Papers.arxiv_2605_20224

/-! ### 1. Archimedean Mellin multipliers and truncated Weil kernel pieces -/

/-- The even archimedean Mellin multiplier `h_+(τ) = -log π + Re Ψ(1/4 + i τ / 2)`, where `Ψ`
is the complex digamma function. -/
def archimedeanMultiplier (τ : ℝ) : ℝ :=
  -Real.log Real.pi + (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re

/-- Definitional expansion of `archimedeanMultiplier`. -/
theorem archimedeanMultiplier_def (τ : ℝ) :
    archimedeanMultiplier τ =
      -Real.log Real.pi + (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re :=
  rfl

/-- The odd-character archimedean Mellin multiplier `-log π + Re Ψ(3/4 + i τ / 2)`, obtained by
the odd Dirichlet character shift `1/4 ↦ 3/4`. -/
def oddArchimedeanMultiplier (τ : ℝ) : ℝ :=
  -Real.log Real.pi + (Complex.digamma (3 / 4 + Complex.I * τ / 2)).re

/-- Definitional expansion of `oddArchimedeanMultiplier`. -/
theorem oddArchimedeanMultiplier_def (τ : ℝ) :
    oddArchimedeanMultiplier τ =
      -Real.log Real.pi + (Complex.digamma (3 / 4 + Complex.I * τ / 2)).re :=
  rfl

/-- Conjugate symmetry of `Complex.digamma`, in particular on `{z : ℂ | 0 < z.re}`. -/
theorem digamma_conj (z : ℂ) :
    Complex.digamma (conj z) = conj (Complex.digamma z) := by
  have hfn : conj ∘ Complex.Gamma ∘ conj = Complex.Gamma := by
    ext w; simp [Function.comp_apply, Complex.Gamma_conj]
  have hd : deriv Complex.Gamma (conj z) = conj (deriv Complex.Gamma z) := by
    have h1 := congrFun (deriv_conj_conj (f := Complex.Gamma)) (conj z)
    rw [hfn] at h1; simpa [Function.comp_apply] using h1
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, hd, Complex.Gamma_conj, map_div₀]

/-- Evenness of the archimedean Mellin multiplier `h_+(-τ) = h_+(τ)`. -/
@[simp, grind =]
theorem archimedeanMultiplier_neg (τ : ℝ) :
    archimedeanMultiplier (-τ) = archimedeanMultiplier τ := by
  rw [archimedeanMultiplier_def, archimedeanMultiplier_def]
  set z : ℂ := 1 / 4 + Complex.I * τ / 2
  have harg : (1 / 4 + Complex.I * ((-τ : ℝ) : ℂ) / 2 : ℂ) = conj z := by
    simp only [z, Complex.ofReal_neg, map_add, map_div₀, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_one, map_ofNat]
    ring
  rw [harg, digamma_conj z, Complex.conj_re]

/-- Evenness of the odd-character archimedean Mellin multiplier. -/
@[simp, grind =]
theorem oddArchimedeanMultiplier_neg (τ : ℝ) :
    oddArchimedeanMultiplier (-τ) = oddArchimedeanMultiplier τ := by
  rw [oddArchimedeanMultiplier_def, oddArchimedeanMultiplier_def]
  set z : ℂ := 3 / 4 + Complex.I * τ / 2
  have harg : (3 / 4 + Complex.I * ((-τ : ℝ) : ℂ) / 2 : ℂ) = conj z := by
    simp only [z, Complex.ofReal_neg, map_add, map_div₀, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    ring
  rw [harg, digamma_conj z, Complex.conj_re]

/-- Duplication relation summing the even and odd archimedean Mellin multipliers via Legendre's
duplication formula for `Complex.digamma`. -/
theorem archimedeanMultiplier_add_oddArchimedeanMultiplier (τ : ℝ) :
    archimedeanMultiplier τ + oddArchimedeanMultiplier τ =
      -2 * Real.log (2 * Real.pi) + 2 * (Complex.digamma (1 / 2 + Complex.I * τ)).re := by
  set s : ℂ := 1 / 4 + Complex.I * τ / 2
  have hs : ∀ m : ℕ, 2 * s ≠ -(m : ℂ) := by
    intro m hm
    have hre : (2 * s).re = (-(m : ℂ)).re := congrArg Complex.re hm
    have h2re : (2 * s).re = 1 / 2 := by simp [s, mul_add]; ring
    rw [h2re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdup := Complex.digamma_two_mul hs
  rw [show 2 * s = 1 / 2 + Complex.I * τ by simp [s]; ring,
    show s + 1 / 2 = 3 / 4 + Complex.I * τ / 2 by simp [s]; ring] at hdup
  have hlog2_re : (Complex.log 2).re = Real.log 2 := by
    change (Complex.log ((2 : ℝ) : ℂ)).re = Real.log 2
    rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_re]
  have hre : (Complex.digamma (1 / 2 + Complex.I * ↑τ)).re =
      (2 : ℝ)⁻¹ * ((Complex.digamma s).re +
        (Complex.digamma (3 / 4 + Complex.I * ↑τ / 2)).re) + Real.log 2 := by
    have h1 := congrArg Complex.re hdup
    rw [show (1 / 2 : ℂ) * (Complex.digamma s + Complex.digamma (3 / 4 + Complex.I * ↑τ / 2)) =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.digamma s + Complex.digamma (3 / 4 + Complex.I * ↑τ / 2)) by
      push_cast; norm_num] at h1
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, hlog2_re] at h1
    simpa only [one_div] using h1
  rw [archimedeanMultiplier_def, oddArchimedeanMultiplier_def,
    Real.log_mul (by norm_num) Real.pi_ne_zero]
  change -Real.log Real.pi + (Complex.digamma s).re +
      (-Real.log Real.pi + (Complex.digamma (3 / 4 + Complex.I * ↑τ / 2)).re) =
    -2 * (Real.log 2 + Real.log Real.pi) + 2 * (Complex.digamma (1 / 2 + Complex.I * ↑τ)).re
  linarith

/-- Exact evaluation of the sum of the even and odd archimedean multipliers at `τ = 0` in terms of
`Real.log` and `Real.eulerMascheroniConstant`. -/
theorem archimedeanMultiplier_zero_add_oddArchimedeanMultiplier_zero :
    archimedeanMultiplier 0 + oddArchimedeanMultiplier 0 =
      -2 * Real.log (8 * Real.pi) - 2 * Real.eulerMascheroniConstant := by
  rw [archimedeanMultiplier_add_oddArchimedeanMultiplier 0]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  rw [Complex.digamma_one_half]
  have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) :=
    (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hre : ((-2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) : ℂ)).re =
      -2 * Real.log 2 - Real.eulerMascheroniConstant := by rw [hlog2]; norm_cast
  have hlog8 : Real.log (8 * Real.pi) = 2 * Real.log 2 + Real.log (2 * Real.pi) := by
    rw [show (8 : ℝ) * Real.pi = 2 ^ 2 * (2 * Real.pi) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hre, hlog8]
  ring

/-- Three-piece additive decomposition `D(y) = D_∞(y) + D_pole(y) + D_prime(y)` of the truncated
Weil distribution kernel on `[0, L]`. -/
def weilKernelDecomp (D_inf D_pole D_prime : ℝ → ℝ) (y : ℝ) : ℝ :=
  D_inf y + D_pole y + D_prime y

/-- Definitional expansion of `weilKernelDecomp`. -/
theorem weilKernelDecomp_def (D_inf D_pole D_prime : ℝ → ℝ) (y : ℝ) :
    weilKernelDecomp D_inf D_pole D_prime y = D_inf y + D_pole y + D_prime y :=
  rfl

/-- Finite prime-power sum `∑_{1 ≤ n ≤ ⌊c⌋, IsPrimePow n} (Λ(n) / √n) w(n, y)` truncated at
cutoff parameter `c`. -/
def primePieceSum (c : ℝ) (w : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊c⌋₊).filter IsPrimePow,
    ArithmeticFunction.vonMangoldt n / Real.sqrt n * w n y

/-- Definitional expansion of `primePieceSum`. -/
theorem primePieceSum_def (c : ℝ) (w : ℕ → ℝ → ℝ) (y : ℝ) :
    primePieceSum c w y =
      ∑ n ∈ (Finset.Icc 1 ⌊c⌋₊).filter IsPrimePow,
        ArithmeticFunction.vonMangoldt n / Real.sqrt n * w n y :=
  rfl

/-- The finite set of prime numbers `p` with `1 ≤ p ≤ c`. -/
def primesUpTo (c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 c).filter Nat.Prime

/-- Definitional expansion of `primesUpTo`. -/
theorem primesUpTo_def (c : ℕ) :
    primesUpTo c = (Finset.Icc 1 c).filter Nat.Prime :=
  rfl

/-- `primesUpTo c` agrees with `Nat.primesLE c`. -/
theorem primesUpTo_eq_primesLE (c : ℕ) :
    primesUpTo c = Nat.primesLE c :=
  (Nat.primesLE_eq_filter_Icc_one c).symm

/-- Cardinality of `primesUpTo c` equals `Nat.primeCounting c`. -/
@[simp, grind =]
theorem card_primesUpTo (c : ℕ) :
    (primesUpTo c).card = Nat.primeCounting c := by
  rw [primesUpTo_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

/-- Composite-cutoff prime-set invariance across `c = 13 → 14`: since `14` is composite,
`primesUpTo 14 = primesUpTo 13`. -/
theorem primesUpTo_14_eq_primesUpTo_13 : primesUpTo 14 = primesUpTo 13 := by decide

/-- There are exactly `6` primes up to `13` (`{2, 3, 5, 7, 11, 13}`). -/
theorem primeCounting_13 : Nat.primeCounting 13 = 6 := by decide

/-- There are exactly `6` primes up to `14`. -/
theorem primeCounting_14 : Nat.primeCounting 14 = 6 := by decide

/-- Equality of prime counts `π(14) = π(13)`. -/
theorem primeCounting_14_eq_primeCounting_13 :
    Nat.primeCounting 14 = Nat.primeCounting 13 := by decide

/-- Strict interval extension `log 13 < log 14` accompanying the unchanged prime set at
`c = 13 → 14`. -/
theorem log_13_lt_log_14 : Real.log 13 < Real.log 14 :=
  Real.log_lt_log (by norm_num) (by norm_num)

/-! ### 2. Connes–van Suijlekom `ψ`-transform, derivative, and Galerkin matrix -/

/-- The Connes–van Suijlekom `ψ`-transform
`ψ(x) = (1 / π) ∫_0^L sin(2π x (1 - y / L)) D(y) dy`. -/
def cvsPsi (L : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ y in (0 : ℝ)..L, Real.sin (2 * Real.pi * x * (1 - y / L)) * D y

/-- Definitional expansion of `cvsPsi`. -/
theorem cvsPsi_def (L : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    cvsPsi L D x =
      (1 / Real.pi) * ∫ y in (0 : ℝ)..L, Real.sin (2 * Real.pi * x * (1 - y / L)) * D y :=
  rfl

/-- `cvsPsi L D` vanishes at `x = 0`. -/
@[simp, grind =]
theorem cvsPsi_zero (L : ℝ) (D : ℝ → ℝ) : cvsPsi L D 0 = 0 := by simp [cvsPsi]

/-- `cvsPsi L D` is an odd function of `x`. -/
@[simp, grind =]
theorem cvsPsi_neg (L : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    cvsPsi L D (-x) = -cvsPsi L D x := by
  rw [cvsPsi_def, cvsPsi_def]
  have hInt :
      (∫ y in (0 : ℝ)..L, Real.sin (2 * Real.pi * (-x) * (1 - y / L)) * D y) =
        ∫ y in (0 : ℝ)..L, -(Real.sin (2 * Real.pi * x * (1 - y / L)) * D y) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show 2 * Real.pi * (-x) * (1 - y / L) = -(2 * Real.pi * x * (1 - y / L)) by ring,
      Real.sin_neg, neg_mul]
  rw [hInt, intervalIntegral.integral_neg, mul_neg]

private lemma intervalIntegrable_sin_mul_kernel {L : ℝ} {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 L) (x : ℝ) :
    IntervalIntegrable (fun y ↦ Real.sin (2 * Real.pi * x * (1 - y / L)) * D y) volume 0 L :=
  hD.continuousOn_mul (Continuous.continuousOn (by fun_prop))

/-- Additivity of `cvsPsi L` in the kernel `D`. -/
theorem cvsPsi_add {L : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hD₁ : IntervalIntegrable D₁ volume 0 L) (hD₂ : IntervalIntegrable D₂ volume 0 L) (x : ℝ) :
    cvsPsi L (fun y ↦ D₁ y + D₂ y) x = cvsPsi L D₁ x + cvsPsi L D₂ x := by
  rw [cvsPsi_def, cvsPsi_def, cvsPsi_def, ← mul_add]
  congr 1
  have h_eq : (fun y ↦ Real.sin (2 * Real.pi * x * (1 - y / L)) * (D₁ y + D₂ y)) =
      fun y ↦ Real.sin (2 * Real.pi * x * (1 - y / L)) * D₁ y +
        Real.sin (2 * Real.pi * x * (1 - y / L)) * D₂ y := by ext y; ring
  rw [h_eq, intervalIntegral.integral_add (intervalIntegrable_sin_mul_kernel hD₁ x)
    (intervalIntegrable_sin_mul_kernel hD₂ x)]

/-- Scalar homogeneity of `cvsPsi L` in the kernel `D`. -/
theorem cvsPsi_smul (L c : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    cvsPsi L (fun y ↦ c * D y) x = c * cvsPsi L D x := by
  rw [cvsPsi_def, cvsPsi_def]
  have h_eq : (fun y ↦ Real.sin (2 * Real.pi * x * (1 - y / L)) * (c * D y)) =
      fun y ↦ c * (Real.sin (2 * Real.pi * x * (1 - y / L)) * D y) := by ext y; ring
  rw [h_eq, intervalIntegral.integral_const_mul]; ring

/-- Three-piece linearity of `cvsPsi L` across `weilKernelDecomp`. -/
theorem cvsPsi_weilKernelDecomp {L : ℝ} {D_inf D_pole D_prime : ℝ → ℝ}
    (h_inf : IntervalIntegrable D_inf volume 0 L)
    (h_pole : IntervalIntegrable D_pole volume 0 L)
    (h_prime : IntervalIntegrable D_prime volume 0 L) (x : ℝ) :
    cvsPsi L (weilKernelDecomp D_inf D_pole D_prime) x =
      cvsPsi L D_inf x + cvsPsi L D_pole x + cvsPsi L D_prime x := by
  change cvsPsi L (fun y ↦ (D_inf y + D_pole y) + D_prime y) x = _
  rw [cvsPsi_add (h_inf.add h_pole) h_prime x, cvsPsi_add h_inf h_pole x]

/-- Differentiation under the integral sign for `cvsPsi L D`: for `0 < L` and integrable `D` on
`[0, L]`, `ψ'(x) = 2 ∫_0^L (1 - y / L) cos(2π x (1 - y / L)) D(y) dy`. -/
theorem hasDerivAt_cvsPsi {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 L) (x : ℝ) :
    HasDerivAt (cvsPsi L D)
      (2 * ∫ y in (0 : ℝ)..L, (1 - y / L) * Real.cos (2 * Real.pi * x * (1 - y / L)) * D y) x := by
  let F : ℝ → ℝ → ℝ := fun u y ↦ Real.sin (2 * Real.pi * u * (1 - y / L)) * D y
  let F' : ℝ → ℝ → ℝ := fun u y ↦
    2 * Real.pi * (1 - y / L) * Real.cos (2 * Real.pi * u * (1 - y / L)) * D y
  let bound : ℝ → ℝ := fun y ↦ 2 * Real.pi * |D y|
  have hD_meas : AEStronglyMeasurable D (volume.restrict (Ι (0 : ℝ) L)) :=
    (intervalIntegrable_iff.mp hD).aestronglyMeasurable
  have hF_meas : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (F u) (volume.restrict (Ι (0 : ℝ) L)) :=
    Eventually.of_forall fun u ↦
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hD_meas
  have hF_int : IntervalIntegrable (F x) volume 0 L := intervalIntegrable_sin_mul_kernel hD x
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ι (0 : ℝ) L)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hD_meas
  have h_bound : ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) L → ∀ u ∈ (univ : Set ℝ), ‖F' u y‖ ≤ bound y := by
    refine Eventually.of_forall fun y hy u _ ↦ ?_
    rw [uIoc_of_le hL.le] at hy
    have hy0 : 0 ≤ 1 - y / L := by linarith [(div_le_one hL).mpr hy.2]
    have h1 : |1 - y / L| ≤ 1 := by
      rw [abs_of_nonneg hy0]; linarith [div_nonneg hy.1.le hL.le]
    have hcos : |Real.cos (2 * Real.pi * u * (1 - y / L))| ≤ 1 := Real.abs_cos_le_one _
    calc
      ‖F' u y‖ = 2 * Real.pi * |1 - y / L| *
          |Real.cos (2 * Real.pi * u * (1 - y / L))| * |D y| := by
        change |2 * Real.pi * (1 - y / L) * Real.cos (2 * Real.pi * u * (1 - y / L)) * D y| = _
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      _ ≤ 2 * Real.pi * 1 * 1 * |D y| := by gcongr
      _ = bound y := by ring
  have h_diff : ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) L → ∀ u ∈ (univ : Set ℝ),
      HasDerivAt (fun v ↦ F v y) (F' u y) u := by
    refine Eventually.of_forall fun y _ u _ ↦ ?_
    have hlin : HasDerivAt (fun v : ℝ ↦ 2 * Real.pi * v * (1 - y / L))
        (2 * Real.pi * (1 - y / L)) u := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hasDerivAt_id u).const_mul (2 * Real.pi * (1 - y / L))
    convert hlin.sin.mul_const (D y) using 1
    dsimp [F']; ring
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound (hD.abs.const_mul (2 * Real.pi)) h_diff).2
  have hconst := hmain.const_mul (1 / Real.pi)
  set J : ℝ := ∫ y in (0 : ℝ)..L, (1 - y / L) * Real.cos (2 * Real.pi * x * (1 - y / L)) * D y
  have h2 : (∫ y in (0 : ℝ)..L, F' x y) = 2 * Real.pi * J := by
    dsimp [J]; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [F']; ring
  have hpull : (1 / Real.pi) * (∫ y in (0 : ℝ)..L, F' x y) = 2 * J := by
    rw [h2]; field_simp [Real.pi_ne_zero]
  rwa [hpull] at hconst

/-- Explicit integral formula for `deriv (cvsPsi L D) x` when `0 < L` and `D` is integrable on
`[0, L]`. -/
theorem deriv_cvsPsi {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 L) (x : ℝ) :
    deriv (cvsPsi L D) x =
      2 * ∫ y in (0 : ℝ)..L, (1 - y / L) * Real.cos (2 * Real.pi * x * (1 - y / L)) * D y :=
  (hasDerivAt_cvsPsi hL hD x).deriv

/-- Evenness of `deriv (cvsPsi L D)`, valid unconditionally for all `L`, `D`, and `x` via oddness
of `cvsPsi L D`. -/
@[simp, grind =]
theorem deriv_cvsPsi_neg (L : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    deriv (cvsPsi L D) (-x) = deriv (cvsPsi L D) x := by
  have hcomp : deriv (fun u ↦ cvsPsi L D (-u)) x = -deriv (cvsPsi L D) (-x) :=
    deriv_comp_neg (f := cvsPsi L D) x
  have hodd : (fun u ↦ cvsPsi L D (-u)) = -(cvsPsi L D) := funext (cvsPsi_neg L D)
  rw [hodd, deriv.neg] at hcomp
  change -deriv (cvsPsi L D) x = -deriv (cvsPsi L D) (-x) at hcomp
  linarith

/-- Connes–van Suijlekom Galerkin matrix entry `q_{m, n}` on integer Fourier modes:
`q_{n, n} = ψ'(n)` on the diagonal and `q_{m, n} = (ψ(m) - ψ(n)) / (m - n)` off the diagonal. -/
def cvsEntry (L : ℝ) (D : ℝ → ℝ) (m n : ℤ) : ℝ :=
  if m = n then deriv (cvsPsi L D) n
  else (cvsPsi L D m - cvsPsi L D n) / ((m : ℝ) - n)

/-- Definitional expansion of `cvsEntry`. -/
theorem cvsEntry_def (L : ℝ) (D : ℝ → ℝ) (m n : ℤ) :
    cvsEntry L D m n =
      if m = n then deriv (cvsPsi L D) n
      else (cvsPsi L D m - cvsPsi L D n) / ((m : ℝ) - n) :=
  rfl

/-- Diagonal evaluation `cvsEntry L D n n = deriv (cvsPsi L D) n`. -/
@[simp, grind =]
theorem cvsEntry_diag (L : ℝ) (D : ℝ → ℝ) (n : ℤ) :
    cvsEntry L D n n = deriv (cvsPsi L D) n := by simp [cvsEntry]

/-- Off-diagonal divided-difference formula for `cvsEntry`. -/
theorem cvsEntry_of_ne (L : ℝ) (D : ℝ → ℝ) {m n : ℤ} (hmn : m ≠ n) :
    cvsEntry L D m n = (cvsPsi L D m - cvsPsi L D n) / ((m : ℝ) - n) := by simp [cvsEntry, hmn]

/-- Unconditional symmetry `q_{m, n} = q_{n, m}` for all `L`, `D`, and `m, n : ℤ`. -/
theorem cvsEntry_symm (L : ℝ) (D : ℝ → ℝ) (m n : ℤ) :
    cvsEntry L D m n = cvsEntry L D n m := by
  by_cases hmn : m = n
  · subst hmn; rfl
  · have hnm : n ≠ m := Ne.symm hmn
    have hsub : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    have hsub' : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
    rw [cvsEntry_of_ne L D hmn, cvsEntry_of_ne L D hnm]
    field_simp [hsub, hsub']; ring

/-- Unconditional negation invariance `q_{-m, -n} = q_{m, n}` for all `L`, `D`, and `m, n : ℤ`. -/
@[simp, grind =]
theorem cvsEntry_neg_neg (L : ℝ) (D : ℝ → ℝ) (m n : ℤ) :
    cvsEntry L D (-m) (-n) = cvsEntry L D m n := by
  by_cases hmn : m = n
  · subst hmn
    rw [cvsEntry_diag, cvsEntry_diag, Int.cast_neg, deriv_cvsPsi_neg]
  · have hneg : -m ≠ -n := fun h ↦ hmn (neg_inj.mp h)
    have hsub : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
    have hsub' : -(m : ℝ) - -(n : ℝ) ≠ 0 := fun h0 ↦ hsub (by linarith)
    rw [cvsEntry_of_ne L D hneg, cvsEntry_of_ne L D hmn]
    simp only [Int.cast_neg, cvsPsi_neg]
    field_simp [hsub, hsub']; ring

/-- Symmetric integer Fourier mode index `i - N ∈ {-N, …, N}` associated with
`i : Fin (2 * N + 1)`. -/
def fourierMode (N : ℕ) (i : Fin (2 * N + 1)) : ℤ :=
  (i : ℤ) - (N : ℤ)

/-- Definitional expansion of `fourierMode`. -/
theorem fourierMode_def (N : ℕ) (i : Fin (2 * N + 1)) :
    fourierMode N i = (i : ℤ) - (N : ℤ) :=
  rfl

/-- Order-reversing involution `Fin.rev` negates the Fourier mode index. -/
@[simp, grind =]
theorem fourierMode_rev (N : ℕ) (i : Fin (2 * N + 1)) :
    fourierMode N i.rev = -fourierMode N i := by
  rw [fourierMode_def, fourierMode_def, Fin.val_rev]; omega

/-- Injectivity of `fourierMode N`. -/
theorem fourierMode_injective (N : ℕ) : Function.Injective (fourierMode N) := by
  intro i j hij; rw [fourierMode_def, fourierMode_def] at hij; ext; omega

/-- The central index `⟨N, _⟩ : Fin (2 * N + 1)` corresponds to mode `0`. -/
@[simp, grind =]
theorem fourierMode_center (N : ℕ) :
    fourierMode N ⟨N, by omega⟩ = 0 := by simp [fourierMode]

/-- The finite `(2N + 1) × (2N + 1)` Connes–van Suijlekom Galerkin matrix on modes
`-N, …, N`. -/
def cvsGalerkinMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun i j ↦ cvsEntry L D (fourierMode N i) (fourierMode N j)

/-- Definitional expansion of `cvsGalerkinMatrix`. -/
theorem cvsGalerkinMatrix_def (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    cvsGalerkinMatrix N L D =
      Matrix.of fun i j ↦ cvsEntry L D (fourierMode N i) (fourierMode N j) :=
  rfl

/-- Entrywise evaluation of `cvsGalerkinMatrix`. -/
@[simp, grind =]
theorem cvsGalerkinMatrix_apply (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (i j : Fin (2 * N + 1)) :
    cvsGalerkinMatrix N L D i j = cvsEntry L D (fourierMode N i) (fourierMode N j) :=
  rfl

/-- Real symmetry of `cvsGalerkinMatrix N L D`. -/
theorem isSymm_cvsGalerkinMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsGalerkinMatrix N L D).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, cvsEntry_symm]

/-- Self-adjointness (`Matrix.IsHermitian`) of `cvsGalerkinMatrix N L D`. -/
theorem isHermitian_cvsGalerkinMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsGalerkinMatrix N L D).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simp [cvsEntry_symm]

/-- Centrosymmetry (`Matrix.IsCentrosymmetric`) of `cvsGalerkinMatrix N L D`, reflecting parity
invariance under simultaneous reversal `i ↦ i.rev`, `j ↦ j.rev`. -/
theorem isCentrosymmetric_cvsGalerkinMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    (cvsGalerkinMatrix N L D).IsCentrosymmetric := by
  intro i j
  rw [cvsGalerkinMatrix_apply, cvsGalerkinMatrix_apply, fourierMode_rev, fourierMode_rev,
    cvsEntry_neg_neg]

/-! ### 3. Complex Fourier orthonormal basis and convolution Galerkin identity -/

/-- Complex Fourier orthonormal basis function `U_n(x) = L^{-1/2} exp(2π i n x / L)` on `[0, L]`. -/
def fourierBasisFun (L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * x / L)

/-- Definitional expansion of `fourierBasisFun`. -/
theorem fourierBasisFun_def (L : ℝ) (n : ℤ) (x : ℝ) :
    fourierBasisFun L n x =
      (Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * x / L) :=
  rfl

/-- Reflection symmetry `U_n(L - x) = U_{-n}(x)` on `[0, L]` for `0 < L`. -/
theorem fourierBasisFun_sub_self {L : ℝ} (hL : 0 < L) (n : ℤ) (x : ℝ) :
    fourierBasisFun L n (L - x) = fourierBasisFun L (-n) x := by
  rw [fourierBasisFun_def, fourierBasisFun_def]; congr 1
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hsplit :
      (2 * ↑Real.pi * Complex.I * (n : ℂ) * ↑(L - x) / ↑L : ℂ) =
        2 * ↑Real.pi * Complex.I * ((-n : ℤ) : ℂ) * ↑x / ↑L +
          (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; field_simp [hLne]; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Complex conjugation swaps mode sign: `star (U_n(x)) = U_{-n}(x)`. -/
@[simp, grind =]
theorem star_fourierBasisFun (L : ℝ) (n : ℤ) (x : ℝ) :
    star (fourierBasisFun L n x) = fourierBasisFun L (-n) x := by
  rw [fourierBasisFun_def, fourierBasisFun_def, RCLike.star_def, map_mul, ← Complex.exp_conj]
  congr 1
  · simp
  · congr 1
    simp only [Int.cast_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_ofNat]
    ring

private lemma integral_cexp_two_pi_int_div {L : ℝ} (hL : 0 < L) (k : ℤ) :
    (∫ x in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x / L)) =
      if k = 0 then (L : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) / L
    have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)) hLne
    let F : ℝ → ℂ := fun x ↦ Complex.exp (c * x) / c
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) L, HasDerivAt F (Complex.exp (c * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (c * y)) (Complex.exp (c * x) * c) x :=
        (Complex.hasDerivAt_exp (c * x)).comp x h1
      convert h2.div_const c using 1
      exact (mul_div_cancel_right₀ _ hc).symm
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * x)) volume 0 L :=
      Continuous.intervalIntegrable (by fun_prop) 0 L
    have h_eq : (∫ x in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x / L)) =
        ∫ x in (0 : ℝ)..L, Complex.exp (c * x) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp [c]; ring_nf
    rw [h_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ite_eq_right hk]
    dsimp [F]
    have hcL : c * (L : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; field_simp [hLne]
    rw [hcL, Complex.exp_int_mul_two_pi_mul_I]; simp

/-- Orthonormality of `{fourierBasisFun L n}_{n ∈ ℤ}` in `L²([0, L])` for `0 < L`. -/
theorem integral_star_fourierBasisFun_mul {L : ℝ} (hL : 0 < L) (m n : ℤ) :
    (∫ x in (0 : ℝ)..L, star (fourierBasisFun L m x) * fourierBasisFun L n x) =
      if m = n then 1 else 0 := by
  have hprod : ∀ x : ℝ,
      star (fourierBasisFun L m x) * fourierBasisFun L n x =
        ((L : ℂ)⁻¹) * Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * x / L) := by
    intro x
    rw [star_fourierBasisFun, fourierBasisFun_def, fourierBasisFun_def]
    have hsqrt : (Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ = (L : ℂ)⁻¹ := by
      rw [← mul_inv]; norm_cast; rw [Real.mul_self_sqrt hL.le]
    have hexp :
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑x / ↑L) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑L) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(n - m) * ↑x / ↑L) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑x / ↑L) *
          ((Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑L))
        = ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑x / ↑L) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑L)) := by ring
      _ = (L : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(n - m) * ↑x / ↑L) := by
        rw [hsqrt, hexp]
  have hprod' :
      (∫ x in (0 : ℝ)..L, star (fourierBasisFun L m x) * fourierBasisFun L n x) =
        (L : ℂ)⁻¹ * ∫ x in (0 : ℝ)..L,
          Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * x / L) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ hprod x
  rw [hprod', integral_cexp_two_pi_int_div hL (n - m)]
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  by_cases hmn : m = n
  · subst hmn; simp [hLne]
  · simp [hmn, sub_ne_zero.mpr (Ne.symm hmn)]

private lemma inner_shift_integral_fourierBasisFun {L : ℝ} (hL : 0 < L) (m n : ℤ) (u : ℝ) :
    (∫ y in (0 : ℝ)..(L - u),
        (star (fourierBasisFun L m (y + u)) * fourierBasisFun L n y +
          star (fourierBasisFun L m y) * fourierBasisFun L n (y + u))) =
      if m = n then
        (2 * (1 - u / L) * Real.cos (2 * Real.pi * (n : ℝ) * (1 - u / L)) : ℂ)
      else
        ((((1 / Real.pi) * Real.sin (2 * Real.pi * (m : ℝ) * (1 - u / L)) -
          (1 / Real.pi) * Real.sin (2 * Real.pi * (n : ℝ) * (1 - u / L))) /
            ((m : ℝ) - n) : ℝ) : ℂ) := by
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hsqrt : (Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ = (L : ℂ)⁻¹ := by
    rw [← mul_inv]; norm_cast; rw [Real.mul_self_sqrt hL.le]
  set α : ℂ := 2 * Real.pi * Complex.I / L
  have hterm : ∀ y : ℝ,
      star (fourierBasisFun L m (y + u)) * fourierBasisFun L n y +
        star (fourierBasisFun L m y) * fourierBasisFun L n (y + u) =
      (L : ℂ)⁻¹ * (Complex.exp (-α * m * u) + Complex.exp (α * n * u)) *
        Complex.exp (α * (n - m) * y) := by
    intro y
    rw [star_fourierBasisFun, star_fourierBasisFun, fourierBasisFun_def, fourierBasisFun_def,
      fourierBasisFun_def, fourierBasisFun_def]
    have he1 :
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑(y + u) / ↑L) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑y / ↑L) =
        Complex.exp (-α * m * u) * Complex.exp (α * (n - m) * y) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [α]; push_cast; field_simp [hLne]
      ring
    have he2 :
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑y / ↑L) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑(y + u) / ↑L) =
        Complex.exp (α * n * u) * Complex.exp (α * (n - m) * y) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [α]; push_cast; field_simp [hLne]
      ring
    calc
      (Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑(y + u) / ↑L) *
          ((Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑y / ↑L)) +
        (Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑y / ↑L) *
          ((Real.sqrt L : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑(y + u) / ↑L))
        = ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑(y + u) / ↑L) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑y / ↑L) +
            Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑y / ↑L) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑(y + u) / ↑L)) := by ring
      _ = (L : ℂ)⁻¹ * (Complex.exp (-α * m * u) + Complex.exp (α * n * u)) *
            Complex.exp (α * (n - m) * y) := by rw [hsqrt, he1, he2]; ring
  simp_rw [hterm, intervalIntegral.integral_const_mul]
  have hexp_shift : ∀ k : ℤ,
      Complex.exp (α * k * (L - u)) = Complex.exp (-α * k * u) ∧
        Complex.exp (-(α * k * (L - u))) = Complex.exp (α * k * u) := by
    intro k
    constructor
    · rw [show α * k * (L - u) = -α * k * u + (k : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp [α]; field_simp [hLne]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [show -(α * k * (L - u)) =
          α * k * u + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp [α]; push_cast; field_simp [hLne]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  by_cases hmn : m = n
  · subst hmn
    have hconst : (∫ y in (0 : ℝ)..(L - u), Complex.exp (α * ((m : ℂ) - m) * y)) =
        ((L - u : ℝ) : ℂ) := by simp [Complex.real_smul]
    rw [hconst, ite_eq_left rfl]
    set θ : ℝ := 2 * Real.pi * (m : ℝ) * (1 - u / L)
    have harg : α * m * (L - u) = (θ : ℂ) * Complex.I := by
      dsimp [α, θ]; push_cast; field_simp [hLne]
    have hcos : Complex.exp (-α * m * u) + Complex.exp (α * m * u) = 2 * (Real.cos θ : ℂ) := by
      rw [← (hexp_shift m).1, ← (hexp_shift m).2, harg,
        show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos]
      ring
    rw [hcos]; push_cast; field_simp [hLne]
  · rw [ite_eq_right hmn]
    set c : ℂ := α * (n - m)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hα : α ≠ 0 := div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hLne
    have hc : c ≠ 0 := mul_ne_zero hα (by exact_mod_cast sub_ne_zero.mpr (Ne.symm hmn))
    let F : ℝ → ℂ := fun y ↦ Complex.exp (c * y) / c
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) (L - u), HasDerivAt F (Complex.exp (c * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (Complex.exp (c * y) * c) y :=
        (Complex.hasDerivAt_exp (c * y)).comp y h1
      convert h2.div_const c using 1
      exact (mul_div_cancel_right₀ _ hc).symm
    have hint : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (c * y)) volume 0 (L - u) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (L - u)
    have hInt : (∫ y in (0 : ℝ)..(L - u), Complex.exp (α * (n - m) * y)) =
        (Complex.exp (c * (L - u : ℝ)) - 1) / c := by
      change (∫ y in (0 : ℝ)..(L - u), Complex.exp (c * y)) = _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp [F]; simp [sub_div]
    have hexpL : Complex.exp (c * (L - u : ℝ)) = Complex.exp (-c * u) := by
      rw [show c * (L - u : ℝ) = -c * u + ((n - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp [c, α]; push_cast; field_simp [hLne]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hInt, hexpL]
    have hprod_exp :
        (Complex.exp (-α * m * u) + Complex.exp (α * n * u)) * (Complex.exp (-c * u) - 1) =
          (Complex.exp (-α * n * u) - Complex.exp (α * n * u)) -
            (Complex.exp (-α * m * u) - Complex.exp (α * m * u)) := by
      calc
        (Complex.exp (-α * m * u) + Complex.exp (α * n * u)) * (Complex.exp (-c * u) - 1)
          = Complex.exp ((-α * m * u) + (-c * u)) + Complex.exp ((α * n * u) + (-c * u)) -
              Complex.exp (-α * m * u) - Complex.exp (α * n * u) := by
            rw [Complex.exp_add, Complex.exp_add]; ring
        _ = (Complex.exp (-α * n * u) - Complex.exp (α * n * u)) -
              (Complex.exp (-α * m * u) - Complex.exp (α * m * u)) := by
            rw [show (-α * m * u) + (-c * u) = -α * n * u by dsimp [c]; ring,
              show (α * n * u) + (-c * u) = α * m * u by dsimp [c]; ring]; ring
    have hsin_k : ∀ k : ℤ,
        Complex.exp (-α * k * u) - Complex.exp (α * k * u) =
          (2 * Complex.I) * (Real.sin (2 * Real.pi * (k : ℝ) * (1 - u / L)) : ℂ) := by
      intro k
      set θ : ℝ := 2 * Real.pi * (k : ℝ) * (1 - u / L)
      have harg : α * k * (L - u) = (θ : ℂ) * Complex.I := by
        dsimp [α, θ]; push_cast; field_simp [hLne]
      rw [← (hexp_shift k).1, ← (hexp_shift k).2, harg,
        show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_sin]
      ring
    rw [show (L : ℂ)⁻¹ * (Complex.exp (-α * m * u) + Complex.exp (α * n * u)) *
          ((Complex.exp (-c * u) - 1) / c) =
        ((L : ℂ)⁻¹ / c) * ((Complex.exp (-α * m * u) + Complex.exp (α * n * u)) *
          (Complex.exp (-c * u) - 1)) by ring, hprod_exp, hsin_k n, hsin_k m]
    have hmn_ne : (m : ℂ) - n ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmn
    have hnm_ne : (n : ℂ) - m ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hmn)
    dsimp [c, α]; push_cast
    field_simp [hLne, hpi, Complex.I_ne_zero, hmn_ne, hnm_ne]
    ring_nf

private lemma double_triangle_integral_swap {L : ℝ} (hL : 0 ≤ L) {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn G.uncurry (Icc 0 L ×ˢ Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, ∫ u in (0 : ℝ)..x, G x u) =
      ∫ u in (0 : ℝ)..L, ∫ x in u..L, G x u := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let F : ℝ → ℝ → ℂ := fun x u ↦ S.indicator G.uncurry (x, u)
  have hG_int : IntegrableOn G.uncurry (uIoc 0 L ×ˢ uIoc 0 L) volume :=
    (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (by rw [uIoc_of_le hL]; exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hF_int : IntegrableOn F.uncurry (uIoc 0 L ×ˢ uIoc 0 L) volume :=
    hG_int.indicator hS
  have hlhs :
      (∫ x in (0 : ℝ)..L, ∫ u in (0 : ℝ)..x, G x u) =
        ∫ x in (0 : ℝ)..L, ∫ u in (0 : ℝ)..L, F x u := by
    rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hL]
    have hind : (fun u ↦ F x u) = indicator (Iio x) (fun u ↦ G x u) := by
      ext u; by_cases hux : u < x <;> simp [F, S, hux]
    have hset : Iio x ∩ Ioc 0 L = Ioo 0 x := by
      ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨hux, hu0, _⟩ ↦ ⟨hu0, hux⟩, fun ⟨hu0, hux⟩ ↦ ⟨hux, hu0, hux.le.trans hx.2⟩⟩
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hrhs :
      (∫ u in (0 : ℝ)..L, ∫ x in u..L, G x u) =
        ∫ u in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, F x u := by
    rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hL]
    have hind : (fun x ↦ F x u) = indicator (Ioi u) (fun x ↦ G x u) := by
      ext x; by_cases hux : u < x <;> simp [F, S, hux]
    have hset : Ioi u ∩ Ioc 0 L = Ioc u L := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun ⟨hux, _, hxL⟩ ↦ ⟨hux, hxL⟩, fun ⟨hux, hxL⟩ ↦ ⟨hux, hu.1.trans hux, hxL⟩⟩
    rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hset]
  rw [hlhs, hrhs, intervalIntegral_intervalIntegral_swap hF_int]

private lemma double_sum_triangle_integral_swap {L : ℝ} (hL : 0 ≤ L) {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn G.uncurry (Icc 0 L ×ˢ Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, ∫ u in (0 : ℝ)..(L - x), G x u) =
      ∫ u in (0 : ℝ)..L, ∫ x in (0 : ℝ)..(L - u), G x u := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 < L}
  have hS : MeasurableSet S := measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  let F : ℝ → ℝ → ℂ := fun x u ↦ S.indicator G.uncurry (x, u)
  have hG_int : IntegrableOn G.uncurry (uIoc 0 L ×ˢ uIoc 0 L) volume :=
    (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (by rw [uIoc_of_le hL]; exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hF_int : IntegrableOn F.uncurry (uIoc 0 L ×ˢ uIoc 0 L) volume :=
    hG_int.indicator hS
  have hlhs :
      (∫ x in (0 : ℝ)..L, ∫ u in (0 : ℝ)..(L - x), G x u) =
        ∫ x in (0 : ℝ)..L, ∫ u in (0 : ℝ)..L, F x u := by
    rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2), intervalIntegral.integral_of_le hL]
    have hind : (fun u ↦ F x u) = indicator (Iio (L - x)) (fun u ↦ G x u) := by
      ext u; dsimp [F]
      by_cases hux : u < L - x
      · rw [indicator_of_mem (by dsimp [S]; linarith), indicator_of_mem hux]; rfl
      · rw [indicator_of_notMem (by dsimp [S]; linarith), indicator_of_notMem hux]
    have hset : Iio (L - x) ∩ Ioc 0 L = Ioo 0 (L - x) := by
      ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨huLx, hu0, _⟩ ↦ ⟨hu0, huLx⟩,
        fun ⟨hu0, huLx⟩ ↦ ⟨huLx, hu0, by linarith [hx.1]⟩⟩
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hrhs :
      (∫ u in (0 : ℝ)..L, ∫ x in (0 : ℝ)..(L - u), G x u) =
        ∫ u in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, F x u := by
    rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2), intervalIntegral.integral_of_le hL]
    have hind : (fun x ↦ F x u) = indicator (Iio (L - u)) (fun x ↦ G x u) := by
      ext x; dsimp [F]
      by_cases hxu : x < L - u
      · rw [indicator_of_mem (by dsimp [S]; linarith), indicator_of_mem hxu]; rfl
      · rw [indicator_of_notMem (by dsimp [S]; linarith), indicator_of_notMem hxu]
    have hset : Iio (L - u) ∩ Ioc 0 L = Ioo 0 (L - u) := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨hxLu, hx0, _⟩ ↦ ⟨hx0, hxLu⟩,
        fun ⟨hx0, hxLu⟩ ↦ ⟨hxLu, hx0, by linarith [hu.1]⟩⟩
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hlhs, hrhs, intervalIntegral_intervalIntegral_swap hF_int]

/-- Double-integral convolution Galerkin identity on `[0, L]`: for `0 < L` and continuous `D` on
`[0, L]`, the matrix element of the symmetric convolution kernel `D(|x - y|)` in the complex
Fourier basis `{fourierBasisFun L n}_{n ∈ ℤ}` equals `cvsEntry L D m n`. -/
theorem integral_fourierBasisFun_convolution_eq_cvsEntry {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc 0 L)) (m n : ℤ) :
    (∫ x in (0 : ℝ)..L,
        ∫ y in (0 : ℝ)..L,
          star (fourierBasisFun L m x) * fourierBasisFun L n y * (D |x - y| : ℂ)) =
      (cvsEntry L D m n : ℂ) := by
  have hD_c : ContinuousOn (fun t : ℝ ↦ (D t : ℂ)) (Icc 0 L) :=
    Complex.continuous_ofReal.comp_continuousOn hD
  let D_ext : ℝ → ℂ := fun u ↦ (D (max 0 (min L u)) : ℂ)
  have hD_ext_cont : Continuous D_ext :=
    hD_c.comp_continuous (by fun_prop) fun _ ↦ ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
  have hD_ext_eq : ∀ u ∈ Icc (0 : ℝ) L, D_ext u = (D u : ℂ) := fun u hu ↦ by
    dsimp [D_ext]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let G₁ : ℝ → ℝ → ℂ := fun x u ↦
    star (fourierBasisFun L m x) * fourierBasisFun L n (x - u) * D_ext u
  let G₂ : ℝ → ℝ → ℂ := fun x u ↦
    star (fourierBasisFun L m x) * fourierBasisFun L n (x + u) * D_ext u
  have hG₁_cont : Continuous G₁.uncurry := by
    change Continuous fun p : ℝ × ℝ ↦
      star (fourierBasisFun L m p.1) * fourierBasisFun L n (p.1 - p.2) * D_ext p.2
    unfold fourierBasisFun; fun_prop
  have hG₂_cont : Continuous G₂.uncurry := by
    change Continuous fun p : ℝ × ℝ ↦
      star (fourierBasisFun L m p.1) * fourierBasisFun L n (p.1 + p.2) * D_ext p.2
    unfold fourierBasisFun; fun_prop
  have hsplit_inner : ∀ x ∈ Icc (0 : ℝ) L,
      (∫ y in (0 : ℝ)..L,
          star (fourierBasisFun L m x) * fourierBasisFun L n y * (D |x - y| : ℂ)) =
        (∫ u in (0 : ℝ)..x, G₁ x u) + ∫ u in (0 : ℝ)..(L - x), G₂ x u := by
    intro x hx
    let fy : ℝ → ℂ := fun y ↦
      star (fourierBasisFun L m x) * fourierBasisFun L n y * (D |x - y| : ℂ)
    have hcont_y : ContinuousOn fy (Icc 0 L) := by
      refine ContinuousOn.mul (Continuous.continuousOn ?_) ?_
      · unfold fourierBasisFun; fun_prop
      · refine hD_c.comp (Continuous.continuousOn (by fun_prop)) fun y hy ↦ ?_
        rw [mem_Icc] at hx hy ⊢
        exact ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcont_y.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      ((hcont_y.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)]
    congr 1
    · have hsub1 : (∫ u in (0 : ℝ)..x, fy (x - u)) = ∫ y in x - x..x - 0, fy y :=
        intervalIntegral.integral_comp_sub_left fy x
      rw [sub_self, sub_zero] at hsub1; rw [← hsub1]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hx.1] at hu
      dsimp [fy, G₁]
      rw [sub_sub_cancel, abs_of_nonneg hu.1, hD_ext_eq u ⟨hu.1, hu.2.trans hx.2⟩]
    · have hLx : 0 ≤ L - x := sub_nonneg.mpr hx.2
      have hsub2 : (∫ u in (0 : ℝ)..(L - x), fy (x + u)) = ∫ y in x + 0..x + (L - x), fy y :=
        intervalIntegral.integral_comp_add_left fy x
      rw [add_zero, show x + (L - x) = L by ring] at hsub2; rw [← hsub2]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hLx] at hu
      dsimp [fy, G₂]
      rw [show x - (x + u) = -u by ring, abs_neg, abs_of_nonneg hu.1,
        hD_ext_eq u ⟨hu.1, by linarith [hx.1, hu.2]⟩]
  have hcont_I₁ : Continuous fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, G₁ x u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG₁_cont continuous_id
  have hcont_I₂ : Continuous fun x : ℝ ↦ ∫ u in (0 : ℝ)..(L - x), G₂ x u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG₂_cont
      (continuous_const.sub continuous_id)
  have hlhs_congr :
      (∫ x in (0 : ℝ)..L,
          ∫ y in (0 : ℝ)..L,
            star (fourierBasisFun L m x) * fourierBasisFun L n y * (D |x - y| : ℂ)) =
        ∫ x in (0 : ℝ)..L,
          ((∫ u in (0 : ℝ)..x, G₁ x u) + ∫ u in (0 : ℝ)..(L - x), G₂ x u) :=
    intervalIntegral.integral_congr fun x hx ↦ hsplit_inner x (uIcc_of_le hL.le ▸ hx)
  rw [hlhs_congr,
    intervalIntegral.integral_add (hcont_I₁.intervalIntegrable 0 L)
      (hcont_I₂.intervalIntegrable 0 L),
    double_triangle_integral_swap hL.le hG₁_cont.continuousOn,
    double_sum_triangle_integral_swap hL.le hG₂_cont.continuousOn]
  have hshift_G₁ : ∀ u ∈ Icc (0 : ℝ) L,
      (∫ x in u..L, G₁ x u) =
        (∫ y in (0 : ℝ)..(L - u),
          star (fourierBasisFun L m (y + u)) * fourierBasisFun L n y) * (D u : ℂ) := by
    intro u hu
    have hcomp :
        (∫ y in (0 : ℝ)..(L - u), G₁ (y + u) u) = ∫ x in 0 + u..(L - u) + u, G₁ x u :=
      intervalIntegral.integral_comp_add_right (fun x ↦ G₁ x u) u
    rw [zero_add, sub_add_cancel] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      dsimp [G₁]; rw [add_sub_cancel_right, hD_ext_eq u hu]
  have hshift_G₂ : ∀ u ∈ Icc (0 : ℝ) L,
      (∫ x in (0 : ℝ)..(L - u), G₂ x u) =
        (∫ y in (0 : ℝ)..(L - u),
          star (fourierBasisFun L m y) * fourierBasisFun L n (y + u)) * (D u : ℂ) := fun u hu ↦ by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [G₂]; rw [hD_ext_eq u hu]
  have hG₁_swap : Continuous (Function.uncurry fun u x ↦ G₁ x u) :=
    hG₁_cont.comp continuous_swap
  have hG₂_swap : Continuous (Function.uncurry fun u x ↦ G₂ x u) :=
    hG₂_cont.comp continuous_swap
  have hcont_R₁ : Continuous fun u : ℝ ↦ ∫ x in u..L, G₁ x u := by
    have hc : Continuous fun u : ℝ ↦ -(∫ x in L..u, G₁ x u) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hG₁_swap continuous_id).neg
    rwa [show (fun u : ℝ ↦ ∫ x in u..L, G₁ x u) = fun u : ℝ ↦ -(∫ x in L..u, G₁ x u) from
      funext fun u ↦ intervalIntegral.integral_symm L u]
  have hcont_R₂ : Continuous fun u : ℝ ↦ ∫ x in (0 : ℝ)..(L - u), G₂ x u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hG₂_swap (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_add (hcont_R₁.intervalIntegrable 0 L)
    (hcont_R₂.intervalIntegrable 0 L)]
  have hcomb :
      (∫ u in (0 : ℝ)..L, ((∫ x in u..L, G₁ x u) + ∫ x in (0 : ℝ)..(L - u), G₂ x u)) =
        ∫ u in (0 : ℝ)..L,
          (∫ y in (0 : ℝ)..(L - u),
            (star (fourierBasisFun L m (y + u)) * fourierBasisFun L n y +
              star (fourierBasisFun L m y) * fourierBasisFun L n (y + u))) * (D u : ℂ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hL.le] at hu
    rw [hshift_G₁ u hu, hshift_G₂ u hu, ← add_mul]; congr 1
    have hc1 : IntervalIntegrable
        (fun y ↦ star (fourierBasisFun L m (y + u)) * fourierBasisFun L n y) volume 0 (L - u) := by
      refine Continuous.intervalIntegrable ?_ 0 (L - u); unfold fourierBasisFun; fun_prop
    have hc2 : IntervalIntegrable
        (fun y ↦ star (fourierBasisFun L m y) * fourierBasisFun L n (y + u)) volume 0 (L - u) := by
      refine Continuous.intervalIntegrable ?_ 0 (L - u); unfold fourierBasisFun; fun_prop
    exact (intervalIntegral.integral_add hc1 hc2).symm
  rw [hcomb]
  have hD_int : IntervalIntegrable D volume 0 L := hD.intervalIntegrable_of_Icc hL.le
  by_cases hmn : m = n
  · subst hmn
    rw [cvsEntry_diag, deriv_cvsPsi hL hD_int m]
    have hdiag :
        (∫ u in (0 : ℝ)..L,
            (∫ y in (0 : ℝ)..(L - u),
              (star (fourierBasisFun L m (y + u)) * fourierBasisFun L m y +
                star (fourierBasisFun L m y) * fourierBasisFun L m (y + u))) * (D u : ℂ)) =
          ∫ u in (0 : ℝ)..L,
            ((2 * ((1 - u / L) * Real.cos (2 * Real.pi * (m : ℝ) * (1 - u / L)) * D u) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [inner_shift_integral_fourierBasisFun hL m m u, ite_eq_left rfl]; push_cast; ring
    rw [hdiag, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  · rw [cvsEntry_of_ne L D hmn]
    have hoff :
        (∫ u in (0 : ℝ)..L,
            (∫ y in (0 : ℝ)..(L - u),
              (star (fourierBasisFun L m (y + u)) * fourierBasisFun L n y +
                star (fourierBasisFun L m y) * fourierBasisFun L n (y + u))) * (D u : ℂ)) =
          ∫ u in (0 : ℝ)..L,
            ((((1 / Real.pi) * (Real.sin (2 * Real.pi * (m : ℝ) * (1 - u / L)) * D u) -
              (1 / Real.pi) * (Real.sin (2 * Real.pi * (n : ℝ) * (1 - u / L)) * D u)) /
                ((m : ℝ) - n) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [inner_shift_integral_fourierBasisFun hL m n u, ite_eq_right hmn]; push_cast; ring
    rw [hoff, intervalIntegral.integral_ofReal]; congr 1
    rw [intervalIntegral.integral_div]; congr 1
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_sin_mul_kernel hD_int m).const_mul (1 / Real.pi))
      ((intervalIntegrable_sin_mul_kernel hD_int n).const_mul (1 / Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl

/-! ### 4. Exact equivalence with the Connes–Consani–Moscovici (CCM) matrix -/

/-- The Connes–Consani–Moscovici sine coefficient
`b_n = -(1 / π) ∫_0^L sin(2π n y / L) D(y) dy`. -/
def ccmB (L : ℝ) (D : ℝ → ℝ) (n : ℤ) : ℝ :=
  -(1 / Real.pi) * ∫ y in (0 : ℝ)..L, Real.sin (2 * Real.pi * (n : ℝ) * y / L) * D y

/-- Definitional expansion of `ccmB`. -/
theorem ccmB_def (L : ℝ) (D : ℝ → ℝ) (n : ℤ) :
    ccmB L D n =
      -(1 / Real.pi) * ∫ y in (0 : ℝ)..L, Real.sin (2 * Real.pi * (n : ℝ) * y / L) * D y :=
  rfl

/-- Integer-mode periodicity identity `sin(2π n (1 - y / L)) = -sin(2π n y / L)` for `L ≠ 0`. -/
theorem sin_two_pi_int_one_sub {L : ℝ} (hL : L ≠ 0) (n : ℤ) (y : ℝ) :
    Real.sin (2 * Real.pi * (n : ℝ) * (1 - y / L)) =
      -Real.sin (2 * Real.pi * (n : ℝ) * y / L) := by
  rw [show 2 * Real.pi * (n : ℝ) * (1 - y / L) =
      -(2 * Real.pi * (n : ℝ) * y / L) + (n : ℝ) * (2 * Real.pi) by field_simp [hL]; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_neg]

private lemma cos_two_pi_int_one_sub {L : ℝ} (hL : L ≠ 0) (n : ℤ) (y : ℝ) :
    Real.cos (2 * Real.pi * (n : ℝ) * (1 - y / L)) =
      Real.cos (2 * Real.pi * (n : ℝ) * y / L) := by
  rw [show 2 * Real.pi * (n : ℝ) * (1 - y / L) =
      -(2 * Real.pi * (n : ℝ) * y / L) + (n : ℝ) * (2 * Real.pi) by field_simp [hL]; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- At integer arguments `n : ℤ`, `cvsPsi L D n` coincides identically with `ccmB L D n`
whenever `L ≠ 0` (without any integrability restriction on `D`). -/
theorem cvsPsi_int_eq_ccmB {L : ℝ} (hL : L ≠ 0) (D : ℝ → ℝ) (n : ℤ) :
    cvsPsi L D n = ccmB L D n := by
  rw [cvsPsi_def, ccmB_def]
  have hInt :
      (∫ y in (0 : ℝ)..L, Real.sin (2 * Real.pi * (n : ℝ) * (1 - y / L)) * D y) =
        ∫ y in (0 : ℝ)..L, -(Real.sin (2 * Real.pi * (n : ℝ) * y / L) * D y) :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [sin_two_pi_int_one_sub hL n y, neg_mul]
  rw [hInt, intervalIntegral.integral_neg]; ring

/-- Connes–Consani–Moscovici Galerkin matrix entry `τ_{m, n}` on integer modes:
`2 ∫_0^L (1 - y / L) cos(2π n y / L) D(y) dy` on the diagonal and `(b_m - b_n) / (m - n)` off
the diagonal. -/
def ccmEntry (L : ℝ) (D : ℝ → ℝ) (m n : ℤ) : ℝ :=
  if m = n then
    2 * ∫ y in (0 : ℝ)..L, (1 - y / L) * Real.cos (2 * Real.pi * (n : ℝ) * y / L) * D y
  else
    (ccmB L D m - ccmB L D n) / ((m : ℝ) - n)

/-- Definitional expansion of `ccmEntry`. -/
theorem ccmEntry_def (L : ℝ) (D : ℝ → ℝ) (m n : ℤ) :
    ccmEntry L D m n =
      if m = n then
        2 * ∫ y in (0 : ℝ)..L, (1 - y / L) * Real.cos (2 * Real.pi * (n : ℝ) * y / L) * D y
      else
        (ccmB L D m - ccmB L D n) / ((m : ℝ) - n) :=
  rfl

/-- Finite `(2N + 1) × (2N + 1)` Connes–Consani–Moscovici Galerkin matrix on modes `-N, …, N`. -/
def ccmGalerkinMatrix (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun i j ↦ ccmEntry L D (fourierMode N i) (fourierMode N j)

/-- Definitional expansion of `ccmGalerkinMatrix`. -/
theorem ccmGalerkinMatrix_def (N : ℕ) (L : ℝ) (D : ℝ → ℝ) :
    ccmGalerkinMatrix N L D =
      Matrix.of fun i j ↦ ccmEntry L D (fourierMode N i) (fourierMode N j) :=
  rfl

/-- Entrywise evaluation of `ccmGalerkinMatrix`. -/
@[simp, grind =]
theorem ccmGalerkinMatrix_apply (N : ℕ) (L : ℝ) (D : ℝ → ℝ) (i j : Fin (2 * N + 1)) :
    ccmGalerkinMatrix N L D i j = ccmEntry L D (fourierMode N i) (fourierMode N j) :=
  rfl

/-- Off-diagonal equality between the `CCM` divided difference `(b_m - b_n) / (m - n)` and
`cvsEntry L D m n` for `m ≠ n` and `L ≠ 0`, requiring no integrability hypothesis on `D`. -/
theorem ccmEntry_eq_cvsEntry_of_ne {L : ℝ} (hL : L ≠ 0) (D : ℝ → ℝ) {m n : ℤ} (hmn : m ≠ n) :
    (ccmB L D m - ccmB L D n) / ((m : ℝ) - n) = cvsEntry L D m n := by
  rw [cvsEntry_of_ne L D hmn, cvsPsi_int_eq_ccmB hL D m, cvsPsi_int_eq_ccmB hL D n]

/-- Exact entrywise equality `ccmEntry L D m n = cvsEntry L D m n` for all `m, n : ℤ` when
`0 < L` and `D` is integrable on `[0, L]`. -/
theorem ccmEntry_eq_cvsEntry {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 L) (m n : ℤ) :
    ccmEntry L D m n = cvsEntry L D m n := by
  by_cases hmn : m = n
  · subst hmn
    rw [ccmEntry_def, ite_eq_left rfl, cvsEntry_diag, deriv_cvsPsi hL hD m]; congr 1
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [cos_two_pi_int_one_sub hL.ne' m y]
  · rw [ccmEntry_def, ite_eq_right hmn, ccmEntry_eq_cvsEntry_of_ne hL.ne' D hmn]

/-- Exact matrix identity `ccmGalerkinMatrix N L D = cvsGalerkinMatrix N L D` (no sign flip) for
`0 < L` and integrable `D` on `[0, L]`. -/
theorem ccmGalerkinMatrix_eq_cvsGalerkinMatrix (N : ℕ) {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 L) :
    ccmGalerkinMatrix N L D = cvsGalerkinMatrix N L D := by
  ext i j
  rw [ccmGalerkinMatrix_apply, cvsGalerkinMatrix_apply, ccmEntry_eq_cvsEntry hL hD]

/-! ### 5. Numerically stable trigonometric kernel and Taylor fallback bound -/

/-- Direct oscillatory antiderivative `(exp(i β L) - 1) / (i β)`, prone to subtractive
cancellation when `|β|` is small. -/
def unstableTrigKernel (β L : ℝ) : ℂ :=
  (Complex.exp (Complex.I * β * L) - 1) / (Complex.I * β)

/-- Definitional expansion of `unstableTrigKernel`. -/
theorem unstableTrigKernel_def (β L : ℝ) :
    unstableTrigKernel β L = (Complex.exp (Complex.I * β * L) - 1) / (Complex.I * β) :=
  rfl

/-- Cancellation-free trigonometric reformulation
`sin(β L) / β + 2 i sin²(β L / 2) / β`. -/
def stableTrigKernel (β L : ℝ) : ℂ :=
  (Real.sin (β * L) / β : ℝ) + 2 * Complex.I * (Real.sin (β * L / 2) ^ 2 / β : ℝ)

/-- Definitional expansion of `stableTrigKernel`. -/
theorem stableTrigKernel_def (β L : ℝ) :
    stableTrigKernel β L =
      (Real.sin (β * L) / β : ℝ) + 2 * Complex.I * (Real.sin (β * L / 2) ^ 2 / β : ℝ) :=
  rfl

/-- Exact algebraic equivalence between the direct kernel `(exp(i β L) - 1) / (i β)` and the
numerically stable half-angle form `sin(β L) / β + 2 i sin²(β L / 2) / β` for all `β ≠ 0`. -/
theorem unstableTrigKernel_eq_stableTrigKernel {β : ℝ} (hβ : β ≠ 0) (L : ℝ) :
    unstableTrigKernel β L = stableTrigKernel β L := by
  rw [unstableTrigKernel_def, stableTrigKernel_def]
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hexp : Complex.exp (Complex.I * β * L) =
      (Real.cos (β * L) : ℂ) + (Real.sin (β * L) : ℂ) * Complex.I := by
    rw [show Complex.I * (β : ℂ) * L = ((β * L : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hhalf : 1 - Real.cos (β * L) = 2 * Real.sin (β * L / 2) ^ 2 := by
    have hsq := Real.sin_sq_eq_half_sub (β * L / 2)
    rw [show 2 * (β * L / 2) = β * L by ring] at hsq; linarith
  have hcos : (Real.cos (β * L) : ℂ) - 1 = -((2 * Real.sin (β * L / 2) ^ 2 : ℝ) : ℂ) := by
    have := congrArg Complex.ofReal hhalf
    push_cast at this ⊢; linear_combination -this
  rw [hexp, show (Real.cos (β * L) : ℂ) + (Real.sin (β * L) : ℂ) * Complex.I - 1 =
      ((Real.cos (β * L) : ℂ) - 1) + (Real.sin (β * L) : ℂ) * Complex.I by ring, hcos]
  push_cast; field_simp [hβC, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]

/-- Closed-form oscillatory integral `∫_0^L exp(i β y) dy = unstableTrigKernel β L` for `β ≠ 0`. -/
theorem integral_cexp_I_mul_eq_unstableTrigKernel {β : ℝ} (hβ : β ≠ 0) (L : ℝ) :
    (∫ y in (0 : ℝ)..L, Complex.exp (Complex.I * β * y)) = unstableTrigKernel β L := by
  have hc : Complex.I * (β : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ)
  let F : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * β * y) / (Complex.I * β)
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) L, HasDerivAt F (Complex.exp (Complex.I * β * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (β : ℂ) * t) (Complex.I * β) y := by
      simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * β)
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * β * t))
        (Complex.exp (Complex.I * β * y) * (Complex.I * β)) y :=
      (Complex.hasDerivAt_exp (Complex.I * β * y)).comp y h1
    convert h2.div_const (Complex.I * β) using 1
    exact (mul_div_cancel_right₀ _ hc).symm
  have hint : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (Complex.I * β * y)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, unstableTrigKernel_def]
  dsimp [F]; simp [sub_div]

/-- `M`-term Taylor polynomial fallback `∑_{k = 0}^{M - 1} (i β)^k L^{k + 1} / (k + 1)!` for
`(exp(i β L) - 1) / (i β)` near `β = 0`. -/
def trigKernelTaylor (M : ℕ) (β L : ℝ) : ℂ :=
  ∑ k ∈ Finset.range M, (Complex.I * β) ^ k * (L : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)

/-- Definitional expansion of `trigKernelTaylor`. -/
theorem trigKernelTaylor_def (M : ℕ) (β L : ℝ) :
    trigKernelTaylor M β L =
      ∑ k ∈ Finset.range M,
        (Complex.I * β) ^ k * (L : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ) :=
  rfl

private lemma norm_cexp_I_mul_sub_sum_range_le (M : ℕ) (θ : ℝ) :
    ‖Complex.exp (Complex.I * θ) -
        ∑ k ∈ Finset.range M, (Complex.I * θ) ^ k / (k.factorial : ℂ)‖ ≤
      |θ| ^ M / (M.factorial : ℝ) := by
  induction M generalizing θ with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  | succ M ih =>
    wlog hθ : 0 ≤ θ generalizing θ
    · have hneg := this (-θ) (by linarith)
      have hterm :
          Complex.exp (Complex.I * θ) -
            ∑ k ∈ Finset.range (M + 1), (Complex.I * θ) ^ k / (k.factorial : ℂ) =
          conj (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) -
            ∑ k ∈ Finset.range (M + 1),
              (Complex.I * ((-θ : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) := by
        rw [map_sub, ← Complex.exp_conj, map_sum]; congr 1
        · congr 1; simp
        · exact Finset.sum_congr rfl fun k _ ↦ by rw [map_div₀, map_pow]; simp
      rw [hterm, Complex.norm_conj]; simpa [abs_neg] using hneg
    let R : ℕ → ℝ → ℂ := fun m t ↦
      Complex.exp (Complex.I * t) -
        ∑ k ∈ Finset.range m, (Complex.I * t) ^ k / (k.factorial : ℂ)
    have hR0 : R (M + 1) 0 = 0 := by dsimp [R]; rw [Finset.sum_range_succ']; simp
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt (R (M + 1)) (Complex.I * R M t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s))
          (Complex.exp (Complex.I * t) * Complex.I) t :=
        (Complex.hasDerivAt_exp (Complex.I * t)).comp t h1
      have hsum_eq :
          (fun s : ℝ ↦ ∑ k ∈ Finset.range (M + 1),
              (Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ)) =
            fun s : ℝ ↦ (1 : ℂ) + ∑ k ∈ Finset.range M,
              (Complex.I ^ (k + 1) / ((k + 1).factorial : ℂ)) * (s : ℂ) ^ (k + 1) := by
        ext s; rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
      have hd_sum : HasDerivAt
          (fun s : ℝ ↦ ∑ k ∈ Finset.range M,
            (Complex.I ^ (k + 1) / ((k + 1).factorial : ℂ)) * (s : ℂ) ^ (k + 1))
          (∑ k ∈ Finset.range M,
            (Complex.I ^ (k + 1) / ((k + 1).factorial : ℂ)) *
              (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k)) t := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
          have hp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pow (k + 1) t)
          simpa [Function.comp_def] using hp
        exact hpow.const_mul _
      have hpoly : HasDerivAt
          (fun s : ℝ ↦ ∑ k ∈ Finset.range (M + 1), (Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ))
          (Complex.I * ∑ k ∈ Finset.range M, (Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) t := by
        rw [hsum_eq]
        convert (hasDerivAt_const t (1 : ℂ)).add hd_sum using 1
        rw [zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
          exact_mod_cast Nat.factorial_succ k
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [hfac, pow_succ', mul_pow]; field_simp [hk1, hkf]
      convert hexp.sub hpoly using 1; dsimp [R]; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.I * R M t) volume 0 θ :=
      Continuous.intervalIntegrable (by dsimp [R]; fun_prop) 0 θ
    have hR_eq : R (M + 1) θ = ∫ t in (0 : ℝ)..θ, Complex.I * R M t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hR0, sub_zero]
    change ‖R (M + 1) θ‖ ≤ |θ| ^ (M + 1) / ((M + 1).factorial : ℝ)
    rw [hR_eq, abs_of_nonneg hθ]
    let g : ℝ → ℝ := fun t ↦ t ^ M / (M.factorial : ℝ)
    have hg_int : IntervalIntegrable g volume 0 θ :=
      Continuous.intervalIntegrable (by dsimp [g]; fun_prop) 0 θ
    have hle : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) θ → ‖Complex.I * R M t‖ ≤ g t :=
      Eventually.of_forall fun t ht ↦ by
        rw [norm_mul, Complex.norm_I, one_mul]; simpa [abs_of_nonneg ht.1.le] using ih t
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hθ hle hg_int
    let G : ℝ → ℝ := fun t ↦ t ^ (M + 1) / ((M + 1).factorial : ℝ)
    have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt G (g t) t := by
      intro t _
      convert (hasDerivAt_pow (M + 1) t).div_const ((M + 1).factorial : ℝ) using 1
      dsimp [g]
      have hfac : ((M + 1).factorial : ℝ) = ((M + 1 : ℕ) : ℝ) * (M.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ M
      have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hMf : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      rw [hfac]; field_simp [hM1, hMf]
    have hg_eval : (∫ t in (0 : ℝ)..θ, g t) = θ ^ (M + 1) / ((M + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg_int]; dsimp [G]; simp
    linarith

/-- Sharp `M`-term Taylor remainder bound for `unstableTrigKernel β L`: for all `β ≠ 0` and
`0 ≤ L`, `‖unstableTrigKernel β L - trigKernelTaylor M β L‖ ≤ |β|^M L^{M + 1} / (M + 1)!`. -/
theorem norm_unstableTrigKernel_sub_trigKernelTaylor_le (M : ℕ) {β L : ℝ}
    (hβ : β ≠ 0) (hL : 0 ≤ L) :
    ‖unstableTrigKernel β L - trigKernelTaylor M β L‖ ≤
      |β| ^ M * L ^ (M + 1) / ((M + 1).factorial : ℝ) := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hc : Complex.I * (β : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hβC
  have hrewrite :
      unstableTrigKernel β L - trigKernelTaylor M β L =
        (Complex.exp (Complex.I * ((β * L : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range (M + 1),
            (Complex.I * ((β * L : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) / (Complex.I * β) := by
    rw [unstableTrigKernel_def, trigKernelTaylor_def, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hsum :
        (∑ k ∈ Finset.range M,
            (Complex.I * (β : ℂ)) ^ k * (L : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) =
          (∑ k ∈ Finset.range M,
            (Complex.I * ((β * L : ℝ) : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ)) /
              (Complex.I * β) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkf : ((k + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hpow_eq :
          (Complex.I * ((β * L : ℝ) : ℂ)) ^ (k + 1) =
            (Complex.I * (β : ℂ)) * ((Complex.I * (β : ℂ)) ^ k * (L : ℂ) ^ (k + 1)) := by
        push_cast
        rw [show Complex.I * ((β : ℂ) * L) = (Complex.I * β) * L by ring, mul_pow, pow_succ']
        ring
      rw [hpow_eq]
      field_simp [hβC, Complex.I_ne_zero, hkf]
    rw [hsum]; push_cast; field_simp [hβC, Complex.I_ne_zero]; ring
  rw [hrewrite, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hrem := norm_cexp_I_mul_sub_sum_range_le (M + 1) (β * L)
  have habs_pos : 0 < |β| := abs_pos.mpr hβ
  refine (div_le_div_of_nonneg_right hrem habs_pos.le).trans_eq ?_
  rw [abs_mul, abs_of_nonneg hL, mul_pow, pow_succ']
  have habs_ne : |β| ≠ 0 := habs_pos.ne'
  have hfac_ne : ((M + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M + 1))
  field_simp [habs_ne, hfac_ne]

/-- Concrete 5-term Taylor error certification: when `0 < |β| ≤ 10^{-55}` and `0 ≤ L ≤ 5`
(covering all cutoffs up to `c = 100`, where `L = log 100 < 5`), the 5-term Taylor approximation
satisfies `‖unstableTrigKernel β L - trigKernelTaylor 5 β L‖ < 10^{-136}`. -/
theorem norm_unstableTrigKernel_sub_trigKernelTaylor_five_lt {β L : ℝ}
    (hβ0 : β ≠ 0) (hβ : |β| ≤ (10 : ℝ) ^ (-55 : ℤ)) (hL0 : 0 ≤ L) (hL5 : L ≤ 5) :
    ‖unstableTrigKernel β L - trigKernelTaylor 5 β L‖ < (10 : ℝ) ^ (-136 : ℤ) := by
  have hmain := norm_unstableTrigKernel_sub_trigKernelTaylor_le 5 hβ0 hL0
  have hpowβ : |β| ^ 5 ≤ ((10 : ℝ) ^ (-55 : ℤ)) ^ 5 := pow_le_pow_left₀ (abs_nonneg β) hβ 5
  have hpowL : L ^ 6 ≤ (5 : ℝ) ^ 6 := pow_le_pow_left₀ hL0 hL5 6
  have hfac6 : Nat.factorial 6 = 720 := by decide
  have hprod :
      |β| ^ 5 * L ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) ≤
        ((10 : ℝ) ^ (-55 : ℤ)) ^ 5 * (5 : ℝ) ^ 6 / 720 := by
    rw [hfac6]
    push_cast
    gcongr
  have hlt : ((10 : ℝ) ^ (-55 : ℤ)) ^ 5 * (5 : ℝ) ^ 6 / 720 < (10 : ℝ) ^ (-136 : ℤ) := by
    norm_num
  exact hmain.trans_lt (hprod.trans_lt hlt)

end Papers.arxiv_2605_20224
