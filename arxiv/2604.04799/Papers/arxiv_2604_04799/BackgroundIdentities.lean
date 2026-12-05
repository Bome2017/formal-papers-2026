module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a
   $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper", arXiv:2604.04799,
   https://arxiv.org/abs/2604.04799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ClassicalValues
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Hypergeometric Identities and Gosper's Strange Series

This module formalizes the classical Gamma, Beta, elliptic, and Gaussian hypergeometric identities
from Sections 1–3 of the source paper (over both `ℝ` and `ℂ` where applicable) together with
Gosper's two-parameter strange series and a concrete counterexample to the printed prefactor in
Kummer's summation formula, proved completely under standard Lean axioms:

1. **Integral representations**: Euler's integral for $\Gamma(x)$ (`ℝ` and `ℂ`), Euler's
   Beta-kernel integral for ${}_2F_1(a, b; c; z)$ (`ℝ` and `ℂ`), and the Beta-integral /
   Gamma-quotient relations for $\mathrm{B}(z_1, z_2)$ (`ℝ` and `ℂ`).
2. **Classical summation theorems**: Gauss's first summation at $z = 1$, Gauss's second summation
   and Bailey's summation at $z = 1/2$, and Kummer's summation at $z = -1$ (each over both `ℝ`
   and `ℂ`, with a concrete counterexample at $a = 2, b = 0$ disproving the extraneous $2^{-a}$
   factor).
3. **Special-function expansions and quadratic transform**: hypergeometric expansions of
   $\arcsin(\sqrt{z}) / \sqrt{z}$ and $(2/\pi)\mathbf{K}(\sqrt{z})$, Legendre's trigonometric
   integral for $\mathbf{K}(k)$, and the Zucker–Joyce quadratic transformation (`ℝ` and `ℂ`).
4. **Gosper's strange series**: Euler-integral and fundamental-theorem-of-calculus evaluation of
   ${}_2F_1(1 - a, b; b + 2; b/(a + b)) = (b + 1)(a/(a + b))^a$ for $a, b > 0$.

## Main declarations

* `Papers.«arxiv-2604.04799».gamma_euler_integral`, `gamma_euler_integral_complex`,
  `euler_integral_identity`, `euler_integral_identity_complex`, `beta_integral_eq`,
  `beta_integral_eq_complex`, `beta_eq_gamma_div`, `beta_eq_gamma_div_complex`
* `Papers.«arxiv-2604.04799».gauss_first_summation`, `gauss_first_summation_complex`,
  `gauss_second_summation`, `gauss_second_summation_complex`, `bailey_summation`,
  `bailey_summation_complex`, `kummer_summation_repaired`, `kummer_summation_repaired_complex`,
  `kummer_printed_formula_counterexample`
* `Papers.«arxiv-2604.04799».arcsin_hypergeometric_expansion`,
  `elliptic_legendreK_hypergeometric_expansion`, `legendreK_integral_eq`,
  `zucker_joyce_transform`, `zucker_joyce_transform_complex`
* `Papers.«arxiv-2604.04799».gosper_strange_series`, `gosper_strange_series_witness`

## Source correspondence

* `main.tex` (`arXiv:2604.04799v2`, Sections 1–3):
  - Eq. (2) (`\label{displayGamma}`, L64–66): `gamma_euler_integral`,
    `gamma_euler_integral_complex`.
  - Eq. (3) (`\label{Eulerint}`, L83–91): `euler_integral_identity`,
    `euler_integral_identity_complex`.
  - Eq. (4) (`\label{displayGaussfirst}`, L97–103): `gauss_first_summation`,
    `gauss_first_summation_complex`, `gauss_first_summation_witness`.
  - Eq. (5) (`\label{Gausssecond}`, L106–113): `gauss_second_summation`,
    `gauss_second_summation_complex`.
  - Eq. (6) (`\label{Baileytheorem}`, L115–122): `bailey_summation`, `bailey_summation_complex`.
  - Eq. (7) (`\label{Kummertheorem}`, L124–131): `kummer_summation_repaired`,
    `kummer_summation_repaired_complex`, `kummer_printed_formula_counterexample`.
  - Eq. (8) (`\label{expandarcsin}`, L134–140): `arcsin_hypergeometric_expansion`,
    `special_function_expansion_witnesses`.
  - Eq. (9) (`\label{expandK}`, L142–149) and Eq. (10) (`\label{displayK}`, L151–153):
    `elliptic_legendreK_hypergeometric_expansion`, `legendreK_integral_eq`,
    `special_function_expansion_witnesses`.
  - Gosper's strange series (L211–212): `gosper_strange_series`, `gosper_strange_series_witness`.
  - Zucker–Joyce quadratic transform (L261–275): `zucker_joyce_transform`,
    `zucker_joyce_transform_complex`.
  - Beta integral and Eq. (14) (`\label{BGamma}`, L303–307): `beta_integral_eq`,
    `beta_integral_eq_complex`,
    `beta_eq_gamma_div`, `beta_eq_gamma_div_complex`.

## Formalization notes

* In Eq. (7) (`\label{Kummertheorem}`, `arXiv:2604.04799v2`, Section 1, L124–131), the right-hand
  side multiplies the standard Gamma ratio
  $\Gamma(1 + a - b)\Gamma(1 + a/2) / (\Gamma(1 + a)\Gamma(1 + a/2 - b))$ by an extraneous factor
  $2^{-a}$ (conflating Legendre's duplication form with the standard form). At $a = 2, b = 0$,
  ${}_2F_1(2, 0; 3; -1) = 1$, whereas the printed right-hand side evaluates to $1/4$; see
  `kummer_summation_repaired`, `kummer_summation_repaired_complex`, and
  `kummer_printed_formula_counterexample`.
-/
public section

noncomputable section

namespace Papers.arxiv_2604_04799

open Finset MeasureTheory Set
open scoped Interval Nat

/-! ### 1. Gamma, Euler, and Beta Integral Representations -/

/-- Euler's integral representation of the real Gamma function for `0 < x`:
`Γ(x) = ∫ t in (0, ∞), t ^ (x - 1) * exp(-t)`. -/
theorem gamma_euler_integral {x : ℝ} (hx : 0 < x) :
    Real.Gamma x = ∫ t in Set.Ioi (0 : ℝ), t ^ (x - 1) * Real.exp (-t) := by
  rw [Real.Gamma_eq_integral hx]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- Euler's integral representation of the complex Gamma function for `0 < x.re`:
`Γ(x) = ∫ t in (0, ∞), t ^ (x - 1) * exp(-t)`. -/
theorem gamma_euler_integral_complex {x : ℂ} (hx : 0 < x.re) :
    Complex.Gamma x = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (x - 1) * Complex.exp (-t) := by
  rw [Complex.Gamma_eq_integral hx, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- Euler's integral representation of the Gaussian hypergeometric function `₂F₁(a, b; c; z)`
for `0 < b < c` and `|z| < 1`. -/
theorem euler_integral_identity {a b c z : ℝ} (hb : 0 < b) (hbc : b < c) (hz : |z| < 1) :
    ₂F₁ a b c z =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - z * t) ^ (-a) :=
  Real.ordinaryHypergeometric_eq_euler_integral_right hb hbc hz

/-- Euler's integral representation of the complex Gaussian hypergeometric function
`₂F₁(a, b; c; z)` for `‖z‖ < 1`, `0 < b.re`, and `0 < (c - b).re`. -/
theorem euler_integral_identity_complex {a b c z : ℂ} (hz : ‖z‖ < 1) (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) :
    ₂F₁ a b c z =
      Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * z) ^ (-a) :=
  Complex.ordinaryHypergeometric_eq_euler_intervalIntegral hz hb hcb

/-- Euler's Beta integral representation `B(z₁, z₂) = ∫₀¹ t^(z₁ - 1) (1 - t)^(z₂ - 1) dt`
for `0 < z₁` and `0 < z₂`. -/
theorem beta_integral_eq {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ProbabilityTheory.beta z₁ z₂ = ∫ t in (0 : ℝ)..1, t ^ (z₁ - 1) * (1 - t) ^ (z₂ - 1) :=
  (TauCeti.integral_rpow_mul_one_sub_rpow hz₁ hz₂).symm

/-- Convergence and integral representation of the complex Beta function
`B(z₁, z₂) = ∫₀¹ t^(z₁ - 1) (1 - t)^(z₂ - 1) dt` for `0 < z₁.re` and `0 < z₂.re`. -/
theorem beta_integral_eq_complex {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (z₁ - 1) * ((1 - t : ℝ) : ℂ) ^ (z₂ - 1))
        volume 0 1 ∧
      Complex.betaIntegral z₁ z₂ =
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (z₁ - 1) * ((1 - t : ℝ) : ℂ) ^ (z₂ - 1) := by
  refine ⟨?_, ?_⟩
  · simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      Complex.betaIntegral_convergent hz₁ hz₂
  · rw [Complex.betaIntegral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_one]

/-- Classical expression of Euler's Beta function in terms of the Gamma function for
`0 < z₁` and `0 < z₂`: `B(z₁, z₂) = Γ(z₁) Γ(z₂) / Γ(z₁ + z₂)`. -/
theorem beta_eq_gamma_div {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ProbabilityTheory.beta z₁ z₂ =
      Real.Gamma z₁ * Real.Gamma z₂ / Real.Gamma (z₁ + z₂) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal z₁ z₂ hz₁ hz₂,
    Complex.betaIntegral_eq_Gamma_mul_div (z₁ : ℂ) (z₂ : ℂ)
      (by simpa using hz₁) (by simpa using hz₂),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Classical expression of Euler's complex Beta function in terms of the Gamma function for
`0 < z₁.re` and `0 < z₂.re`: `B(z₁, z₂) = Γ(z₁) Γ(z₂) / Γ(z₁ + z₂)`. -/
theorem beta_eq_gamma_div_complex {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) :
    Complex.betaIntegral z₁ z₂ = Complex.Gamma z₁ * Complex.Gamma z₂ / Complex.Gamma (z₁ + z₂) :=
  Complex.betaIntegral_eq_Gamma_mul_div z₁ z₂ hz₁ hz₂

/-! ### 2. Classical Hypergeometric Summation Theorems and Kummer Counterexample -/

private lemma ascPochhammer_eval_ofReal (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_mul, Complex.ofReal_mul, ih]
    simp

private lemma ordinaryHypergeometricCoefficient_ofReal (a b c : ℝ) (n : ℕ) :
    (((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ)) =
      ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n := by
  dsimp only [ordinaryHypergeometricCoefficient]
  push_cast
  rw [ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal]

/-- Gauss's first summation theorem over `ℝ`: when `c` is not a non-positive integer and
`0 < c - a - b`, `₂F₁(a, b; c; 1) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`. -/
theorem gauss_first_summation {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    ₂F₁ a b c 1 =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  apply Complex.ofReal_injective
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hcabC : 0 < ((c : ℂ) - a - b).re := by simpa using hcab
  rw [Hypergeometric.ordinaryHypergeometric_one_eq_tsum a b c]
  simp only [smul_eq_mul, mul_one]
  rw [Complex.ofReal_tsum]
  simp_rw [ordinaryHypergeometricCoefficient_ofReal]
  rw [Complex.tsum_ordinaryHypergeometricCoefficient hcC hcabC,
    show (c : ℂ) - a - b = ((c - a - b : ℝ) : ℂ) by push_cast; ring,
    show (c : ℂ) - a = ((c - a : ℝ) : ℂ) by push_cast; ring,
    show (c : ℂ) - b = ((c - b : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  rfl

/-- Gauss's first summation theorem over `ℂ`: when `c` is not a non-positive integer and
`0 < (c - a - b).re`, `₂F₁(a, b; c; 1) = Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))`. -/
theorem gauss_first_summation_complex {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hcab : 0 < (c - a - b).re) :
    ₂F₁ a b c 1 =
      Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  rw [Hypergeometric.ordinaryHypergeometric_one_eq_tsum]
  simp only [smul_eq_mul, mul_one]
  exact Complex.tsum_ordinaryHypergeometricCoefficient hc hcab

/-- Gauss's second summation theorem over `ℝ` at `z = 1 / 2`: when `(a + b + 1) / 2` is not a
non-positive integer, `₂F₁(a, b; (a + b + 1) / 2; 1 / 2)` equals
`Γ(1 / 2) Γ((a + b + 1) / 2) / (Γ((a + 1) / 2) Γ((b + 1) / 2))`. -/
theorem gauss_second_summation (a b : ℝ) (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) :
    ₂F₁ a b ((a + b + 1) / 2) (1 / 2) =
      Real.Gamma (1 / 2) * Real.Gamma ((a + b + 1) / 2) /
        (Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2)) :=
  Real.ordinaryHypergeometric_gauss_second a b hc

/-- Gauss's second summation theorem over `ℂ` at `z = 1 / 2`: when `(a + b + 1) / 2` is not a
non-positive integer, `₂F₁(a, b; (a + b + 1) / 2; 1 / 2)` equals
`Γ(1 / 2) Γ((a + b + 1) / 2) / (Γ((a + 1) / 2) Γ((b + 1) / 2))`. -/
theorem gauss_second_summation_complex (a b : ℂ) (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) :
    ₂F₁ a b ((a + b + 1) / 2) (1 / 2) =
      Complex.Gamma (1 / 2) * Complex.Gamma ((a + b + 1) / 2) /
        (Complex.Gamma ((a + 1) / 2) * Complex.Gamma ((b + 1) / 2)) :=
  Complex.ordinaryHypergeometric_gauss_second a b hc

/-- Bailey's summation theorem over `ℝ` at `z = 1 / 2`: when `c` is not a non-positive integer,
`₂F₁(a, 1 - a; c; 1 / 2) = Γ(c / 2) Γ((c + 1) / 2) / (Γ((c + a) / 2) Γ((c - a + 1) / 2))`. -/
theorem bailey_summation (a : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ₂F₁ a (1 - a) c (1 / 2) =
      Real.Gamma (c / 2) * Real.Gamma ((c + 1) / 2) /
        (Real.Gamma ((c + a) / 2) * Real.Gamma ((c - a + 1) / 2)) :=
  Real.ordinaryHypergeometric_bailey a hc

/-- Bailey's summation theorem over `ℂ` at `z = 1 / 2`: when `c` is not a non-positive integer,
`₂F₁(a, 1 - a; c; 1 / 2) = Γ(c / 2) Γ((c + 1) / 2) / (Γ((c + a) / 2) Γ((c - a + 1) / 2))`. -/
theorem bailey_summation_complex (a : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ₂F₁ a (1 - a) c (1 / 2) =
      Complex.Gamma (c / 2) * Complex.Gamma ((c + 1) / 2) /
        (Complex.Gamma ((c + a) / 2) * Complex.Gamma ((c - a + 1) / 2)) :=
  Complex.ordinaryHypergeometric_bailey a hc

/-- Kummer's summation theorem over `ℝ` at `z = -1` (without the extraneous `2 ^ (-a)` factor):
when `1 + a` and `1 + a - b` avoid non-positive integers and the series converges (`b < 1 / 2` or
either upper parameter is a non-positive integer),
`₂F₁(a, b; 1 + a - b; -1) = Γ(1 + a - b) Γ(1 + a / 2) / (Γ(1 + a) Γ(1 + a / 2 - b))`. -/
theorem kummer_summation_repaired (a b : ℝ) (ha : ∀ k : ℕ, 1 + a ≠ -(k : ℝ))
    (hc : ∀ n : ℕ, (1 + a - b) + n ≠ 0)
    (hconv : b < 1 / 2 ∨ (∃ k : ℕ, a = -(k : ℝ)) ∨ (∃ k : ℕ, b = -(k : ℝ))) :
    ₂F₁ a b (1 + a - b) (-1) =
      Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + a / 2 - b)) :=
  Real.ordinaryHypergeometric_kummer a b ha hc hconv

/-- Kummer's summation theorem over `ℂ` at `z = -1` (without the extraneous `2 ^ (-a)` factor):
when `1 + a` and `1 + a - b` avoid non-positive integers and the series converges (`b.re < 1 / 2` or
either upper parameter is a non-positive integer),
`₂F₁(a, b; 1 + a - b; -1) = Γ(1 + a - b) Γ(1 + a / 2) / (Γ(1 + a) Γ(1 + a / 2 - b))`. -/
theorem kummer_summation_repaired_complex (a b : ℂ) (ha : ∀ k : ℕ, 1 + a ≠ -(k : ℂ))
    (hc : ∀ n : ℕ, (1 + a - b) + n ≠ 0)
    (hconv : b.re < 1 / 2 ∨ (∃ k : ℕ, a = -(k : ℂ)) ∨ (∃ k : ℕ, b = -(k : ℂ))) :
    ₂F₁ a b (1 + a - b) (-1) =
      Complex.Gamma (1 + a - b) * Complex.Gamma (1 + a / 2) /
        (Complex.Gamma (1 + a) * Complex.Gamma (1 + a / 2 - b)) :=
  Complex.ordinaryHypergeometric_kummer a b ha hc hconv

/-- Concrete counterexample at `a = 2, b = 0`: all hypotheses of Kummer's summation theorem hold,
`₂F₁(2, 0; 3; -1) = 1`, whereas multiplying the Gamma ratio by `2 ^ (-a)` yields `1 / 4 ≠ 1`. -/
theorem kummer_printed_formula_counterexample :
    (∀ k : ℕ, 1 + (2 : ℝ) ≠ -(k : ℝ)) ∧
      (∀ n : ℕ, (1 + (2 : ℝ) - 0) + n ≠ 0) ∧
      ((0 : ℝ) < 1 / 2) ∧
      ₂F₁ (2 : ℝ) 0 (1 + 2 - 0) (-1 : ℝ) = 1 ∧
      (2 : ℝ) ^ (-(2 : ℝ)) *
          (Real.Gamma (1 + 2 - 0) * Real.Gamma (1 + (2 : ℝ) / 2) /
            (Real.Gamma (1 + 2) * Real.Gamma (1 + (2 : ℝ) / 2 - 0))) = 1 / 4 ∧
      ₂F₁ (2 : ℝ) 0 (1 + 2 - 0) (-1 : ℝ) ≠
        (2 : ℝ) ^ (-(2 : ℝ)) *
          (Real.Gamma (1 + 2 - 0) * Real.Gamma (1 + (2 : ℝ) / 2) /
            (Real.Gamma (1 + 2) * Real.Gamma (1 + (2 : ℝ) / 2 - 0))) := by
  have ha : ∀ k : ℕ, 1 + (2 : ℝ) ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : ∀ n : ℕ, (1 + (2 : ℝ) - 0) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hgam : Real.Gamma (1 + 2 - 0) * Real.Gamma (1 + (2 : ℝ) / 2) /
      (Real.Gamma (1 + 2) * Real.Gamma (1 + (2 : ℝ) / 2 - 0)) = 1 := by
    rw [show (1 : ℝ) + 2 - 0 = 3 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
      show 1 + (2 : ℝ) / 2 - 0 = 2 by norm_num, show 1 + (2 : ℝ) / 2 = 2 by norm_num]
    exact div_self (mul_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
      (Real.Gamma_pos_of_pos (by norm_num)).ne')
  have hlhs : ₂F₁ (2 : ℝ) 0 (1 + 2 - 0) (-1 : ℝ) = 1 := by
    rw [kummer_summation_repaired 2 0 ha hc (Or.inl hb), hgam]
  have hrhs : (2 : ℝ) ^ (-(2 : ℝ)) * (Real.Gamma (1 + 2 - 0) * Real.Gamma (1 + (2 : ℝ) / 2) /
      (Real.Gamma (1 + 2) * Real.Gamma (1 + (2 : ℝ) / 2 - 0))) = 1 / 4 := by
    rw [hgam, mul_one, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  exact ⟨ha, hc, hb, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-! ### 3. Elementary and Elliptic Expansions and the Zucker–Joyce Transform -/

/-- Hypergeometric expansion of the inverse sine function for `z ∈ (0, 1)`:
`₂F₁(1 / 2, 1 / 2; 3 / 2; z) = arcsin(√z) / √z`. -/
theorem arcsin_hypergeometric_expansion {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) z = Real.arcsin (Real.sqrt z) / Real.sqrt z :=
  Real.ordinaryHypergeometric_half_half_three_halves hz

/-- Hypergeometric expansion of the complete elliptic integral of the first kind for `z ∈ [0, 1)`:
`₂F₁(1 / 2, 1 / 2; 1; z) = (2 / π) K(√z)`. -/
theorem elliptic_legendreK_hypergeometric_expansion {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 z = (2 / Real.pi) * TauCeti.Real.legendreK (Real.sqrt z) :=
  Real.ordinaryHypergeometric_half_half_one_eq_legendreK hz

/-- Legendre's trigonometric integral representation of the complete elliptic integral of the
first kind: `K(k) = ∫₀^(π / 2) (1 - k² sin² θ)^(-1 / 2) dθ`. -/
theorem legendreK_integral_eq (k : ℝ) :
    TauCeti.Real.legendreK k =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]

/-- Zucker–Joyce quadratic hypergeometric transformation for `0 ≤ z < 1` when `a + b + 1 / 2` is
not a non-positive integer. -/
theorem zucker_joyce_transform (a b : ℝ) (hc : ∀ n : ℕ, (a + b + 1 / 2) + n ≠ 0)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (2 * Real.Gamma (1 / 2) * Real.Gamma (a + b + 1 / 2) /
        (Real.Gamma (a + 1 / 2) * Real.Gamma (b + 1 / 2))) *
      ₂F₁ a b (1 / 2) z =
      ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 - Real.sqrt z) / 2) +
        ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + Real.sqrt z) / 2) :=
  Real.ordinaryHypergeometric_zucker_joyce a b hc hz0 hz1

/-- Zucker–Joyce quadratic hypergeometric transformation over `ℂ` for `‖x‖ < 1` when
`a + b + 1 / 2` is not a non-positive integer. -/
theorem zucker_joyce_transform_complex (a b : ℂ) (hc : ∀ n : ℕ, (a + b + 1 / 2) + n ≠ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    (2 * Complex.Gamma (1 / 2) * Complex.Gamma (a + b + 1 / 2) /
        (Complex.Gamma (a + 1 / 2) * Complex.Gamma (b + 1 / 2))) *
      ₂F₁ a b (1 / 2) (x ^ 2) =
      ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 - x) / 2) +
        ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + x) / 2) :=
  Complex.ordinaryHypergeometric_zucker_joyce a b hc hx

/-! ### 4. Gosper's Strange Two-Parameter Series -/

private lemma hasDerivAt_gosper_strange_antideriv {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ x ^ b * (1 - b / (a + b) * x) ^ a)
      (b * (t ^ (b - 1) * (1 - t) * (1 - b / (a + b) * t) ^ (a - 1))) t := by
  set z : ℝ := b / (a + b)
  have hab : 0 < a + b := add_pos ha hb
  have hz0 : 0 < z := div_pos hb hab
  have hz1 : z < 1 := (div_lt_one hab).mpr (lt_add_of_pos_left b ha)
  have hzt1 : z * t < 1 := by nlinarith [ht.1, ht.2]
  have h1zt : 0 < 1 - z * t := sub_pos.mpr hzt1
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ b) (b * t ^ (b - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (Or.inl ht.1.ne')
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 1 - z * x) (-z) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul z)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - z * x) ^ a) ((-z) * a * (1 - z * t) ^ (a - 1)) t :=
    hd_lin.rpow_const (Or.inl h1zt.ne')
  refine (hd1.fun_mul hd2).congr_deriv ?_
  have htb : t ^ b = t ^ (b - 1) * t := by
    conv_lhs => rw [show b = b - 1 + 1 by ring, Real.rpow_add ht.1, Real.rpow_one]
  have h1zta : (1 - z * t) ^ a = (1 - z * t) ^ (a - 1) * (1 - z * t) := by
    conv_lhs => rw [show a = a - 1 + 1 by ring, Real.rpow_add h1zt, Real.rpow_one]
  have hzb : (a + b) * z = b := mul_div_cancel₀ b hab.ne'
  rw [htb, h1zta]
  linear_combination -t ^ (b - 1) * (1 - z * t) ^ (a - 1) * t * hzb

/-- Gosper's two-parameter strange hypergeometric evaluation: for `0 < a` and `0 < b`,
`₂F₁(1 - a, b; b + 2; b / (a + b)) = (b + 1) * (a / (a + b)) ^ a`. -/
theorem gosper_strange_series {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ₂F₁ (1 - a) b (b + 2) (b / (a + b)) = (b + 1) * (a / (a + b)) ^ a := by
  set z : ℝ := b / (a + b)
  have hab : 0 < a + b := add_pos ha hb
  have hz0 : 0 < z := div_pos hb hab
  have hz1 : z < 1 := (div_lt_one hab).mpr (lt_add_of_pos_left b ha)
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  rw [Real.ordinaryHypergeometric_eq_euler_integral_right
    (a := 1 - a) (b := b) (c := b + 2) (x := z) hb (by linarith) hz_abs]
  have hpref : Real.Gamma (b + 2) / (Real.Gamma b * Real.Gamma (b + 2 - b)) = (b + 1) * b := by
    have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    rw [show b + 2 - b = (2 : ℝ) by ring, Real.Gamma_two, mul_one,
      show b + 2 = (b + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one hb.ne']
    field_simp [hGb]
  rw [hpref]
  have hint_congr :
      (∫ t in (0 : ℝ)..1,
          t ^ (b - 1) * (1 - t) ^ (b + 2 - b - 1) * (1 - z * t) ^ (-(1 - a))) =
        ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) * (1 - z * t) ^ (a - 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show b + 2 - b - 1 = (1 : ℝ) by ring, Real.rpow_one, show -(1 - a) = a - 1 by ring]
  rw [hint_congr]
  let F : ℝ → ℝ := fun t ↦ t ^ b * (1 - z * t) ^ a
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hb.le).mul
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const
        fun _ _ ↦ Or.inr ha.le)
  have hftc :
      (∫ t in (0 : ℝ)..1, b * (t ^ (b - 1) * (1 - t) * (1 - z * t) ^ (a - 1))) = F 1 - F 0 :=
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg zero_le_one hF_cont
      (fun t ht ↦ hasDerivAt_gosper_strange_antideriv ha hb ht)
      (fun t ht ↦ by
        have h1zt : 0 ≤ 1 - z * t := by nlinarith [hz0, hz1, ht.1, ht.2]
        exact mul_nonneg hb.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (sub_nonneg.mpr ht.2.le)) (Real.rpow_nonneg h1zt _)))
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow hb.ne']
  have hF1 : F 1 = (a / (a + b)) ^ a := by
    dsimp [F, z]; rw [Real.one_rpow, one_mul, mul_one]; congr 1; field_simp [hab.ne']; ring
  rw [hF0, hF1, sub_zero] at hftc
  rw [mul_assoc, hftc]

/-! ### 5. Concrete Non-Vacuity Witnesses and Classical Evaluations -/

/-- Non-vacuity witness for Gosper's strange series at `a = 1 / 2`, `b = 1`, yielding the
non-terminating evaluation `₂F₁(1 / 2, 1; 3; 2 / 3) = 2 / √3`. -/
theorem gosper_strange_series_witness :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧
      ₂F₁ (1 - (1 / 2 : ℝ)) 1 (1 + 2) ((1 : ℝ) / (1 / 2 + 1)) =
        (1 + 1) * ((1 / 2 : ℝ) / (1 / 2 + 1)) ^ (1 / 2 : ℝ) ∧
      ₂F₁ (1 / 2 : ℝ) 1 3 (2 / 3 : ℝ) = 2 / Real.sqrt 3 := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 1 := by norm_num
  have hgs := gosper_strange_series ha hb
  refine ⟨ha, hb, hgs, ?_⟩
  have hlhs : ₂F₁ (1 - (1 / 2 : ℝ)) 1 (1 + 2) ((1 : ℝ) / (1 / 2 + 1)) =
      ₂F₁ (1 / 2 : ℝ) 1 3 (2 / 3 : ℝ) := by congr 1 <;> norm_num
  rw [← hlhs, hgs, show (1 : ℝ) + 1 = 2 by norm_num,
    show ((1 / 2 : ℝ) / (1 / 2 + 1)) = 1 / 3 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

/-- Non-vacuity witness for Gauss's first summation at `a = 1 / 2`, `b = 1 / 2`, `c = 2`:
`₂F₁(1 / 2, 1 / 2; 2; 1) = 4 / π`. -/
theorem gauss_first_summation_witness :
    (∀ n : ℕ, (2 : ℝ) + n ≠ 0) ∧ (0 : ℝ) < 2 - 1 / 2 - 1 / 2 ∧
      ₂F₁ (1 / 2 : ℝ) (1 / 2) 2 (1 : ℝ) = 4 / Real.pi := by
  have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : (0 : ℝ) < 2 - 1 / 2 - 1 / 2 := by norm_num
  refine ⟨hc, hcab, ?_⟩
  rw [gauss_first_summation hc hcab, show (2 : ℝ) - 1 / 2 - 1 / 2 = 1 by norm_num,
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, Real.Gamma_two, Real.Gamma_one, mul_one,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  calc (1 : ℝ) / (1 / 2 * Real.sqrt Real.pi * (1 / 2 * Real.sqrt Real.pi))
      = 1 / ((1 / 4) * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
    _ = 1 / ((1 / 4) * Real.pi) := by rw [Real.mul_self_sqrt Real.pi_nonneg]
    _ = 4 / Real.pi := by field_simp [Real.pi_ne_zero]

/-- Non-vacuity witness for the inverse-sine hypergeometric expansion at `z = 1 / 4 ∈ (0, 1)`
and the lemniscate singular value of `K(√(1 / 2))` via Gauss's second summation theorem. -/
theorem special_function_expansion_witnesses :
    (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ ₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) (1 / 4 : ℝ) = Real.pi / 3 ∧
      (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ TauCeti.Real.legendreK (Real.sqrt (1 / 2)) =
        Real.pi * Real.sqrt Real.pi / (2 * Real.Gamma (3 / 4) ^ 2) := by
  have hz4 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz2 : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hz4, ?_, hz2, ?_⟩
  · rw [arcsin_hypergeometric_expansion hz4, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [harcsin]; ring
  · have hK := elliptic_legendreK_hypergeometric_expansion hz2
    have hG := gauss_second_summation (1 / 2) (1 / 2) (fun n ↦ by positivity)
    rw [show ((1 / 2 : ℝ) + 1 / 2 + 1) / 2 = 1 by norm_num,
      show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num, Real.Gamma_one, mul_one,
      Real.Gamma_one_half_eq, ← sq] at hG
    have hG34 : Real.Gamma (3 / 4) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have heq := hK.symm.trans hG
    field_simp [Real.pi_ne_zero, hG34] at heq ⊢; linarith

end Papers.arxiv_2604_04799
