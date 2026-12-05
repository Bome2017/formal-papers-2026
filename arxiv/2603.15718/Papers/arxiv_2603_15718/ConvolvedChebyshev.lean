module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Fibonacci numbers along
   residue classes and convolutions", arXiv:2603.15718 (v1), https://arxiv.org/abs/2603.15718.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ConvolvedChebyshev
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Chebyshev Polynomials of the Second Kind and Their Convolutions

This module formalizes Section 1 ("A review of the Chebyshev polynomials of the second kind")
of Helmut Prodinger, *Fibonacci numbers along residue classes and convolutions*
(`arXiv:2603.15718v1`), recalling the canonical definitions and identities from
`PaperLib.Analysis.OrthogonalPolynomials.ConvolvedChebyshev` and
`PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic`.

## Main declarations

- `signedConvolvedChebyshevU`: the signed `s`-fold convolved Chebyshev polynomials of the
  second kind `\overline{U}_n^{(s)}(x)` with parameter `\varepsilon`.
- `convolvedChebyshevU`: the `s`-fold convolved Chebyshev polynomials of the second kind
  `U_n^{(s)}(x)` (`\varepsilon = -1`).
- `signedConvolvedChebyshevU_zero_add_two`, `signedConvolvedChebyshevU_step`,
  `convolvedChebyshevU_step`: three-term recurrence and parameter-stepping relations.
- `derivative_signedConvolvedChebyshevU_succ`, `derivative_convolvedChebyshevU_succ`,
  `derivative_chebyshevU_zero`, `derivative_chebyshevU_succ`,
  `derivative_series_signedConvolvedChebyshevU`, `derivative_series_convolvedChebyshevU`,
  `derivative_series_chebyshevU`: parameter-raising derivative identities and generating series
  differentiation.
- `signedConvolvedChebyshevU_generating_mul`, `signedConvolvedChebyshevU_generating_eval_mul`,
  `signedConvolvedChebyshevU_generating_eq_inv`,
  `signedConvolvedChebyshevU_generating_eq_ringInverse`,
  `signedConvolvedChebyshevU_generating_eq_powerSeriesInv`, `convolvedChebyshevU_generating_mul`,
  `convolvedChebyshevU_generating_eval_mul`, `convolvedChebyshevU_generating_eq_ringInverse`,
  `convolvedChebyshevU_generating_eq_powerSeriesInv`: formal power-series generating function
  identities.
- `convolvedChebyshevU_zero_eq_chebyshevU`, `chebyshevU_zero`, `chebyshevU_one`,
  `chebyshevU_add_two`, `chebyshevU_nat_add_two`, `chebyshevU_two_mul`,
  `chebyshevU_two_mul_add_one`, `chebyshevU_generating_mul`, `chebyshevU_generating_eval_mul`,
  `chebyshevU_generating_eq_ringInverse`, `chebyshevU_generating_eq_powerSeriesInv`: classical
  Chebyshev specializations, recurrences, generating functions, and binomial formulas.

## Source correspondence

- Section 1 (`chebyshev-convolution.tex`, lines 93–135): generating functions, three-term
  recurrence, derivative relation, and explicit binomial formulas for `U_n(x)`, `U_n^{(s)}(x)`,
  and `\overline{U}_n^{(s)}(x)`.

## Source notes

None for Section 1.
-/

namespace Papers.arxiv_2603_15718

open Polynomial PowerSeries Finset

public section

/-- The signed `s`-fold convolved Chebyshev polynomial of the second kind
`\overline{U}_n^{(s)}(x)` over a commutative ring `R` with sign parameter `ε : R`. -/
noncomputable abbrev signedConvolvedChebyshevU (R : Type*) [CommRing R] (ε : R) (s n : ℕ) : R[X] :=
  Polynomial.Chebyshev.signedConvolvedU R ε s n

/-- Explicit formula for `\overline{U}_{2m}^{(s)}(x)` at even indices. -/
theorem signedConvolvedChebyshevU_two_mul (R : Type*) [CommRing R] (ε : R) (s m : ℕ) :
    signedConvolvedChebyshevU R ε s (2 * m) =
      ∑ k ∈ range (m + 1),
        Polynomial.C (ε ^ (m - k) * ((m + k + s).choose (2 * k + s) : R) *
          ((2 * k + s).choose s : R) * (2 : R) ^ (2 * k)) * Polynomial.X ^ (2 * k) :=
  Polynomial.Chebyshev.signedConvolvedU_two_mul R ε s m

/-- Explicit formula for `\overline{U}_{2m+1}^{(s)}(x)` at odd indices. -/
theorem signedConvolvedChebyshevU_two_mul_add_one (R : Type*) [CommRing R] (ε : R) (s m : ℕ) :
    signedConvolvedChebyshevU R ε s (2 * m + 1) =
      ∑ k ∈ range (m + 1),
        Polynomial.C (ε ^ (m - k) * ((m + k + s + 1).choose (2 * k + s + 1) : R) *
          ((2 * k + s + 1).choose s : R) * (2 : R) ^ (2 * k + 1)) * Polynomial.X ^ (2 * k + 1) :=
  Polynomial.Chebyshev.signedConvolvedU_two_mul_add_one R ε s m

/-- Base value `\overline{U}_0^{(s)}(x) = 1`. -/
theorem signedConvolvedChebyshevU_zero (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    signedConvolvedChebyshevU R ε s 0 = 1 :=
  Polynomial.Chebyshev.signedConvolvedU_zero R ε s

/-- Linear value `\overline{U}_1^{(s)}(x) = 2 (s + 1) X`. -/
theorem signedConvolvedChebyshevU_one (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    signedConvolvedChebyshevU R ε s 1 = Polynomial.C (2 * ((s + 1 : ℕ) : R)) * Polynomial.X :=
  Polynomial.Chebyshev.signedConvolvedU_one R ε s

/-- The `s`-fold convolved Chebyshev polynomial of the second kind `U_n^{(s)}(x)`, obtained
from `signedConvolvedChebyshevU` by setting `ε = -1`. -/
noncomputable abbrev convolvedChebyshevU (R : Type*) [CommRing R] (s n : ℕ) : R[X] :=
  Polynomial.Chebyshev.convolvedU R s n

/-- Unfolding lemma for `convolvedChebyshevU`. -/
theorem convolvedChebyshevU_def (R : Type*) [CommRing R] (s n : ℕ) :
    convolvedChebyshevU R s n = signedConvolvedChebyshevU R (-1) s n :=
  Polynomial.Chebyshev.convolvedU_def R s n

/-- Explicit formula for `U_{2m}^{(s)}(x)` at even indices. -/
theorem convolvedChebyshevU_two_mul (R : Type*) [CommRing R] (s m : ℕ) :
    convolvedChebyshevU R s (2 * m) =
      ∑ k ∈ range (m + 1),
        Polynomial.C ((-1 : R) ^ (m - k) * ((m + k + s).choose (2 * k + s) : R) *
          ((2 * k + s).choose s : R) * (2 : R) ^ (2 * k)) * Polynomial.X ^ (2 * k) :=
  Polynomial.Chebyshev.convolvedU_two_mul R s m

/-- Explicit formula for `U_{2m+1}^{(s)}(x)` at odd indices. -/
theorem convolvedChebyshevU_two_mul_add_one (R : Type*) [CommRing R] (s m : ℕ) :
    convolvedChebyshevU R s (2 * m + 1) =
      ∑ k ∈ range (m + 1),
        Polynomial.C ((-1 : R) ^ (m - k) * ((m + k + s + 1).choose (2 * k + s + 1) : R) *
          ((2 * k + s + 1).choose s : R) * (2 : R) ^ (2 * k + 1)) * Polynomial.X ^ (2 * k + 1) :=
  Polynomial.Chebyshev.convolvedU_two_mul_add_one R s m

/-- Base value `U_0^{(s)}(x) = 1`. -/
theorem convolvedChebyshevU_zero (R : Type*) [CommRing R] (s : ℕ) :
    convolvedChebyshevU R s 0 = 1 :=
  Polynomial.Chebyshev.convolvedU_zero R s

/-- Linear value `U_1^{(s)}(x) = 2 (s + 1) X`. -/
theorem convolvedChebyshevU_one (R : Type*) [CommRing R] (s : ℕ) :
    convolvedChebyshevU R s 1 = Polynomial.C (2 * ((s + 1 : ℕ) : R)) * Polynomial.X :=
  Polynomial.Chebyshev.convolvedU_one R s

/-- Compatibility of `signedConvolvedChebyshevU` with ring homomorphisms `f : R →+* S`. -/
theorem map_signedConvolvedChebyshevU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ε : R) (s n : ℕ) :
    (signedConvolvedChebyshevU R ε s n).map f = signedConvolvedChebyshevU S (f ε) s n :=
  Polynomial.Chebyshev.map_signedConvolvedU f ε s n

/-- Compatibility of `convolvedChebyshevU` with ring homomorphisms `f : R →+* S`. -/
theorem map_convolvedChebyshevU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s n : ℕ) :
    (convolvedChebyshevU R s n).map f = convolvedChebyshevU S s n :=
  Polynomial.Chebyshev.map_convolvedU f s n

/-- Three-term recurrence for the base family `\overline{U}_n^{(0)}(x)`:
`\overline{U}_{n+2}^{(0)}(x) =
  2x\,\overline{U}_{n+1}^{(0)}(x) + \varepsilon\,\overline{U}_n^{(0)}(x)`. -/
theorem signedConvolvedChebyshevU_zero_add_two (R : Type*) [CommRing R] (ε : R) (n : ℕ) :
    signedConvolvedChebyshevU R ε 0 (n + 2) =
      2 * Polynomial.X * signedConvolvedChebyshevU R ε 0 (n + 1) +
        Polynomial.C ε * signedConvolvedChebyshevU R ε 0 n :=
  Polynomial.Chebyshev.signedConvolvedU_zero_add_two R ε n

/-- Convolution parameter-stepping relation for `\overline{U}_n^{(s)}(x)`:
`\overline{U}_{n+2}^{(s+1)}(x) - 2x\,\overline{U}_{n+1}^{(s+1)}(x) -
\varepsilon\,\overline{U}_n^{(s+1)}(x) = \overline{U}_{n+2}^{(s)}(x)`. -/
theorem signedConvolvedChebyshevU_step (R : Type*) [CommRing R] (ε : R) (s n : ℕ) :
    signedConvolvedChebyshevU R ε (s + 1) (n + 2) -
      2 * Polynomial.X * signedConvolvedChebyshevU R ε (s + 1) (n + 1) -
      Polynomial.C ε * signedConvolvedChebyshevU R ε (s + 1) n =
    signedConvolvedChebyshevU R ε s (n + 2) :=
  Polynomial.Chebyshev.signedConvolvedU_step R ε s n

/-- Convolution parameter-stepping relation for `convolvedChebyshevU`:
`U_{n+2}^{(s+1)}(x) - 2x\,U_{n+1}^{(s+1)}(x) + U_n^{(s+1)}(x) = U_{n+2}^{(s)}(x)`. -/
theorem convolvedChebyshevU_step (R : Type*) [CommRing R] (s n : ℕ) :
    convolvedChebyshevU R (s + 1) (n + 2) -
      2 * Polynomial.X * convolvedChebyshevU R (s + 1) (n + 1) +
      convolvedChebyshevU R (s + 1) n =
    convolvedChebyshevU R s (n + 2) :=
  Polynomial.Chebyshev.convolvedU_step R s n

/-- Derivative of the zero-degree signed convolved Chebyshev polynomial. -/
theorem derivative_signedConvolvedChebyshevU_zero (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    Polynomial.derivative (signedConvolvedChebyshevU R ε s 0) = 0 :=
  Polynomial.Chebyshev.derivative_signedConvolvedU_zero R ε s

/-- Derivative parameter-raising identity
`\frac{d}{dx} \overline{U}_{n+1}^{(s)}(x) = 2(s + 1) \overline{U}_n^{(s+1)}(x)`. -/
theorem derivative_signedConvolvedChebyshevU_succ (R : Type*) [CommRing R] (ε : R) (s n : ℕ) :
    Polynomial.derivative (signedConvolvedChebyshevU R ε s (n + 1)) =
      Polynomial.C (2 * ((s + 1 : ℕ) : R)) * signedConvolvedChebyshevU R ε (s + 1) n :=
  Polynomial.Chebyshev.derivative_signedConvolvedU_succ R ε s n

/-- Derivative of the zero-degree convolved Chebyshev polynomial. -/
theorem derivative_convolvedChebyshevU_zero (R : Type*) [CommRing R] (s : ℕ) :
    Polynomial.derivative (convolvedChebyshevU R s 0) = 0 :=
  Polynomial.Chebyshev.derivative_convolvedU_zero R s

/-- Derivative parameter-raising identity for `convolvedChebyshevU`:
`\frac{d}{dx} U_{n+1}^{(s)}(x) = 2(s + 1) U_n^{(s+1)}(x)`. -/
theorem derivative_convolvedChebyshevU_succ (R : Type*) [CommRing R] (s n : ℕ) :
    Polynomial.derivative (convolvedChebyshevU R s (n + 1)) =
      Polynomial.C (2 * ((s + 1 : ℕ) : R)) * convolvedChebyshevU R (s + 1) n :=
  Polynomial.Chebyshev.derivative_convolvedU_succ R s n

/-- Coefficientwise differentiation of the generating series of `\overline{U}_n^{(s)}(X)`. -/
theorem derivative_series_signedConvolvedChebyshevU (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦ Polynomial.derivative (signedConvolvedChebyshevU R ε s n)) =
      PowerSeries.C (Polynomial.C (2 * ((s + 1 : ℕ) : R))) * PowerSeries.X *
        PowerSeries.mk (fun n : ℕ ↦ signedConvolvedChebyshevU R ε (s + 1) n) :=
  Polynomial.Chebyshev.derivative_series_signedConvolvedU R ε s

/-- Coefficientwise differentiation of the generating series of `convolvedChebyshevU`. -/
theorem derivative_series_convolvedChebyshevU (R : Type*) [CommRing R] (s : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦ Polynomial.derivative (convolvedChebyshevU R s n)) =
      PowerSeries.C (Polynomial.C (2 * ((s + 1 : ℕ) : R))) * PowerSeries.X *
        PowerSeries.mk (fun n : ℕ ↦ convolvedChebyshevU R (s + 1) n) :=
  Polynomial.Chebyshev.derivative_series_convolvedU R s

/-- Generating function identity for the signed convolved Chebyshev polynomials in
`PowerSeries R[X]`:
`(1 - 2 X T - ε T^2)^{s + 1} * ∑_{n ≥ 0} \overline{U}_n^{(s)}(X) T^n = 1`. -/
theorem signedConvolvedChebyshevU_generating_mul (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    (1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X -
        PowerSeries.C (Polynomial.C ε) * PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun n : ℕ ↦ signedConvolvedChebyshevU R ε s n) = 1 :=
  Polynomial.Chebyshev.signedConvolvedU_generating_mul R ε s

/-- Generating function identity for `signedConvolvedChebyshevU` evaluated at any `x : R` in
`PowerSeries R`:
`(1 - 2 x T - ε T^2)^{s + 1} * ∑_{n ≥ 0} \overline{U}_n^{(s)}(x) T^n = 1`. -/
theorem signedConvolvedChebyshevU_generating_eval_mul (R : Type*) [CommRing R] (ε x : R) (s : ℕ) :
    (1 - PowerSeries.C (2 * x) * PowerSeries.X - PowerSeries.C ε * PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedChebyshevU R ε s n).eval x) = 1 :=
  Polynomial.Chebyshev.signedConvolvedU_generating_eval_mul R ε x s

/-- Unit-inverse form of the generating function identity for `signedConvolvedChebyshevU`
evaluated at `x : R`:
`∑_{n ≥ 0} \overline{U}_n^{(s)}(x) T^n = ((1 - 2 x T - ε T^2)^{s + 1})⁻¹` in `PowerSeries R`. -/
theorem signedConvolvedChebyshevU_generating_eq_inv (R : Type*) [CommRing R] (ε x : R) (s : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedChebyshevU R ε s n).eval x) =
      ↑((Units.mkOfMulEqOne
        ((1 - PowerSeries.C (2 * x) * PowerSeries.X -
            PowerSeries.C ε * PowerSeries.X ^ 2) ^ (s + 1))
        (PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedChebyshevU R ε s n).eval x))
        (signedConvolvedChebyshevU_generating_eval_mul R ε x s))⁻¹) := rfl

/-- `Ring.inverse` form of the evaluated generating function identity for
`signedConvolvedChebyshevU` in `PowerSeries R`. -/
theorem signedConvolvedChebyshevU_generating_eq_ringInverse (R : Type*) [CommRing R]
    (ε x : R) (s : ℕ) :
    Ring.inverse
        ((1 - PowerSeries.C (2 * x) * PowerSeries.X - PowerSeries.C ε * PowerSeries.X ^ 2) ^
          (s + 1)) =
      PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedChebyshevU R ε s n).eval x) :=
  Polynomial.Chebyshev.ringInverse_signedConvolvedU_eval_denom R ε x s

/-- Field power-series inverse form of the evaluated generating function identity for
`signedConvolvedChebyshevU` in `PowerSeries K`. -/
theorem signedConvolvedChebyshevU_generating_eq_powerSeriesInv {K : Type*} [Field K]
    (ε x : K) (s : ℕ) :
    ((1 - PowerSeries.C (2 * x) * PowerSeries.X - PowerSeries.C ε * PowerSeries.X ^ 2) ^
        (s + 1))⁻¹ =
      PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedChebyshevU K ε s n).eval x) :=
  Polynomial.Chebyshev.inv_signedConvolvedU_eval_denom ε x s

/-- Generating function identity for the unsigned convolved Chebyshev polynomials `U_n^{(s)}(X)`
in `PowerSeries R[X]`:
`(1 - 2 X T + T^2)^{s + 1} * ∑_{n ≥ 0} U_n^{(s)}(X) T^n = 1`. -/
theorem convolvedChebyshevU_generating_mul (R : Type*) [CommRing R] (s : ℕ) :
    (1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X + PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun n : ℕ ↦ convolvedChebyshevU R s n) = 1 :=
  Polynomial.Chebyshev.convolvedU_generating_mul R s

/-- Generating function identity for `convolvedChebyshevU` evaluated at any `x : R` in
`PowerSeries R`:
`(1 - 2 x T + T^2)^{s + 1} * ∑_{n ≥ 0} U_n^{(s)}(x) T^n = 1`. -/
theorem convolvedChebyshevU_generating_eval_mul (R : Type*) [CommRing R] (x : R) (s : ℕ) :
    (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun n : ℕ ↦ (convolvedChebyshevU R s n).eval x) = 1 := by
  have h := signedConvolvedChebyshevU_generating_eval_mul R (-1) x s
  simpa [convolvedChebyshevU_def, sub_eq_add_neg] using h

/-- `Ring.inverse` form of the evaluated generating function identity for `convolvedChebyshevU`
in `PowerSeries R`. -/
theorem convolvedChebyshevU_generating_eq_ringInverse (R : Type*) [CommRing R] (x : R) (s : ℕ) :
    Ring.inverse ((1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) ^ (s + 1)) =
      PowerSeries.mk (fun n : ℕ ↦ (convolvedChebyshevU R s n).eval x) := by
  have h := signedConvolvedChebyshevU_generating_eq_ringInverse R (-1) x s
  simpa [convolvedChebyshevU_def, sub_eq_add_neg] using h

/-- Field power-series inverse form of the evaluated generating function identity for
`convolvedChebyshevU` in `PowerSeries K`. -/
theorem convolvedChebyshevU_generating_eq_powerSeriesInv {K : Type*} [Field K] (x : K) (s : ℕ) :
    ((1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) ^ (s + 1))⁻¹ =
      PowerSeries.mk (fun n : ℕ ↦ (convolvedChebyshevU K s n).eval x) := by
  have h := signedConvolvedChebyshevU_generating_eq_powerSeriesInv (-1 : K) x s
  simpa [convolvedChebyshevU_def, sub_eq_add_neg] using h

/-- Identification of `convolvedChebyshevU R 0 n` with Mathlib's `Polynomial.Chebyshev.U R n`. -/
theorem convolvedChebyshevU_zero_eq_chebyshevU (R : Type*) [CommRing R] (n : ℕ) :
    convolvedChebyshevU R 0 n = Polynomial.Chebyshev.U R n :=
  Polynomial.Chebyshev.convolvedU_zero_eq_U R n

/-- Base value `U_0(X) = 1` for Mathlib's Chebyshev polynomials of the second kind. -/
theorem chebyshevU_zero (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.U R 0 = 1 :=
  Polynomial.Chebyshev.U_zero R

/-- Linear value `U_1(X) = 2 X` for Mathlib's Chebyshev polynomials of the second kind. -/
theorem chebyshevU_one (R : Type*) [CommRing R] :
    Polynomial.Chebyshev.U R 1 = 2 * Polynomial.X :=
  Polynomial.Chebyshev.U_one R

/-- Three-term recurrence `U_{n+2}(X) = 2 X U_{n+1}(X) - U_n(X)` for Mathlib's Chebyshev
polynomials of the second kind. -/
theorem chebyshevU_add_two (R : Type*) [CommRing R] (n : ℤ) :
    Polynomial.Chebyshev.U R (n + 2) =
      2 * Polynomial.X * Polynomial.Chebyshev.U R (n + 1) - Polynomial.Chebyshev.U R n :=
  Polynomial.Chebyshev.U_add_two R n

/-- Natural-number three-term recurrence `U_{n+2}(X) = 2 X U_{n+1}(X) - U_n(X)` for Mathlib's
Chebyshev polynomials of the second kind. -/
theorem chebyshevU_nat_add_two (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R (n + 2) =
      2 * Polynomial.X * Polynomial.Chebyshev.U R (n + 1) - Polynomial.Chebyshev.U R n := by
  simp

/-- Explicit binomial formula for Mathlib's `Polynomial.Chebyshev.U R (2 * n)` at even indices. -/
theorem chebyshevU_two_mul (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R (2 * n) =
      ∑ k ∈ range (n + 1),
        Polynomial.C ((-1 : R) ^ (n - k) * ((n + k).choose (2 * k) : R) * (2 : R) ^ (2 * k)) *
          Polynomial.X ^ (2 * k) :=
  Polynomial.Chebyshev.U_two_mul_nat R n

/-- Explicit binomial formula for Mathlib's `Polynomial.Chebyshev.U R (2 * n + 1)` at odd
indices. -/
theorem chebyshevU_two_mul_add_one (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R (2 * n + 1) =
      ∑ k ∈ range (n + 1),
        Polynomial.C ((-1 : R) ^ (n - k) * ((n + k + 1).choose (2 * k + 1) : R) *
          (2 : R) ^ (2 * k + 1)) * Polynomial.X ^ (2 * k + 1) :=
  Polynomial.Chebyshev.U_two_mul_add_one_nat R n

/-- Generating function identity for Mathlib's `Polynomial.Chebyshev.U R n` in
`PowerSeries R[X]`:
`(1 - 2 X T + T^2) * ∑_{n ≥ 0} U_n(X) T^n = 1`. -/
theorem chebyshevU_generating_mul (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n : ℕ ↦ Polynomial.Chebyshev.U R n) = 1 :=
  Polynomial.Chebyshev.powerSeries_U_mul R

/-- Generating function identity for Mathlib's `Polynomial.Chebyshev.U R n` evaluated at `x : R`
in `PowerSeries R`:
`(1 - 2 x T + T^2) * ∑_{n ≥ 0} U_n(x) T^n = 1`. -/
theorem chebyshevU_generating_eval_mul (R : Type*) [CommRing R] (x : R) :
    (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n : ℕ ↦ (Polynomial.Chebyshev.U R n).eval x) = 1 :=
  Polynomial.Chebyshev.powerSeries_U_eval_mul x

/-- `Ring.inverse` form of the generating function identity for Mathlib's
`Polynomial.Chebyshev.U R n` in `PowerSeries R[X]`. -/
theorem chebyshevU_generating_eq_ringInverse (R : Type*) [CommRing R] :
    Ring.inverse (1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X + PowerSeries.X ^ 2) =
      PowerSeries.mk (fun n : ℕ ↦ Polynomial.Chebyshev.U R n) :=
  Polynomial.Chebyshev.ringInverse_one_sub_two_mul_X_add_X_sq R

/-- Field power-series inverse form of the evaluated generating function identity for Mathlib's
`Polynomial.Chebyshev.U K n` in `PowerSeries K`. -/
theorem chebyshevU_generating_eq_powerSeriesInv {K : Type*} [Field K] (x : K) :
    (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2)⁻¹ =
      PowerSeries.mk (fun n : ℕ ↦ (Polynomial.Chebyshev.U K n).eval x) :=
  Polynomial.Chebyshev.inv_one_sub_two_mul_X_add_X_sq x

/-- Derivative of the zero-degree Chebyshev polynomial of the second kind `U_0(X) = 1`. -/
theorem derivative_chebyshevU_zero (R : Type*) [CommRing R] :
    Polynomial.derivative (Polynomial.Chebyshev.U R 0) = 0 := by
  simp

/-- Derivative identity `\frac{d}{dx} U_{n+1}(x) = 2 U_n^{(1)}(x)` for Chebyshev polynomials
of the second kind. -/
theorem derivative_chebyshevU_succ (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.derivative (Polynomial.Chebyshev.U R (n + 1)) = 2 * convolvedChebyshevU R 1 n := by
  rw [← Nat.cast_one, ← Nat.cast_add, ← convolvedChebyshevU_zero_eq_chebyshevU,
    derivative_convolvedChebyshevU_succ]
  simp [Polynomial.C_ofNat]

/-- Coefficientwise differentiation of the generating series of `Polynomial.Chebyshev.U R n`. -/
theorem derivative_series_chebyshevU (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n : ℕ ↦ Polynomial.derivative (Polynomial.Chebyshev.U R n)) =
      2 * PowerSeries.X * PowerSeries.mk (fun n : ℕ ↦ convolvedChebyshevU R 1 n) := by
  have h := derivative_series_convolvedChebyshevU R 0
  simp only [zero_add, Nat.cast_one, mul_one, map_ofNat,
    convolvedChebyshevU_zero_eq_chebyshevU] at h
  exact h

end

end Papers.arxiv_2603_15718
