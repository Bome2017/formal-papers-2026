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

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Chebyshev Polynomial Derivative Formulas

This module defines the shared sequences, convolution operations, scaled higher-order derivatives
of Chebyshev polynomials of the second kind, binomial coefficients `coeffA`, and rational analytic
continuations used throughout the formalization of arXiv:2605.03200, and proves the explicit
polynomial expansion of `U_N`, its `s`-th derivative, and the scaled expansion `eq6`.

## Main declarations

- `Papers.arxiv_2605_03200.chebyshevUDerivScaled`: the scaled `s`-th derivative
  `U_{N + s - 1}^{(s)}(z) / (2^s s!)`.
- `Papers.arxiv_2605_03200.coeffA`: the binomial coefficient
  `A_{N,s,j} = C(N - 1 + s - j, j) * C(N - 1 + s - 2j, s) * 2^{N - 1 - 2j}`.
- `Papers.arxiv_2605_03200.convolveSeq`: the `s`-fold self-convolution of a 1-indexed sequence.
- `Papers.arxiv_2605_03200.pellNum`, `jacobsthalNum`, `fibSection`: Pell, Jacobsthal, and
  Fibonacci `k`-section sequences on canonical `LinearRecurrence`, `Nat.fib`, and `Nat.lucas`.
- `Papers.arxiv_2605_03200.convolvedFib`, `convolvedPell`, `convolvedFibSection`: convolved
  Fibonacci, Pell, and `k`-section Fibonacci sequences.
- `Papers.arxiv_2605_03200.innerRationalSum`, `outerRationalSum`, `convolvedPellRational`:
  the rational functions representing the inner (`|z| < 1`), outer (`|z| > 1`), and convolved
  Pell analytic continuations on `ℂ \ {1}`.
- `Papers.arxiv_2605_03200.chebyshevU_eq_sum`: explicit expansion of `U_N`.
- `Papers.arxiv_2605_03200.iterate_derivative_chebyshevU_eval`: explicit `s`-th derivative of
  `U_N`.
- `Papers.arxiv_2605_03200.chebyshevUDerivScaled_eq_sum_coeffA`: scaled derivative expansion.

## Source correspondence

- `main.tex` (arXiv:2605.03200): Section 1 (`\label{eq1}` and
  higher-order derivative formula), Section 2 (sequences and `\label{eq2}`), and Section 3.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide notes).
-/

public section

namespace Papers.arxiv_2605_03200

open Polynomial Polynomial.Chebyshev Finset

/-! ### Scaled higher-order derivatives of Chebyshev polynomials of the second kind -/

/-- The scaled `s`-th derivative `U_{N + s - 1}^{(s)}(z) / (2^s s!)` of the Chebyshev polynomial
of the second kind `Polynomial.Chebyshev.U ℂ`, indexed with `N : ℕ` (`N ≥ 1` in the paper; at
`N = 0, s = 0` this evaluates `U ℂ (-1) = 0`). -/
noncomputable def chebyshevUDerivScaled (N s : ℕ) (z : ℂ) : ℂ :=
  (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ ((N : ℤ) + (s : ℤ) - 1))).eval z /
    ((2 : ℂ) ^ s * (s.factorial : ℂ))

/-- Definitional unfolding of `chebyshevUDerivScaled`. -/
theorem chebyshevUDerivScaled_def (N s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled N s z =
      (Polynomial.derivative^[s] (Polynomial.Chebyshev.U ℂ ((N : ℤ) + (s : ℤ) - 1))).eval z /
        ((2 : ℂ) ^ s * (s.factorial : ℂ)) := by rfl

/-- At `s = 0`, `chebyshevUDerivScaled N 0 z` reduces to `U_{N - 1}(z)`. -/
@[simp]
theorem chebyshevUDerivScaled_zero (N : ℕ) (z : ℂ) :
    chebyshevUDerivScaled N 0 z = (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval z := by
  simp [chebyshevUDerivScaled_def]

/-- `chebyshevUDerivScaled` agrees with the analytic complex `s`-th iterated derivative
`iteratedDeriv s` of `w ↦ (U ℂ (N + s - 1)).eval w` divided by `2^s s!`. -/
theorem chebyshevUDerivScaled_eq_iteratedDeriv (N s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled N s z =
      iteratedDeriv s (fun w : ℂ ↦
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) + (s : ℤ) - 1)).eval w) z /
        ((2 : ℂ) ^ s * (s.factorial : ℂ)) := by
  rw [chebyshevUDerivScaled_def, Polynomial.iteratedDeriv_eval]

/-! ### Coefficient `A_{N,s,j}` -/

/-- The binomial coefficient
`A_{N,s,j} = C(N - 1 + s - j, j) * C(N - 1 + s - 2j, s) * 2^{N - 1 - 2j}`. -/
def coeffA (N s j : ℕ) : ℕ :=
  (N - 1 + s - j).choose j * (N - 1 + s - 2 * j).choose s * 2 ^ (N - 1 - 2 * j)

/-- Definitional unfolding of `coeffA`. -/
theorem coeffA_def (N s j : ℕ) :
    coeffA N s j =
      (N - 1 + s - j).choose j * (N - 1 + s - 2 * j).choose s * 2 ^ (N - 1 - 2 * j) := by rfl

/-- Fundamental binomial identity for `coeffA`:
`A_{N, s, j} = C(N - 1 - j, j) * C(N - 1 - j + s, s) * 2^{N - 1 - 2j}` for `N ≥ 1` and
`2 * j ≤ N - 1`. -/
theorem coeffA_eq_choose_mul {N j : ℕ} (hN : 1 ≤ N) (hj : 2 * j ≤ N - 1) (s : ℕ) :
    coeffA N s j =
      (N - 1 - j).choose j * (N - 1 - j + s).choose s * 2 ^ (N - 1 - 2 * j) := by
  rw [coeffA_def]
  congr 1
  have h1 : j ≤ N - 1 + s - j := by omega
  have h2 : s ≤ N - 1 + s - 2 * j := by omega
  have h3 : j ≤ N - 1 - j := by omega
  have h4 : s ≤ N - 1 - j + s := by omega
  have hsub1 : N - 1 + s - j - j = N - 1 + s - 2 * j := by omega
  have hsub2 : N - 1 + s - 2 * j - s = N - 1 - 2 * j := by omega
  have hsub3 : N - 1 - j + s - s = N - 1 - j := by omega
  have hsub4 : N - 1 - j - j = N - 1 - 2 * j := by omega
  have hfac_lhs :
      (N - 1 + s - j).choose j * (N - 1 + s - 2 * j).choose s *
        (j.factorial * s.factorial * (N - 1 - 2 * j).factorial) =
        (N - 1 + s - j).factorial := by
    have ha := Nat.choose_mul_factorial_mul_factorial h1
    have hb := Nat.choose_mul_factorial_mul_factorial h2
    rw [hsub1] at ha
    rw [hsub2] at hb
    calc
      (N - 1 + s - j).choose j * (N - 1 + s - 2 * j).choose s *
          (j.factorial * s.factorial * (N - 1 - 2 * j).factorial)
          = (N - 1 + s - j).choose j * j.factorial *
              ((N - 1 + s - 2 * j).choose s * s.factorial * (N - 1 - 2 * j).factorial) := by ring
      _ = (N - 1 + s - j).choose j * j.factorial * (N - 1 + s - 2 * j).factorial := by rw [hb]
      _ = (N - 1 + s - j).factorial := ha
  have hfac_rhs :
      (N - 1 - j).choose j * (N - 1 - j + s).choose s *
        (j.factorial * s.factorial * (N - 1 - 2 * j).factorial) =
        (N - 1 - j + s).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial h3
    have hd := Nat.choose_mul_factorial_mul_factorial h4
    rw [hsub4] at hc
    rw [hsub3] at hd
    calc
      (N - 1 - j).choose j * (N - 1 - j + s).choose s *
          (j.factorial * s.factorial * (N - 1 - 2 * j).factorial)
          = ((N - 1 - j).choose j * j.factorial * (N - 1 - 2 * j).factorial) *
              ((N - 1 - j + s).choose s * s.factorial) := by ring
      _ = (N - 1 - j).factorial * ((N - 1 - j + s).choose s * s.factorial) := by rw [hc]
      _ = (N - 1 - j + s).choose s * s.factorial * (N - 1 - j).factorial := by ring
      _ = (N - 1 - j + s).factorial := hd
  have hidx : N - 1 + s - j = N - 1 - j + s := by omega
  have hpos : 0 < j.factorial * s.factorial * (N - 1 - 2 * j).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [hfac_lhs, hfac_rhs, hidx]

/-! ### Self-convolution and classical linear recurrent sequences -/

/-- The `s`-fold self-convolution of a 1-indexed sequence `a : ℕ → R`, defined recursively by
`a^{(0)}_N = a_N` and `a^{(s)}_N = ∑_{j = 0}^{N - 1} a_{j + 1} a^{(s - 1)}_{N - j}`. -/
def convolveSeq {R : Type*} [Semiring R] (a : ℕ → R) : ℕ → ℕ → R
  | 0, N => a N
  | s + 1, N => ∑ j ∈ Finset.range N, a (j + 1) * convolveSeq a s (N - j)

/-- Zero-order self-convolution returns the original sequence. -/
@[simp]
theorem convolveSeq_zero {R : Type*} [Semiring R] (a : ℕ → R) (N : ℕ) :
    convolveSeq a 0 N = a N := by rfl

/-- Successor-order self-convolution step. -/
theorem convolveSeq_succ {R : Type*} [Semiring R] (a : ℕ → R) (s N : ℕ) :
    convolveSeq a (s + 1) N =
      ∑ j ∈ Finset.range N, a (j + 1) * convolveSeq a s (N - j) := by rfl

/-- At `N = 0`, any positive-order self-convolution vanishes. -/
@[simp]
theorem convolveSeq_succ_zero {R : Type*} [Semiring R] (a : ℕ → R) (s : ℕ) :
    convolveSeq a (s + 1) 0 = 0 := by
  simp [convolveSeq_succ]

/-- At `N = 1`, if `a 1 = 1`, every `s`-fold self-convolution equals `1`. -/
theorem convolveSeq_one {R : Type*} [Semiring R] {a : ℕ → R} (ha : a 1 = 1) (s : ℕ) :
    convolveSeq a s 1 = 1 := by
  induction s with
  | zero => exact ha
  | succ s ih => simp [convolveSeq_succ, ha, ih]

/-- Ring homomorphisms commute with `convolveSeq`. -/
theorem map_convolveSeq {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (a : ℕ → R) (s N : ℕ) :
    f (convolveSeq a s N) = convolveSeq (fun n ↦ f (a n)) s N := by
  induction s generalizing N with
  | zero => rfl
  | succ s ih =>
    simp only [convolveSeq_succ, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih]

/-- Bridge between canonical `Nat.lucas` and `LinearRecurrence.lucasV 1 (-1)` over any commutative
ring `R`. -/
theorem lucas_eq_lucasV (R : Type*) [CommRing R] (n : ℕ) :
    (Nat.lucas n : R) = LinearRecurrence.lucasV (1 : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LinearRecurrence.lucasV_zero]
  | one => simp [LinearRecurrence.lucasV_one]
  | more n ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ih0, ih1, LinearRecurrence.lucasV_add_two]
    ring

/-- For `k ≥ 2`, the canonical Lucas number satisfies `3 ≤ Nat.lucas k`. -/
theorem three_le_lucas {k : ℕ} (hk : 2 ≤ k) : 3 ≤ Nat.lucas k := by
  have hmono : Nat.lucas 2 ≤ Nat.lucas k := by
    rcases hk.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (Nat.lucas_strictMonoOn (by simp) (by simp; omega) hlt)
  simpa [Nat.lucas_two] using hmono

/-- For `k ≥ 3`, the canonical Lucas number satisfies `4 ≤ Nat.lucas k`. -/
theorem four_le_lucas {k : ℕ} (hk : 3 ≤ k) : 4 ≤ Nat.lucas k := by
  have h3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have hmono : Nat.lucas 3 ≤ Nat.lucas k := by
    rcases hk.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (Nat.lucas_strictMonoOn (by simp) (by simp; omega) hlt)
  simpa [h3] using hmono

/-- The Pell sequence `P_n = LinearRecurrence.lucasU 2 (-1) n`, satisfying `P_0 = 0`, `P_1 = 1`,
`P_2 = 2`, and `P_{n + 2} = 2 P_{n + 1} + P_n`. -/
def pellNum (n : ℕ) : ℤ :=
  LinearRecurrence.lucasU (2 : ℤ) (-1) n

/-- Definitional unfolding of `pellNum`. -/
theorem pellNum_def (n : ℕ) : pellNum n = LinearRecurrence.lucasU (2 : ℤ) (-1) n := by rfl

@[simp] theorem pellNum_zero : pellNum 0 = 0 := by
  rw [pellNum_def, LinearRecurrence.lucasU_zero]

@[simp] theorem pellNum_one : pellNum 1 = 1 := by
  rw [pellNum_def, LinearRecurrence.lucasU_one]

/-- Recurrence relation for the Pell numbers. -/
theorem pellNum_add_two (n : ℕ) :
    pellNum (n + 2) = 2 * pellNum (n + 1) + pellNum n := by
  rw [pellNum_def, pellNum_def, pellNum_def, LinearRecurrence.lucasU_add_two]
  ring

@[simp] theorem pellNum_two : pellNum 2 = 2 := by
  rw [show pellNum 2 = pellNum (0 + 2) from rfl, pellNum_add_two]
  simp

/-- The Jacobsthal sequence `J_n = LinearRecurrence.lucasU 1 (-2) n`, satisfying `J_0 = 0`,
`J_1 = 1`, `J_2 = 1`, and `J_{n + 2} = J_{n + 1} + 2 J_n`. -/
def jacobsthalNum (n : ℕ) : ℤ :=
  LinearRecurrence.lucasU (1 : ℤ) (-2) n

/-- Definitional unfolding of `jacobsthalNum`. -/
theorem jacobsthalNum_def (n : ℕ) :
    jacobsthalNum n = LinearRecurrence.lucasU (1 : ℤ) (-2) n := by rfl

@[simp] theorem jacobsthalNum_zero : jacobsthalNum 0 = 0 := by
  rw [jacobsthalNum_def, LinearRecurrence.lucasU_zero]

@[simp] theorem jacobsthalNum_one : jacobsthalNum 1 = 1 := by
  rw [jacobsthalNum_def, LinearRecurrence.lucasU_one]

/-- Recurrence relation for the Jacobsthal numbers. -/
theorem jacobsthalNum_add_two (n : ℕ) :
    jacobsthalNum (n + 2) = jacobsthalNum (n + 1) + 2 * jacobsthalNum n := by
  rw [jacobsthalNum_def, jacobsthalNum_def, jacobsthalNum_def, LinearRecurrence.lucasU_add_two]
  ring

@[simp] theorem jacobsthalNum_two : jacobsthalNum 2 = 1 := by
  rw [show jacobsthalNum 2 = jacobsthalNum (0 + 2) from rfl, jacobsthalNum_add_two]
  simp

/-- The `k`-section of the Fibonacci sequence `Φ_{N,k} = F_{N k} / F_k`. -/
def fibSection (k N : ℕ) : ℕ :=
  Nat.fib (N * k) / Nat.fib k

/-- Definitional unfolding of `fibSection`. -/
theorem fibSection_def (k N : ℕ) : fibSection k N = Nat.fib (N * k) / Nat.fib k := by rfl

@[simp] theorem fibSection_zero (k : ℕ) : fibSection k 0 = 0 := by
  simp [fibSection_def]

@[simp] theorem fibSection_one {k : ℕ} (hk : 1 ≤ k) : fibSection k 1 = 1 := by
  have hpos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  simp [fibSection_def, Nat.div_self hpos]

/-- Second initial value of the `k`-section Fibonacci sequence: `Φ_{2,k} = L_k` for `1 ≤ k`. -/
@[simp] theorem fibSection_two {k : ℕ} (hk : 1 ≤ k) : fibSection k 2 = Nat.lucas k := by
  have hpos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  rw [fibSection_def, Nat.fib_two_mul_eq_fib_mul_lucas, Nat.mul_div_cancel_left _ hpos]

@[simp] theorem fibSection_k_one (N : ℕ) : fibSection 1 N = Nat.fib N := by
  simp [fibSection_def]

/-- Exact divisibility `F_k ∣ F_{N k}`, so `F_k * Φ_{N,k} = F_{N k}`. -/
theorem fib_mul_fibSection (k N : ℕ) : Nat.fib k * fibSection k N = Nat.fib (N * k) := by
  rw [fibSection_def]
  have hdvd : Nat.fib k ∣ Nat.fib (N * k) := by
    simpa [Nat.mul_comm] using Nat.fib_dvd k (N * k) (dvd_mul_left k N)
  exact Nat.mul_div_cancel' hdvd

/-- The convolved Fibonacci numbers `F_N^{(s)}`. -/
def convolvedFib (s N : ℕ) : ℕ :=
  convolveSeq Nat.fib s N

/-- Definitional unfolding of `convolvedFib`. -/
theorem convolvedFib_def (s N : ℕ) : convolvedFib s N = convolveSeq Nat.fib s N := by rfl

@[simp] theorem convolvedFib_zero (N : ℕ) : convolvedFib 0 N = Nat.fib N := by rfl

/-- Convolution step for `convolvedFib`. -/
theorem convolvedFib_succ (s N : ℕ) :
    convolvedFib (s + 1) N =
      ∑ j ∈ Finset.range N, Nat.fib (j + 1) * convolvedFib s (N - j) := by rfl

@[simp] theorem convolvedFib_one (s : ℕ) : convolvedFib s 1 = 1 :=
  convolveSeq_one (by decide) s

/-- The convolved Pell numbers `P_N^{(s)}`. -/
def convolvedPell (s N : ℕ) : ℤ :=
  convolveSeq pellNum s N

/-- Definitional unfolding of `convolvedPell`. -/
theorem convolvedPell_def (s N : ℕ) : convolvedPell s N = convolveSeq pellNum s N := by rfl

@[simp] theorem convolvedPell_zero (N : ℕ) : convolvedPell 0 N = pellNum N := by rfl

/-- Convolution step for `convolvedPell`. -/
theorem convolvedPell_succ (s N : ℕ) :
    convolvedPell (s + 1) N =
      ∑ j ∈ Finset.range N, pellNum (j + 1) * convolvedPell s (N - j) := by rfl

@[simp] theorem convolvedPell_one (s : ℕ) : convolvedPell s 1 = 1 :=
  convolveSeq_one pellNum_one s

/-- The convolved `k`-section Fibonacci numbers `Φ_{N,k}^{(s)}`. -/
def convolvedFibSection (k s N : ℕ) : ℕ :=
  convolveSeq (fibSection k) s N

/-- Definitional unfolding of `convolvedFibSection`. -/
theorem convolvedFibSection_def (k s N : ℕ) :
    convolvedFibSection k s N = convolveSeq (fibSection k) s N := by rfl

@[simp] theorem convolvedFibSection_zero (k N : ℕ) :
    convolvedFibSection k 0 N = fibSection k N := by rfl

/-- Convolution step for `convolvedFibSection`. -/
theorem convolvedFibSection_succ (k s N : ℕ) :
    convolvedFibSection k (s + 1) N =
      ∑ j ∈ Finset.range N, fibSection k (j + 1) * convolvedFibSection k s (N - j) := by rfl

@[simp] theorem convolvedFibSection_k_one (s N : ℕ) :
    convolvedFibSection 1 s N = convolvedFib s N := by
  simp only [convolvedFibSection_def, convolvedFib_def]
  congr 1
  funext n
  exact fibSection_k_one n

@[simp] theorem convolvedFibSection_one {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    convolvedFibSection k s 1 = 1 :=
  convolveSeq_one (fibSection_one hk) s

/-! ### Rational functions for inner and outer analytic continuations -/

/-- The rational function
`∑_{j=0}^{⌊(N-1)/2⌋} (-1)^j C(N - 1 - j, j) (2z)^{N - 1 - 2j} / (1 - z)^{N - j}`,
analytic on `ℂ \ {1}`, giving the analytic continuation of
`∑_{σ=0}^∞ z^σ U_{N + σ - 1}^{(σ)}(z) / (2^σ σ!)` from `{|z| < 1}`. -/
noncomputable def innerRationalSum (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
    (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) * (2 * z) ^ (N - 1 - 2 * j) / (1 - z) ^ (N - j)

/-- Definitional unfolding of `innerRationalSum`. -/
theorem innerRationalSum_def (N : ℕ) (z : ℂ) :
    innerRationalSum N z =
      ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
        (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
          (2 * z) ^ (N - 1 - 2 * j) / (1 - z) ^ (N - j) := by rfl

/-- The rational function
`∑_{j=0}^{⌊(N-1)/2⌋} (-1)^j C(N - 1 - j, j) 2^{N - 1 - 2j} z^{2N - 1 - 3j} / (z - 1)^{N - j}`,
analytic on `ℂ \ {1}`, giving the analytic continuation of
`∑_{σ=0}^∞ z^{-σ} U_{N + σ - 1}^{(σ)}(z) / (2^σ σ!)` from `{|z| > 1}`. -/
noncomputable def outerRationalSum (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
    (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
      (2 : ℂ) ^ (N - 1 - 2 * j) * z ^ (2 * N - 1 - 3 * j) / (z - 1) ^ (N - j)

/-- Definitional unfolding of `outerRationalSum`. -/
theorem outerRationalSum_def (N : ℕ) (z : ℂ) :
    outerRationalSum N z =
      ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
        (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
          (2 : ℂ) ^ (N - 1 - 2 * j) * z ^ (2 * N - 1 - 3 * j) / (z - 1) ^ (N - j) := by rfl

/-- The rational function
`(-I)^{N - 1} ∑_{j=0}^{⌊(N-1)/2⌋} (-1)^j C(N - 1 - j, j) (2 I)^{N - 1 - 2j} / (1 - w)^{N - j}`,
analytic on `ℂ \ {1}`, giving the analytic continuation of `∑_{σ=0}^∞ w^σ P_N^{(σ)}` from
`{‖w‖ < 1}`. -/
noncomputable def convolvedPellRational (N : ℕ) (w : ℂ) : ℂ :=
  (-Complex.I) ^ (N - 1) *
    ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
      (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
        (2 * Complex.I) ^ (N - 1 - 2 * j) / (1 - w) ^ (N - j)

/-- Definitional unfolding of `convolvedPellRational`. -/
theorem convolvedPellRational_def (N : ℕ) (w : ℂ) :
    convolvedPellRational N w =
      (-Complex.I) ^ (N - 1) *
        ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
          (-1 : ℂ) ^ j * ((N - 1 - j).choose j : ℂ) *
            (2 * Complex.I) ^ (N - 1 - 2 * j) / (1 - w) ^ (N - j) := by rfl

/-- At `w = I`, `convolvedPellRational N I` coincides with
`(-I)^{N - 1} * innerRationalSum N I`. -/
theorem convolvedPellRational_I (N : ℕ) :
    convolvedPellRational N Complex.I = (-Complex.I) ^ (N - 1) * innerRationalSum N Complex.I := by
  rw [convolvedPellRational_def, innerRationalSum_def]

/-! ### Explicit expansion of `U_N`, its `s`-th derivative, and `\label{eq6}` -/

/-- Explicit binomial expansion of the Chebyshev polynomial of the second kind:
`U_n(X) = ∑_{j = 0}^{⌊n/2⌋} (-1)^j C(n - j, j) (2X)^{n - 2j}` over any commutative ring `R`. -/
theorem chebyshevU_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R (n : ℤ) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : R[X]) ^ j * ((n - j).choose j : R[X]) * (2 * Polynomial.X) ^ (n - 2 * j) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hrec : Polynomial.Chebyshev.U R ((n + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U R ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.U R (n : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.U_add_two R (n : ℤ)
    rw [hrec, ih0, ih1]
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hdiv]
    conv_rhs => rw [Finset.sum_range_succ']
    have hfirst : (-1 : R[X]) ^ 0 * ((n + 2 - 0).choose 0 : R[X]) *
        (2 * Polynomial.X) ^ (n + 2 - 2 * 0) = (2 * Polynomial.X) ^ (n + 2) := by simp
    rw [hfirst]
    have hmul :
        2 * Polynomial.X *
          ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
            (-1 : R[X]) ^ j * ((n + 1 - j).choose j : R[X]) *
              (2 * Polynomial.X) ^ (n + 1 - 2 * j) =
          (2 * Polynomial.X) ^ (n + 2) +
            ∑ k ∈ Finset.range (n / 2 + 1),
              (-1 : R[X]) ^ (k + 1) * ((n - k).choose (k + 1) : R[X]) *
                (2 * Polynomial.X) ^ (n - 2 * k) := by
      rw [Finset.sum_range_succ', mul_add]
      have h0 : 2 * Polynomial.X *
          ((-1 : R[X]) ^ 0 * ((n + 1 - 0).choose 0 : R[X]) *
            (2 * Polynomial.X) ^ (n + 1 - 2 * 0)) = (2 * Polynomial.X) ^ (n + 2) := by
        simp [pow_succ']
      rw [h0, add_comm, Finset.mul_sum]
      congr 1
      have hle : (n + 1) / 2 ≤ n / 2 + 1 := by omega
      rw [← Finset.sum_subset (Finset.range_mono hle)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < (n + 1) / 2 := Finset.mem_range.mp hk
        have hexp : n + 1 - 2 * (k + 1) + 1 = n - 2 * k := by omega
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        calc
          2 * Polynomial.X *
              ((-1 : R[X]) ^ (k + 1) * ((n - k).choose (k + 1) : R[X]) *
                (2 * Polynomial.X) ^ (n + 1 - 2 * (k + 1)))
              = (-1 : R[X]) ^ (k + 1) * ((n - k).choose (k + 1) : R[X]) *
                  ((2 * Polynomial.X) ^ (n + 1 - 2 * (k + 1) + 1)) := by
                rw [pow_succ']; ring
          _ = (-1 : R[X]) ^ (k + 1) * ((n - k).choose (k + 1) : R[X]) *
                (2 * Polynomial.X) ^ (n - 2 * k) := by rw [hexp]
      · intro k hk hnot
        have h1 : k < n / 2 + 1 := Finset.mem_range.mp hk
        have h2 : ¬ k < (n + 1) / 2 := by simpa using hnot
        have hlt : n - k < k + 1 := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [hmul, add_sub_assoc]
    rw [add_comm ((2 * Polynomial.X) ^ (n + 2))]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
    have hsub1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
    have hsub2 : n + 2 - 2 * (k + 1) = n - 2 * k := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring

private lemma iterate_derivative_two_mul_X_pow (R : Type*) [CommRing R] (s m : ℕ) :
    Polynomial.derivative^[s] ((2 * Polynomial.X : R[X]) ^ m) =
      (s.factorial : R[X]) * (m.choose s : R[X]) * (2 : R[X]) ^ m * Polynomial.X ^ (m - s) := by
  have hpow : (2 * Polynomial.X : R[X]) ^ m = Polynomial.C ((2 : R) ^ m) * Polynomial.X ^ m := by
    rw [mul_pow, ← Polynomial.C_ofNat, ← map_pow]
  rw [hpow, Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_smul]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Polynomial.C_pow, Polynomial.C_ofNat,
    Polynomial.smul_eq_C_mul]
  simp only [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast]
  ring

/-- Explicit `s`-th derivative of the Chebyshev polynomial of the second kind:
`U_n^{(s)}(z) = s! ∑_{j = 0}^{⌊(n - s)/2⌋} (-1)^j C(n - j, j) C(n - 2j, s) 2^{n - 2j} z^{n-2j-s}`
for all `0 ≤ s ≤ n`. -/
theorem iterate_derivative_chebyshevU_eval (R : Type*) [CommRing R] {n s : ℕ}
    (hs : s ≤ n) (z : R) :
    (Polynomial.derivative^[s] (Polynomial.Chebyshev.U R (n : ℤ))).eval z =
      (s.factorial : R) *
        ∑ j ∈ Finset.range ((n - s) / 2 + 1),
          (-1 : R) ^ j * ((n - j).choose j : R) * ((n - 2 * j).choose s : R) *
            (2 : R) ^ (n - 2 * j) * z ^ (n - 2 * j - s) := by
  rw [chebyshevU_eq_sum R n]
  have hsum :
      Polynomial.derivative^[s]
          (∑ j ∈ Finset.range (n / 2 + 1),
            (-1 : R[X]) ^ j * ((n - j).choose j : R[X]) * (2 * Polynomial.X) ^ (n - 2 * j)) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (-1 : R[X]) ^ j * ((n - j).choose j : R[X]) *
            Polynomial.derivative^[s] ((2 * Polynomial.X : R[X]) ^ (n - 2 * j)) := by
    rw [Polynomial.iterate_derivative_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hC : (-1 : R[X]) ^ j * ((n - j).choose j : R[X]) =
        Polynomial.C ((-1 : R) ^ j * ((n - j).choose j : R)) := by
      simp [map_mul, map_pow]
    rw [hC, Polynomial.iterate_derivative_C_mul]
  rw [hsum]
  change (Polynomial.evalRingHom z) _ = _
  rw [map_sum]
  have hle : (n - s) / 2 + 1 ≤ n / 2 + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hle), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iterate_derivative_two_mul_X_pow]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    ring
  · intro j hj hnot
    have h1 : j < n / 2 + 1 := Finset.mem_range.mp hj
    have h2 : ¬ j < (n - s) / 2 + 1 := by simpa using hnot
    have hlt : n - 2 * j < s := by omega
    rw [iterate_derivative_two_mul_X_pow]
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Explicit expansion of the scaled derivative:
`U_{N + s - 1}^{(s)}(z) / (2^s s!) = ∑_{j = 0}^{⌊(N - 1)/2⌋} (-1)^j A_{N,s,j} z^{N - 1 - 2j}`
for all `N ≥ 1`, `s : ℕ`, and `z : ℂ`. -/
theorem chebyshevUDerivScaled_eq_sum_coeffA {N : ℕ} (hN : 1 ≤ N) (s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled N s z =
      ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
        (-1 : ℂ) ^ j * (coeffA N s j : ℂ) * z ^ (N - 1 - 2 * j) := by
  have hint : ((N : ℤ) + (s : ℤ) - 1) = ((N - 1 + s : ℕ) : ℤ) := by omega
  have hs : s ≤ N - 1 + s := Nat.le_add_left s (N - 1)
  rw [chebyshevUDerivScaled_def, hint, iterate_derivative_chebyshevU_eval ℂ hs z]
  have hsub : N - 1 + s - s = N - 1 := by omega
  rw [hsub]
  have hfac_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hpow_ne : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : 2 * j ≤ N - 1 := by
    have := Finset.mem_range.mp hj
    omega
  have hexp1 : N - 1 + s - 2 * j = (N - 1 - 2 * j) + s := by omega
  have hexp2 : N - 1 + s - 2 * j - s = N - 1 - 2 * j := by omega
  rw [hexp2, coeffA_def]
  rw [show (2 : ℂ) ^ (N - 1 + s - 2 * j) = (2 : ℂ) ^ (N - 1 - 2 * j) * (2 : ℂ) ^ s by
    rw [hexp1, pow_add]]
  push_cast
  field_simp [hfac_ne, hpow_ne]

end Papers.arxiv_2605_03200
