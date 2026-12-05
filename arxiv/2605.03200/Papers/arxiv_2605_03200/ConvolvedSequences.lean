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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2605_03200.Defs
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Generating Functions, Convolved Linear Recurrent Sequences, and Boundary Values

This module establishes formal power series generating functions for scaled higher-order
derivatives of Chebyshev polynomials of the second kind and for self-convolved Lucas sequences,
derives Chebyshev derivative representations of Fibonacci, Pell, Jacobsthal, and `k`-section
Fibonacci sequences together with their convolutions on canonical `Nat.fib`, `Nat.lucas`, and
`LinearRecurrence.lucasU`, verifies small-index closed forms, and proves the Laurent expansion
and boundary evaluations at `z = ±1`.

## Main declarations

- `chebyshevU_powerSeries_mul`, `chebyshevUDerivScaled_powerSeries_mul`, `convolveSeq_powerSeries`,
  `lucasU_powerSeries_mul`, `convolveSeq_lucasU_neg_one`, `convolveSeq_lucasU_one`: formal power
  series generating functions and master convolution bridges.
- `fibSection_eq_lucasU`, `fibSection_add_two`, `fibSection_eq_sum`: recurrence and explicit
  binomial sum for the `k`-section Fibonacci numbers on `Nat.lucas`.
- `convolvedFib_eq_chebyshevUDerivScaled`, `fib_eq_chebyshevU`,
  `convolvedFibSection_eq_chebyshevUDerivScaled_odd`,
  `convolvedFibSection_eq_chebyshevUDerivScaled_even`, `fibSection_eq_chebyshevU_odd`,
  `fibSection_eq_chebyshevU_even`, `convolvedPell_eq_chebyshevUDerivScaled`,
  `pellNum_eq_chebyshevU`, `jacobsthalNum_eq_chebyshevU`: Chebyshev derivative representations.
- `convolvedFib_two`..`_five`, `convolvedPell_two`..`_five`, `convolvedFibSection_two`..`_four`:
  small-index closed forms (including the repaired `N = 3, 4` formulas for `Φ_{N,k}^{(s)}`).
- `chebyshevUDerivScaled_laurent`, `sum_choose_vandermonde_shifted`, `chebyshevUDerivScaled_one`,
  `chebyshevUDerivScaled_neg`, `chebyshevUDerivScaled_neg_one`: Laurent expansion, shifted
  Vandermonde identity, parity, and boundary values at `z = ±1`.

## Source correspondence

- `main.tex` (arXiv:2605.03200): Section 2
  (`\label{eq2}`–`\label{eq5}`, small-index displays at lines 107–144) and
  Section 3.2 (`\label{lem4}`, lines 461–487).

## Formalization Notes

The small-index displays for `Φ_{3,k}^{(s)}` and `Φ_{4,k}^{(s)}` (`main.tex:142-143`) contain a
sign error on the `(-1)^k` term at `N = 3` and leading factor `1 / 2` instead of `1 / 6` at
`N = 4`. This module proves the repaired formulas in `convolvedFibSection_three` and
`convolvedFibSection_four`; see `README.md#formalization-notes` and
`Papers/arxiv_2605_03200/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2605_03200

open Finset Polynomial PowerSeries

/-! ### Private algebraic and power series helpers -/

private lemma map_lucasU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p q : R) (n : ℕ) :
    f (LinearRecurrence.lucasU p q n) = LinearRecurrence.lucasU (f p) (f q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LinearRecurrence.lucasU_zero]
  | one => simp [LinearRecurrence.lucasU_one]
  | more n ih0 ih1 => simp only [LinearRecurrence.lucasU_add_two, map_sub, map_mul, ih0, ih1]

private lemma coeff_quadratic_mul {R : Type*} [CommRing R] (p q : R) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n
        ((1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * f) =
      match n with
      | 0 => PowerSeries.coeff 0 f
      | 1 => PowerSeries.coeff 1 f - p * PowerSeries.coeff 0 f
      | k + 2 =>
        PowerSeries.coeff (k + 2) f - p * PowerSeries.coeff (k + 1) f +
          q * PowerSeries.coeff k f := by
  rw [show (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * f =
      f - PowerSeries.C p * (f * PowerSeries.X) +
        PowerSeries.C q * (f * PowerSeries.X ^ 2) by ring,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | k <;> simp [PowerSeries.coeff_mul_X_pow']

private lemma quadratic_mul_mk_eq_one {R : Type*} [CommRing R] (p q : R) (a : ℕ → R)
    (h0 : a 0 = 1) (h1 : a 1 = p) (hrec : ∀ n, a (n + 2) = p * a (n + 1) - q * a n) :
    (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
      PowerSeries.mk a = 1 := by
  ext n
  rw [coeff_quadratic_mul]
  rcases n with _ | _ | k
  · simp [h0]
  · simp [h0, h1]
  · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    rw [hrec k]; ring

private lemma powerSeries_eq_of_mul_eq_one {R : Type*} [CommRing R] {Q F G : PowerSeries R}
    (hF : Q * F = 1) (hG : Q * G = 1) : F = G := by
  calc F = 1 * F := (one_mul F).symm
    _ = (Q * G) * F := by rw [hG]
    _ = G * (Q * F) := by ring
    _ = G := by rw [hF, mul_one]

private lemma chebyshevUDerivScaled_one_arg (s : ℕ) (t : ℂ) :
    chebyshevUDerivScaled 1 s t = 1 := by
  rw [chebyshevUDerivScaled_eq_sum_coeffA (by decide) s t]; simp [coeffA_def]

private lemma chebyshevUDerivScaled_two_arg (s : ℕ) (t : ℂ) :
    chebyshevUDerivScaled 2 s t = 2 * ((s : ℂ) + 1) * t := by
  rw [chebyshevUDerivScaled_eq_sum_coeffA (by decide) s t]
  have hch : (1 + s).choose s = s + 1 := by
    rw [show 1 + s = s + 1 by omega, Nat.choose_succ_self_right]
  simp only [show (2 - 1) / 2 + 1 = 1 from rfl, Finset.sum_range_one, pow_zero, one_mul,
    Nat.mul_zero, Nat.sub_zero, coeffA_def, show 2 - 1 = 1 from rfl, Nat.choose_zero_right,
    pow_one, hch, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma chebyshevUDerivScaled_step (s : ℕ) (t : ℂ) :
    (1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun j ↦ chebyshevUDerivScaled (j + 1) (s + 1) t) =
      PowerSeries.mk (fun j ↦ chebyshevUDerivScaled (j + 1) s t) := by
  rw [show 1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.X ^ 2 =
      1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.C 1 * PowerSeries.X ^ 2 by simp]
  ext n
  rw [coeff_quadratic_mul]
  rcases n with _ | _ | k
  · simp [chebyshevUDerivScaled_one_arg]
  · simp only [PowerSeries.coeff_mk, show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl]
    rw [chebyshevUDerivScaled_two_arg, chebyshevUDerivScaled_one_arg, chebyshevUDerivScaled_two_arg]
    push_cast; ring
  · simp only [PowerSeries.coeff_mk]
    have hderiv := congrArg (Polynomial.derivative^[s + 1])
      (Polynomial.Chebyshev.U_add_two ℂ ((k + s + 1 : ℕ) : ℤ))
    rw [Polynomial.iterate_derivative_sub,
      show 2 * Polynomial.X * Polynomial.Chebyshev.U ℂ (((k + s + 1 : ℕ) : ℤ) + 1) =
          Polynomial.C (2 : ℂ) *
            (Polynomial.X * Polynomial.Chebyshev.U ℂ (((k + s + 1 : ℕ) : ℤ) + 1)) by
        simp [Polynomial.C_ofNat, mul_assoc],
      Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_mul] at hderiv
    have heval := congrArg (Polynomial.eval t) hderiv
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast] at heval
    have hpow_ne : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero s two_ne_zero
    have hfac_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hs1_ne : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
    simp only [chebyshevUDerivScaled_def,
      show ((k + 3 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 = (((k + s + 1 : ℕ) : ℤ) + 2) by omega,
      show ((k + 2 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 = (((k + s + 1 : ℕ) : ℤ) + 1) by omega,
      show ((k + 1 : ℕ) : ℤ) + ((s + 1 : ℕ) : ℤ) - 1 = ((k + s + 1 : ℕ) : ℤ) by omega,
      show ((k + 3 : ℕ) : ℤ) + (s : ℤ) - 1 = (((k + s + 1 : ℕ) : ℤ) + 1) by omega]
    rw [heval, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp [hpow_ne, hfac_ne, hs1_ne]
    ring

/-! ### Formal power series generating functions -/

/-- Generating function identity for Chebyshev polynomials of the second kind:
`(1 - 2 t X + X^2) * ∑_{j ≥ 0} U_j(t) X^j = 1` in `PowerSeries ℂ`. -/
theorem chebyshevU_powerSeries_mul (t : ℂ) :
    (1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk (fun j ↦ (Polynomial.Chebyshev.U ℂ (j : ℤ)).eval t) = 1 := by
  have h := quadratic_mul_mk_eq_one (2 * t) 1
    (fun j ↦ (Polynomial.Chebyshev.U ℂ (j : ℤ)).eval t) (by simp) (by simp) (fun n ↦ by
      have hrec := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.U_add_two ℂ (n : ℤ))
      push_cast at hrec ⊢
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at hrec
      rw [one_mul]; exact hrec)
  simpa using h

/-- Generating function identity for scaled higher-order derivatives of Chebyshev polynomials of
the second kind: `(1 - 2 t X + X^2)^{s + 1} * ∑_{j ≥ 0} U_{j + s}^{(s)}(t) / (2^s s!) X^j = 1`. -/
theorem chebyshevUDerivScaled_powerSeries_mul (s : ℕ) (t : ℂ) :
    (1 - PowerSeries.C (2 * t) * PowerSeries.X + PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun j ↦ chebyshevUDerivScaled (j + 1) s t) = 1 := by
  induction s with
  | zero => simpa [chebyshevUDerivScaled_zero] using chebyshevU_powerSeries_mul t
  | succ s ih => rw [pow_succ, mul_assoc, chebyshevUDerivScaled_step, ih]

/-- The generating series of the `s`-fold self-convolution `convolveSeq a s` equals the
`(s + 1)`-th power of the generating series of `a`. -/
theorem convolveSeq_powerSeries (R : Type*) [CommSemiring R] (a : ℕ → R) (s : ℕ) :
    PowerSeries.mk (fun n ↦ convolveSeq a s (n + 1)) =
      (PowerSeries.mk (fun n ↦ a (n + 1))) ^ (s + 1) := by
  induction s with
  | zero => simp [convolveSeq_zero]
  | succ s ih =>
    rw [pow_succ', ← ih]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (PowerSeries.mk fun m ↦ a (m + 1)) *
          PowerSeries.coeff j (PowerSeries.mk fun m ↦ convolveSeq a s (m + 1))),
      convolveSeq_succ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, show n + 1 - j = n - j + 1 by omega]

/-- Generating function identity for the general Lucas sequence `LinearRecurrence.lucasU p q`:
`(1 - p X + q X^2) * ∑_{n ≥ 0} U_{n + 1}(p, q) X^n = 1`. -/
theorem lucasU_powerSeries_mul {R : Type*} [CommRing R] (p q : R) :
    (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n ↦ LinearRecurrence.lucasU p q (n + 1)) = 1 := by
  refine quadratic_mul_mk_eq_one p q (fun n ↦ LinearRecurrence.lucasU p q (n + 1))
    (LinearRecurrence.lucasU_one p q) ?_ (fun n ↦ LinearRecurrence.lucasU_add_two p q (n + 1))
  rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, LinearRecurrence.lucasU_add_two,
    LinearRecurrence.lucasU_one, LinearRecurrence.lucasU_zero]
  ring

/-- Master bridge expressing the `s`-fold self-convolution of `LinearRecurrence.lucasU p (-1)` via
the scaled `s`-th derivative of Chebyshev polynomials of the second kind. -/
theorem convolveSeq_lucasU_neg_one (p : ℂ) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    convolveSeq (LinearRecurrence.lucasU p (-1)) s N =
      (-Complex.I) ^ (N - 1) * chebyshevUDerivScaled N s (Complex.I * p / 2) := by
  set Q : PowerSeries ℂ :=
    1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C (-1 : ℂ) * PowerSeries.X ^ 2
  have hL : Q ^ (s + 1) *
      PowerSeries.mk (fun n ↦ convolveSeq (LinearRecurrence.lucasU p (-1)) s (n + 1)) = 1 := by
    rw [convolveSeq_powerSeries, ← mul_pow, lucasU_powerSeries_mul, one_pow]
  have hres := congrArg (PowerSeries.rescale (-Complex.I))
    (chebyshevUDerivScaled_powerSeries_mul s (Complex.I * p / 2))
  have hQres :
      PowerSeries.rescale (-Complex.I)
          (1 - PowerSeries.C (2 * (Complex.I * p / 2)) * PowerSeries.X + PowerSeries.X ^ 2) =
        Q := by
    rw [map_add, map_sub, map_one, map_mul, map_pow, PowerSeries.rescale_C, PowerSeries.rescale_X,
      mul_pow, ← mul_assoc, ← map_mul, ← map_pow,
      show 2 * (Complex.I * p / 2) * (-Complex.I) = p by linear_combination -(p * Complex.I_sq),
      show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq]]
  rw [map_mul, map_pow, map_one, hQres, PowerSeries.rescale_mk] at hres
  have hcoeff := congrArg (PowerSeries.coeff (N - 1)) (powerSeries_eq_of_mul_eq_one hL hres)
  simp only [PowerSeries.coeff_mk] at hcoeff
  rwa [Nat.sub_add_cancel hN] at hcoeff

/-- Master bridge expressing the `s`-fold self-convolution of `LinearRecurrence.lucasU p 1` via
the scaled `s`-th derivative of Chebyshev polynomials of the second kind. -/
theorem convolveSeq_lucasU_one (p : ℂ) (s : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    convolveSeq (LinearRecurrence.lucasU p 1) s N = chebyshevUDerivScaled N s (p / 2) := by
  set Q : PowerSeries ℂ := 1 - PowerSeries.C p * PowerSeries.X + PowerSeries.X ^ 2
  have hL : Q ^ (s + 1) *
      PowerSeries.mk (fun n ↦ convolveSeq (LinearRecurrence.lucasU p 1) s (n + 1)) = 1 := by
    rw [convolveSeq_powerSeries, ← mul_pow]
    have h := lucasU_powerSeries_mul p (1 : ℂ)
    simp only [map_one, one_mul] at h
    rw [h, one_pow]
  have hC : Q ^ (s + 1) *
      PowerSeries.mk (fun j ↦ chebyshevUDerivScaled (j + 1) s (p / 2)) = 1 := by
    simpa [Q, show 2 * (p / 2) = p by ring] using chebyshevUDerivScaled_powerSeries_mul s (p / 2)
  have hcoeff := congrArg (PowerSeries.coeff (N - 1)) (powerSeries_eq_of_mul_eq_one hL hC)
  simp only [PowerSeries.coeff_mk] at hcoeff
  rwa [Nat.sub_add_cancel hN] at hcoeff

/-! ### `k`-section Fibonacci recurrence and Lucas representation -/

/-- The `k`-section Fibonacci sequence `Φ_{N,k} = F_{N k} / F_k` coincides with the Lucas sequence
`LinearRecurrence.lucasU (Nat.lucas k : ℤ) ((-1)^k) N` for all `k ≥ 1`. -/
theorem fibSection_eq_lucasU {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (fibSection k N : ℤ) = LinearRecurrence.lucasU (Nat.lucas k : ℤ) ((-1 : ℤ) ^ k) N := by
  suffices hR : ((fibSection k N : ℤ) : ℝ) =
      ((LinearRecurrence.lucasU (Nat.lucas k : ℤ) ((-1 : ℤ) ^ k) N : ℤ) : ℝ) by exact_mod_cast hR
  set α : ℝ := (1 + Real.sqrt 5) / 2
  set β : ℝ := (1 - Real.sqrt 5) / 2
  have hadd : α + β = 1 := by simp only [α, β]; ring
  have hmul : α * β = -1 := by
    simp only [α, β]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hL : (Nat.lucas k : ℝ) = α ^ k + β ^ k := by
    rw [lucas_eq_lucasV ℝ k, ← hmul, ← hadd, LinearRecurrence.lucasV_eq_add_pow]
  have hq : (((-1 : ℤ) ^ k : ℤ) : ℝ) = α ^ k * β ^ k := by rw [← mul_pow, hmul]; push_cast; rfl
  have hFk : (α - β) * (Nat.fib k : ℝ) = α ^ k - β ^ k := by
    rw [← LinearRecurrence.lucasU_one_neg_one_eq_fib (R := ℝ), ← hmul, ← hadd]
    exact LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β k
  have hFNk : (α - β) * (Nat.fib (N * k) : ℝ) = (α ^ k) ^ N - (β ^ k) ^ N := by
    rw [← LinearRecurrence.lucasU_one_neg_one_eq_fib (R := ℝ), ← hmul, ← hadd,
      LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β (N * k), ← pow_mul, ← pow_mul, mul_comm k N]
  have hdiv : (Nat.fib k : ℝ) * (fibSection k N : ℝ) = (Nat.fib (N * k) : ℝ) := by
    exact_mod_cast fib_mul_fibSection k N
  have hmap := map_lucasU (Int.castRingHom ℝ) (Nat.lucas k : ℤ) ((-1 : ℤ) ^ k) N
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
  rw [hmap, hL, hq]
  have hkey : ((α - β) * (Nat.fib k : ℝ)) * (fibSection k N : ℝ) =
      ((α - β) * (Nat.fib k : ℝ)) *
        LinearRecurrence.lucasU (α ^ k + β ^ k) (α ^ k * β ^ k) N := by
    rw [mul_assoc, hdiv, hFNk, ← LinearRecurrence.sub_mul_lucasU_eq_sub_pow (α ^ k) (β ^ k) N, hFk]
  have hfac_ne : (α - β) * (Nat.fib k : ℝ) ≠ 0 := by
    rw [show α - β = Real.sqrt 5 by simp only [α, β]; ring]
    exact mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.fib_pos.mpr (by omega))))
  simpa using mul_left_cancel₀ hfac_ne hkey

/-- Second-order linear recurrence for the `k`-section Fibonacci sequence:
`Φ_{N + 2, k} = L_k Φ_{N + 1, k} - (-1)^k Φ_{N, k}`. -/
theorem fibSection_add_two {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (fibSection k (N + 2) : ℤ) =
      (Nat.lucas k : ℤ) * (fibSection k (N + 1) : ℤ) - (-1 : ℤ) ^ k * (fibSection k N : ℤ) := by
  simp only [fibSection_eq_lucasU hk, LinearRecurrence.lucasU_add_two]

/-! ### Chebyshev derivative representations of classical and convolved sequences -/

private lemma convolvedFib_cast_eq {R : Type*} [CommRing R] (s N : ℕ) :
    (convolvedFib s N : R) = convolveSeq (LinearRecurrence.lucasU (1 : R) (-1)) s N := by
  rw [convolvedFib_def]
  have hm := map_convolveSeq (Nat.castRingHom R) Nat.fib s N
  simp only [Nat.coe_castRingHom] at hm
  rw [hm]
  congr 1; funext n; exact (LinearRecurrence.lucasU_one_neg_one_eq_fib n).symm

private lemma convolvedPell_cast_eq {R : Type*} [CommRing R] (s N : ℕ) :
    (convolvedPell s N : R) = convolveSeq (LinearRecurrence.lucasU (2 : R) (-1)) s N := by
  rw [convolvedPell_def]
  have hm := map_convolveSeq (Int.castRingHom R) pellNum s N
  simp only [Int.coe_castRingHom] at hm
  rw [hm]
  congr 1; funext n; rw [pellNum_def]
  simpa using map_lucasU (Int.castRingHom R) (2 : ℤ) (-1) n

private lemma convolvedFibSection_cast_eq {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (s N : ℕ) :
    (convolvedFibSection k s N : R) =
      convolveSeq (LinearRecurrence.lucasU (Nat.lucas k : R) ((-1 : R) ^ k)) s N := by
  rw [convolvedFibSection_def]
  have hm := map_convolveSeq (Nat.castRingHom R) (fibSection k) s N
  simp only [Nat.coe_castRingHom] at hm
  rw [hm]
  congr 1; funext n
  have hZ := congrArg (Int.castRingHom R) (fibSection_eq_lucasU hk n)
  rw [map_lucasU] at hZ; simpa using hZ

/-- Convolved Fibonacci numbers expressed via scaled derivatives of Chebyshev polynomials of the
second kind. -/
theorem convolvedFib_eq_chebyshevUDerivScaled {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    (convolvedFib s N : ℂ) =
      (-Complex.I) ^ (N - 1) * chebyshevUDerivScaled N s (Complex.I / 2) := by
  rw [convolvedFib_cast_eq, convolveSeq_lucasU_neg_one 1 s hN, mul_one]

/-- Fibonacci numbers expressed via Chebyshev polynomials of the second kind. -/
theorem fib_eq_chebyshevU {N : ℕ} (hN : 1 ≤ N) :
    (Nat.fib N : ℂ) =
      (-Complex.I) ^ (N - 1) * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (Complex.I / 2) := by
  simpa [convolvedFib_zero, chebyshevUDerivScaled_zero] using
    convolvedFib_eq_chebyshevUDerivScaled hN 0

/-- Convolved `k`-section Fibonacci numbers for odd `k` expressed via scaled derivatives of
Chebyshev polynomials of the second kind. -/
theorem convolvedFibSection_eq_chebyshevUDerivScaled_odd {k N : ℕ} (hk : Odd k) (hN : 1 ≤ N)
    (s : ℕ) :
    (convolvedFibSection k s N : ℂ) =
      (-Complex.I) ^ (N - 1) * chebyshevUDerivScaled N s (Complex.I / 2 * (Nat.lucas k : ℂ)) := by
  have hk1 : 1 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  rw [convolvedFibSection_cast_eq hk1, hk.neg_one_pow,
    convolveSeq_lucasU_neg_one (Nat.lucas k : ℂ) s hN]
  congr 2; ring

/-- Convolved `k`-section Fibonacci numbers for even `k ≥ 1` expressed via scaled derivatives of
Chebyshev polynomials of the second kind. -/
theorem convolvedFibSection_eq_chebyshevUDerivScaled_even {k N : ℕ} (hk : Even k) (hk1 : 1 ≤ k)
    (hN : 1 ≤ N) (s : ℕ) :
    (convolvedFibSection k s N : ℂ) =
      chebyshevUDerivScaled N s ((1 / 2 : ℂ) * (Nat.lucas k : ℂ)) := by
  rw [convolvedFibSection_cast_eq hk1, hk.neg_one_pow,
    convolveSeq_lucasU_one (Nat.lucas k : ℂ) s hN]
  congr 1; ring

/-- `k`-section Fibonacci numbers for odd `k` expressed via Chebyshev polynomials of the second
kind. -/
theorem fibSection_eq_chebyshevU_odd {k N : ℕ} (hk : Odd k) (hN : 1 ≤ N) :
    (fibSection k N : ℂ) =
      (-Complex.I) ^ (N - 1) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (Complex.I / 2 * (Nat.lucas k : ℂ)) := by
  simpa [convolvedFibSection_zero, chebyshevUDerivScaled_zero] using
    convolvedFibSection_eq_chebyshevUDerivScaled_odd hk hN 0

/-- `k`-section Fibonacci numbers for even `k ≥ 1` expressed via Chebyshev polynomials of the
second kind. -/
theorem fibSection_eq_chebyshevU_even {k N : ℕ} (hk : Even k) (hk1 : 1 ≤ k) (hN : 1 ≤ N) :
    (fibSection k N : ℂ) =
      (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval ((1 / 2 : ℂ) * (Nat.lucas k : ℂ)) := by
  simpa [convolvedFibSection_zero, chebyshevUDerivScaled_zero] using
    convolvedFibSection_eq_chebyshevUDerivScaled_even hk hk1 hN 0

/-- Explicit binomial expansion of the `k`-section Fibonacci numbers in terms of Lucas numbers. -/
theorem fibSection_eq_sum {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (fibSection k N : ℤ) =
      ∑ j ∈ Finset.range ((N - 1) / 2 + 1),
        (-1 : ℤ) ^ ((k - 1) * j) * ((N - 1 - j).choose j : ℤ) *
          (Nat.lucas k : ℤ) ^ (N - 1 - 2 * j) := by
  suffices hC : ((fibSection k N : ℤ) : ℂ) =
      ((∑ j ∈ Finset.range ((N - 1) / 2 + 1),
        (-1 : ℤ) ^ ((k - 1) * j) * ((N - 1 - j).choose j : ℤ) *
          (Nat.lucas k : ℤ) ^ (N - 1 - 2 * j) : ℤ) : ℂ) by exact_mod_cast hC
  have hint : ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) := by omega
  rcases Nat.even_or_odd k with heven | hodd
  · rw [Int.cast_natCast, fibSection_eq_chebyshevU_even heven hk hN, hint,
      chebyshevU_eq_sum ℂ (N - 1)]
    change (Polynomial.evalRingHom _) _ = _
    rw [map_sum]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    have hodd' : Odd (k - 1) := by obtain ⟨m, rfl⟩ := heven; exact ⟨m - 1, by omega⟩
    rw [show (2 : ℂ) * ((1 / 2 : ℂ) * (Nat.lucas k : ℂ)) = (Nat.lucas k : ℂ) by ring,
      pow_mul, hodd'.neg_one_pow]
  · rw [Int.cast_natCast, fibSection_eq_chebyshevU_odd hodd hN, hint, chebyshevU_eq_sum ℂ (N - 1)]
    change (-Complex.I) ^ (N - 1) * (Polynomial.evalRingHom _) _ = _
    rw [map_sum, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : 2 * j ≤ N - 1 := by have := Finset.mem_range.mp hj; omega
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    have heven' : Even (k - 1) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m, by omega⟩
    have hpow : (-Complex.I) ^ (N - 1) * (-1 : ℂ) ^ j * Complex.I ^ (N - 1 - 2 * j) = 1 := by
      rw [show (-Complex.I) ^ (N - 1) = (-Complex.I) ^ (N - 1 - 2 * j) * (-Complex.I) ^ (2 * j) by
          rw [← pow_add, show N - 1 - 2 * j + 2 * j = N - 1 by omega]]
      calc (-Complex.I) ^ (N - 1 - 2 * j) * (-Complex.I) ^ (2 * j) *
            (-1 : ℂ) ^ j * Complex.I ^ (N - 1 - 2 * j)
          = ((-Complex.I) * Complex.I) ^ (N - 1 - 2 * j) *
              (((-Complex.I) ^ 2) * (-1 : ℂ)) ^ j := by rw [mul_pow, pow_mul, mul_pow]; ring
        _ = 1 := by
            rw [show (-Complex.I) * Complex.I = 1 by linear_combination -Complex.I_sq,
              show (-Complex.I) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
            norm_num
    rw [show (2 : ℂ) * (Complex.I / 2 * (Nat.lucas k : ℂ)) = Complex.I * (Nat.lucas k : ℂ) by ring,
      mul_pow, pow_mul, heven'.neg_one_pow, one_pow]
    linear_combination ((N - 1 - j).choose j : ℂ) * (Nat.lucas k : ℂ) ^ (N - 1 - 2 * j) * hpow

/-- Convolved Pell numbers expressed via scaled derivatives of Chebyshev polynomials of the second
kind. -/
theorem convolvedPell_eq_chebyshevUDerivScaled {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    (convolvedPell s N : ℂ) = (-Complex.I) ^ (N - 1) * chebyshevUDerivScaled N s Complex.I := by
  rw [convolvedPell_cast_eq, convolveSeq_lucasU_neg_one 2 s hN]; congr 2; ring

/-- Pell numbers expressed via Chebyshev polynomials of the second kind. -/
theorem pellNum_eq_chebyshevU {N : ℕ} (hN : 1 ≤ N) :
    (pellNum N : ℂ) =
      (-Complex.I) ^ (N - 1) * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval Complex.I := by
  simpa [convolvedPell_zero, chebyshevUDerivScaled_zero] using
    convolvedPell_eq_chebyshevUDerivScaled hN 0

private lemma two_cpow_div_two_eq_sqrt_pow (m : ℕ) :
    (2 : ℂ) ^ ((m : ℂ) / 2) = (Real.sqrt 2 : ℂ) ^ m := by
  have hhalf : (2 : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (((m + 1 : ℕ) : ℂ) / 2) = (m : ℂ) / 2 + (1 : ℂ) / 2 by push_cast; ring,
      Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), ih, hhalf, pow_succ]

/-- Jacobsthal numbers expressed via Chebyshev polynomials of the second kind. -/
theorem jacobsthalNum_eq_chebyshevU {N : ℕ} (hN : 1 ≤ N) :
    (jacobsthalNum N : ℂ) =
      (-Complex.I) ^ (N - 1) * (2 : ℂ) ^ (((N : ℂ) - 1) / 2) *
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval (Complex.I / (2 * (Real.sqrt 2 : ℂ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show m + 1 - 1 = m by omega,
    show (((m + 1 : ℕ) : ℂ) - 1) / 2 = (m : ℂ) / 2 by push_cast; ring,
    show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, two_cpow_div_two_eq_sqrt_pow]
  set t : ℂ := Complex.I / (2 * (Real.sqrt 2 : ℂ))
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  clear hN
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, jacobsthalNum_two]
    simp only [Int.cast_one, pow_one, Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, t]
    field_simp [hsqrt_ne]; linear_combination Complex.I_sq
  | more m ih0 ih1 =>
    have hrecJ : (jacobsthalNum (m + 2 + 1) : ℂ) =
        (jacobsthalNum (m + 1 + 1) : ℂ) + 2 * (jacobsthalNum (m + 1) : ℂ) := by
      exact_mod_cast (by simpa [Nat.add_assoc] using jacobsthalNum_add_two (m + 1) :
        jacobsthalNum (m + 2 + 1) = jacobsthalNum (m + 1 + 1) + 2 * jacobsthalNum (m + 1))
    have hrecU :
        (Polynomial.Chebyshev.U ℂ ((m + 2 : ℕ) : ℤ)).eval t =
          2 * t * (Polynomial.Chebyshev.U ℂ ((m + 1 : ℕ) : ℤ)).eval t -
            (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval t := by
      push_cast
      simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have h1 : (-Complex.I) * (Real.sqrt 2 : ℂ) * (2 * t) = 1 := by
      simp only [t]; field_simp [hsqrt_ne]; linear_combination -Complex.I_sq
    have h2 : ((-Complex.I) * (Real.sqrt 2 : ℂ)) ^ 2 = -2 := by
      rw [mul_pow, neg_sq, Complex.I_sq, hsq2]; ring
    rw [hrecJ, ih0, ih1, hrecU]
    simp only [pow_succ]
    linear_combination
      -((-Complex.I) ^ (m + 1) * (Real.sqrt 2 : ℂ) ^ (m + 1) *
          (Polynomial.Chebyshev.U ℂ ((m + 1 : ℕ) : ℤ)).eval t * h1) +
        ((-Complex.I) ^ m * (Real.sqrt 2 : ℂ) ^ m *
          (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval t * h2)

/-! ### Small-index closed-form formulas for convolved sequences -/

private lemma lucasU_two {R : Type*} [CommRing R] (p q : R) :
    LinearRecurrence.lucasU p q 2 = p := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, LinearRecurrence.lucasU_add_two]; simp

private lemma lucasU_three {R : Type*} [CommRing R] (p q : R) :
    LinearRecurrence.lucasU p q 3 = p ^ 2 - q := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, LinearRecurrence.lucasU_add_two, lucasU_two,
    LinearRecurrence.lucasU_one]; ring

private lemma lucasU_four {R : Type*} [CommRing R] (p q : R) :
    LinearRecurrence.lucasU p q 4 = p ^ 3 - 2 * p * q := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, LinearRecurrence.lucasU_add_two, lucasU_three, lucasU_two]
  ring

private lemma lucasU_five {R : Type*} [CommRing R] (p q : R) :
    LinearRecurrence.lucasU p q 5 = p ^ 4 - 3 * p ^ 2 * q + q ^ 2 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, LinearRecurrence.lucasU_add_two, lucasU_four, lucasU_three]
  ring

private lemma convolveSeq_lucasU_two {R : Type*} [CommRing R] (p q : R) (s : ℕ) :
    convolveSeq (LinearRecurrence.lucasU p q) s 2 = ((s : R) + 1) * p := by
  induction s with
  | zero => rw [convolveSeq_zero, lucasU_two]; simp
  | succ s ih =>
    rw [convolveSeq_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, LinearRecurrence.lucasU_one, lucasU_two,
      convolveSeq_one (LinearRecurrence.lucasU_one p q), ih]
    push_cast; ring

private lemma two_mul_convolveSeq_lucasU_three {R : Type*} [CommRing R] (p q : R) (s : ℕ) :
    2 * convolveSeq (LinearRecurrence.lucasU p q) s 3 =
      ((s : R) + 1) * ((s : R) + 2) * p ^ 2 - 2 * ((s : R) + 1) * q := by
  induction s with
  | zero => rw [convolveSeq_zero, lucasU_three]; simp; ring
  | succ s ih =>
    rw [convolveSeq_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, LinearRecurrence.lucasU_one, lucasU_two,
      lucasU_three, convolveSeq_one (LinearRecurrence.lucasU_one p q), convolveSeq_lucasU_two]
    push_cast; linear_combination ih

private lemma six_mul_convolveSeq_lucasU_four {R : Type*} [CommRing R] (p q : R) (s : ℕ) :
    6 * convolveSeq (LinearRecurrence.lucasU p q) s 4 =
      ((s : R) + 1) * ((s : R) + 2) * ((s : R) + 3) * p ^ 3 -
        6 * ((s : R) + 1) * ((s : R) + 2) * p * q := by
  induction s with
  | zero => rw [convolveSeq_zero, lucasU_four]; simp; ring
  | succ s ih =>
    rw [convolveSeq_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, LinearRecurrence.lucasU_one, lucasU_two,
      lucasU_three, lucasU_four, convolveSeq_one (LinearRecurrence.lucasU_one p q),
      convolveSeq_lucasU_two]
    push_cast; linear_combination ih + 3 * p * two_mul_convolveSeq_lucasU_three p q s

private lemma twentyFour_mul_convolveSeq_lucasU_five {R : Type*} [CommRing R] (p q : R) (s : ℕ) :
    24 * convolveSeq (LinearRecurrence.lucasU p q) s 5 =
      ((s : R) + 1) * ((s : R) + 2) * ((s : R) + 3) * ((s : R) + 4) * p ^ 4 -
        12 * ((s : R) + 1) * ((s : R) + 2) * ((s : R) + 3) * p ^ 2 * q +
          12 * ((s : R) + 1) * ((s : R) + 2) * q ^ 2 := by
  induction s with
  | zero => rw [convolveSeq_zero, lucasU_five]; simp; ring
  | succ s ih =>
    rw [convolveSeq_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, LinearRecurrence.lucasU_one, lucasU_two,
      lucasU_three, lucasU_four, lucasU_five, convolveSeq_one (LinearRecurrence.lucasU_one p q),
      convolveSeq_lucasU_two]
    push_cast
    linear_combination ih + 4 * p * six_mul_convolveSeq_lucasU_four p q s +
      12 * (p ^ 2 - q) * two_mul_convolveSeq_lucasU_three p q s

/-- Closed form for the convolved Fibonacci numbers at `N = 2`. -/
theorem convolvedFib_two (s : ℕ) : convolvedFib s 2 = s + 1 := by
  exact_mod_cast (by rw [convolvedFib_cast_eq (R := ℤ), convolveSeq_lucasU_two]; ring :
    (convolvedFib s 2 : ℤ) = (s : ℤ) + 1)

/-- Closed form for the convolved Fibonacci numbers at `N = 3`. -/
theorem convolvedFib_three (s : ℕ) :
    (convolvedFib s 3 : ℚ) = (1 / 2 : ℚ) * (s + 1) * (s + 4) := by
  rw [convolvedFib_cast_eq (R := ℚ)]
  linarith [two_mul_convolveSeq_lucasU_three (1 : ℚ) (-1) s]

/-- Closed form for the convolved Fibonacci numbers at `N = 4`. -/
theorem convolvedFib_four (s : ℕ) :
    (convolvedFib s 4 : ℚ) = (1 / 6 : ℚ) * (s + 1) * (s + 2) * (s + 9) := by
  rw [convolvedFib_cast_eq (R := ℚ)]
  linarith [six_mul_convolveSeq_lucasU_four (1 : ℚ) (-1) s]

/-- Closed form for the convolved Fibonacci numbers at `N = 5`. -/
theorem convolvedFib_five (s : ℕ) :
    (convolvedFib s 5 : ℚ) = (1 / 24 : ℚ) * (s + 1) * (s + 2) * (s + 4) * (s + 15) := by
  rw [convolvedFib_cast_eq (R := ℚ)]
  linarith [twentyFour_mul_convolveSeq_lucasU_five (1 : ℚ) (-1) s]

/-- Closed form for the convolved Pell numbers at `N = 2`. -/
theorem convolvedPell_two (s : ℕ) : convolvedPell s 2 = 2 * ((s : ℤ) + 1) := by
  rw [show convolvedPell s 2 = convolveSeq (LinearRecurrence.lucasU (2 : ℤ) (-1)) s 2 by
      simpa using convolvedPell_cast_eq (R := ℤ) s 2, convolveSeq_lucasU_two]; ring

/-- Closed form for the convolved Pell numbers at `N = 3`. -/
theorem convolvedPell_three (s : ℕ) : convolvedPell s 3 = ((s : ℤ) + 1) * (2 * (s : ℤ) + 5) := by
  rw [show convolvedPell s 3 = convolveSeq (LinearRecurrence.lucasU (2 : ℤ) (-1)) s 3 by
      simpa using convolvedPell_cast_eq (R := ℤ) s 3]
  linarith [two_mul_convolveSeq_lucasU_three (2 : ℤ) (-1) s]

/-- Closed form for the convolved Pell numbers at `N = 4`. -/
theorem convolvedPell_four (s : ℕ) :
    (convolvedPell s 4 : ℚ) = (2 / 3 : ℚ) * (s + 1) * (s + 2) * (2 * s + 9) := by
  rw [convolvedPell_cast_eq (R := ℚ)]
  linarith [six_mul_convolveSeq_lucasU_four (2 : ℚ) (-1) s]

/-- Closed form for the convolved Pell numbers at `N = 5`. -/
theorem convolvedPell_five (s : ℕ) :
    (convolvedPell s 5 : ℚ) =
      (1 / 6 : ℚ) * (s + 1) * (s + 2) * (4 * (s : ℚ) ^ 2 + 40 * s + 87) := by
  rw [convolvedPell_cast_eq (R := ℚ)]
  linarith [twentyFour_mul_convolveSeq_lucasU_five (2 : ℚ) (-1) s]

/-- Closed form for the convolved `k`-section Fibonacci numbers at `N = 2`. -/
theorem convolvedFibSection_two {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    convolvedFibSection k s 2 = (s + 1) * Nat.lucas k := by
  have hZ : (convolvedFibSection k s 2 : ℤ) = ((s : ℤ) + 1) * (Nat.lucas k : ℤ) := by
    simpa using (convolvedFibSection_cast_eq (R := ℤ) hk s 2).trans (convolveSeq_lucasU_two _ _ s)
  exact_mod_cast hZ

/-- Closed form for the convolved `k`-section Fibonacci numbers at `N = 3`. -/
theorem convolvedFibSection_three {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection k s 3 : ℚ) =
      (1 / 2 : ℚ) * (s + 1) * (s + 2) * (Nat.lucas k : ℚ) ^ 2 -
        ((s : ℚ) + 1) * (-1 : ℚ) ^ k := by
  rw [convolvedFibSection_cast_eq (R := ℚ) hk]
  linarith [two_mul_convolveSeq_lucasU_three (Nat.lucas k : ℚ) ((-1 : ℚ) ^ k) s]

/-- Closed form for the convolved `k`-section Fibonacci numbers at `N = 4`. -/
theorem convolvedFibSection_four {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    (convolvedFibSection k s 4 : ℚ) =
      (1 / 6 : ℚ) * (s + 1) * (s + 2) * (s + 3) * (Nat.lucas k : ℚ) ^ 3 -
        ((s : ℚ) + 1) * ((s : ℚ) + 2) * (-1 : ℚ) ^ k * (Nat.lucas k : ℚ) := by
  rw [convolvedFibSection_cast_eq (R := ℚ) hk]
  linarith [six_mul_convolveSeq_lucasU_four (Nat.lucas k : ℚ) ((-1 : ℚ) ^ k) s]

/-! ### Laurent expansion, Vandermonde identity, and boundary values at `z = ±1` -/

/-- Laurent expansion of the scaled Chebyshev derivative evaluated at `(w + w⁻¹) / 2` for
`w ≠ 0`. -/
theorem chebyshevUDerivScaled_laurent {N : ℕ} (hN : 1 ≤ N) (s : ℕ) {w : ℂ} (hw : w ≠ 0) :
    chebyshevUDerivScaled N s ((w + w⁻¹) / 2) =
      w⁻¹ ^ (N - 1) *
        ∑ j ∈ Finset.range N,
          ((N + s - 1 - j).choose s : ℂ) * ((s + j).choose j : ℂ) * w ^ (2 * j) := by
  have hfactor :
      1 - PowerSeries.C (2 * ((w + w⁻¹) / 2)) * PowerSeries.X + PowerSeries.X ^ 2 =
        (1 - PowerSeries.C w * PowerSeries.X) * (1 - PowerSeries.C w⁻¹ * PowerSeries.X) := by
    have hww : PowerSeries.C w * PowerSeries.C w⁻¹ = (1 : PowerSeries ℂ) := by
      rw [← map_mul, mul_inv_cancel₀ hw, map_one]
    rw [show 2 * ((w + w⁻¹) / 2) = w + w⁻¹ by ring, map_add]
    linear_combination -(hww * PowerSeries.X ^ 2)
  have hres : ∀ a : ℂ,
      (1 - PowerSeries.C a * PowerSeries.X) ^ (s + 1) *
        PowerSeries.mk (fun n ↦ a ^ n * ((s + n).choose s : ℂ)) = 1 := fun a ↦ by
    have h := congrArg (PowerSeries.rescale a)
      (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := ℂ) (d := s))
    rwa [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_mk,
      mul_comm] at h
  have hprod :
      (1 - PowerSeries.C (2 * ((w + w⁻¹) / 2)) * PowerSeries.X + PowerSeries.X ^ 2) ^ (s + 1) *
        (PowerSeries.mk (fun n ↦ w ^ n * ((s + n).choose s : ℂ)) *
          PowerSeries.mk (fun n ↦ w⁻¹ ^ n * ((s + n).choose s : ℂ))) = 1 := by
    calc _ = ((1 - PowerSeries.C w * PowerSeries.X) ^ (s + 1) *
            PowerSeries.mk (fun n ↦ w ^ n * ((s + n).choose s : ℂ))) *
          ((1 - PowerSeries.C w⁻¹ * PowerSeries.X) ^ (s + 1) *
            PowerSeries.mk (fun n ↦ w⁻¹ ^ n * ((s + n).choose s : ℂ))) := by
          rw [hfactor, mul_pow]; ring
      _ = 1 := by rw [hres w, hres w⁻¹, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff (N - 1))
    (powerSeries_eq_of_mul_eq_one (chebyshevUDerivScaled_powerSeries_mul s ((w + w⁻¹) / 2)) hprod)
  rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hN, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (PowerSeries.mk fun n ↦ w ^ n * ((s + n).choose s : ℂ)) *
        PowerSeries.coeff j (PowerSeries.mk fun n ↦ w⁻¹ ^ n * ((s + n).choose s : ℂ))),
    show (N - 1).succ = N by omega] at hcoeff
  rw [hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < N := Finset.mem_range.mp hj
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← Nat.choose_symm (Nat.le_add_right s j), Nat.add_sub_cancel_left,
    show s + (N - 1 - j) = N + s - 1 - j by omega]
  have hpow : w ^ j * w⁻¹ ^ (N - 1 - j) = w⁻¹ ^ (N - 1) * w ^ (2 * j) := by
    rw [show w⁻¹ ^ (N - 1) = w⁻¹ ^ (N - 1 - j) * w⁻¹ ^ j by
        rw [← pow_add, show N - 1 - j + j = N - 1 by omega],
      two_mul, pow_add]
    linear_combination -(w⁻¹ ^ (N - 1 - j) * w ^ j *
      (by rw [← mul_pow, inv_mul_cancel₀ hw, one_pow] : w⁻¹ ^ j * w ^ j = 1))
  linear_combination ((N + s - 1 - j).choose s : ℂ) * ((s + j).choose j : ℂ) * hpow

/-- Shifted Vandermonde binomial identity
`∑_{j = 0}^{N - 1} C(N + s - 1 - j, N - 1 - j) * C(s + j, j) = C(N + 2s, N - 1)`. -/
theorem sum_choose_vandermonde_shifted {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    ∑ j ∈ Finset.range N, (N + s - 1 - j).choose (N - 1 - j) * (s + j).choose j =
      (N + 2 * s).choose (N - 1) := by
  have hv := Nat.sum_antidiagonal_choose_add_mul_choose_add s s (N - 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (s + i).choose s * (s + j).choose s),
    show (N - 1).succ = N by omega] at hv
  have hrhs : (s + s + 1 + (N - 1)).choose (s + s + 1) = (N + 2 * s).choose (N - 1) := by
    rw [show s + s + 1 + (N - 1) = N + 2 * s by omega,
      ← Nat.choose_symm (by omega : s + s + 1 ≤ N + 2 * s),
      show N + 2 * s - (s + s + 1) = N - 1 by omega]
  rw [← hrhs, ← hv]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < N := Finset.mem_range.mp hj
  rw [mul_comm, ← Nat.choose_symm (Nat.le_add_right s j), Nat.add_sub_cancel_left,
    show s + (N - 1 - j) = N + s - 1 - j by omega,
    ← Nat.choose_symm (by omega : s ≤ N + s - 1 - j),
    show N + s - 1 - j - s = N - 1 - j by omega]

/-- Boundary evaluation of the scaled Chebyshev derivative at `z = 1`. -/
theorem chebyshevUDerivScaled_one {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    chebyshevUDerivScaled N s 1 = ((N + 2 * s).choose (N - 1) : ℂ) := by
  have h := chebyshevUDerivScaled_laurent hN s (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [show ((1 : ℂ) + (1 : ℂ)⁻¹) / 2 = 1 by norm_num, inv_one, one_pow, one_mul] at h
  rw [h, ← sum_choose_vandermonde_shifted hN s, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < N := Finset.mem_range.mp hj
  rw [one_pow, mul_one, Nat.cast_mul, ← Nat.choose_symm (by omega : s ≤ N + s - 1 - j),
    show N + s - 1 - j - s = N - 1 - j by omega]

/-- Parity symmetry of the scaled Chebyshev derivative under sign reversal `z ↦ -z`. -/
theorem chebyshevUDerivScaled_neg {N : ℕ} (hN : 1 ≤ N) (s : ℕ) (z : ℂ) :
    chebyshevUDerivScaled N s (-z) = (-1 : ℂ) ^ (N - 1) * chebyshevUDerivScaled N s z := by
  rw [chebyshevUDerivScaled_eq_sum_coeffA hN s (-z), chebyshevUDerivScaled_eq_sum_coeffA hN s z,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : 2 * j ≤ N - 1 := by have := Finset.mem_range.mp hj; omega
  have hsign : (-1 : ℂ) ^ (N - 1 - 2 * j) = (-1 : ℂ) ^ (N - 1) := by
    rw [show (-1 : ℂ) ^ (N - 1) = (-1 : ℂ) ^ (N - 1 - 2 * j + 2 * j) by congr 1; omega,
      pow_add, pow_mul]
    norm_num
  rw [show -z = (-1 : ℂ) * z by ring, mul_pow, hsign]; ring

/-- Boundary evaluation of the scaled Chebyshev derivative at `z = -1`. -/
theorem chebyshevUDerivScaled_neg_one {N : ℕ} (hN : 1 ≤ N) (s : ℕ) :
    chebyshevUDerivScaled N s (-1) = (-1 : ℂ) ^ (N - 1) * ((N + 2 * s).choose (N - 1) : ℂ) := by
  rw [chebyshevUDerivScaled_neg hN s 1, chebyshevUDerivScaled_one hN s]

end Papers.arxiv_2605_03200
