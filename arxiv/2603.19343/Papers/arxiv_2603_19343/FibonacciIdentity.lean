module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Quadratic Reduction
   and Classical Multiple-Index Fibonacci-Lucas Identities", arXiv:2603.19343 (v2),
   https://arxiv.org/abs/2603.19343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotMatrix
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2603_19343.MatrixAndChebyshev

/-!
# Matrix Derivation of Multiple-Index Fibonacci and Chebyshev Identities

This module formalizes Section 5 (`eq:fibonacci-matrix`) and Section 5.1 ("Fibonacci numbers":
`eq:Fcompact`, `eq:Fexpanded`, `eq:Fchebyshev`) together with the parity-restriction verification
from the Revision note of Marco Mantovanelli's paper *Quadratic Reduction and Classical
Multiple-Index Fibonacci--Lucas Identities* (`arXiv:2603.19343v2`).

## Main declarations

1. `Papers.«arxiv-2603.19343».fibonacciMatrix_pow_succ`,
   `Papers.«arxiv-2603.19343».fibonacciMatrix_pow_of_one_le`,
   `Papers.«arxiv-2603.19343».fibonacciMatrix_pow_zero_one`,
   `Papers.«arxiv-2603.19343».trace_fibonacciMatrix_pow`, and
   `Papers.«arxiv-2603.19343».det_fibonacciMatrix_pow`:
   Section 5 (`eq:fibonacci-matrix`), explicit matrix form of `Matrix.fibonacciMatrix ^ n`, its
   `(0, 1)` entry `Nat.fib n`, trace `Nat.lucas n`, and determinant `(-1) ^ n`.
2. `Papers.«arxiv-2603.19343».fib_mul_eq_fib_mul_lucasU` and
   `Papers.«arxiv-2603.19343».vorobtsov_fibonacci_identity`:
   Section 5.1 (`eq:Fcompact`, `eq:Fexpanded`), applying `matrix_fin_two_linearMap_pow` to the
   `(0, 1)`-coordinate linear functional `X ↦ X 0 1` on `M = Matrix.fibonacciMatrix ^ n` yields
   `F_{n * m} = F_n * P_m(L_n, (-1)^n)` and the Johnson--Mc Laughlin--Vorobtsov binomial
   expansion for `F_{n * m}` for all `n : ℕ` and `m ≥ 1`.
3. `Papers.«arxiv-2603.19343».intro_chebyshev_formula_counterexample`,
   `Papers.«arxiv-2603.19343».not_forall_fib_mul_eq_fib_mul_chebyshev_U`,
   `Papers.«arxiv-2603.19343».fib_mul_eq_fib_mul_chebyshev_U_of_even`,
   `Papers.«arxiv-2603.19343».fib_mul_eq_fib_mul_chebyshev_U_of_le_two`,
   `Papers.«arxiv-2603.19343».fib_mul_ne_fib_mul_chebyshev_U_of_odd`,
   `Papers.«arxiv-2603.19343».fib_mul_eq_complex_chebyshev_U`,
   `Papers.«arxiv-2603.19343».fib_mul_eq_complex_chebyshev_U_of_odd`, and
   `Papers.«arxiv-2603.19343».fib_mul_eq_complex_chebyshev_U_parity`:
   verification of the Revision note's parity analysis for the naive formula
   `F_{n * m} = F_n * U_{m - 1}(L_n / 2)` (it holds for even `n` or `m ∈ {1, 2}` over any field
   of characteristic not `2`, and fails over `ℚ` for every odd `n` and `m ≥ 3`, e.g., at
   `n = 1, m = 3`), together with the unified complex formula via `s = I ^ n` and the exact
   parity-dependent Chebyshev specialization `eq:Fchebyshev` of Section 5.1.

## Source correspondence

* `main.tex` (`arXiv:2603.19343v2`):
  * Revision note (lines 55–62):
    `intro_chebyshev_formula_counterexample`,
    `not_forall_fib_mul_eq_fib_mul_chebyshev_U`,
    `fib_mul_eq_fib_mul_chebyshev_U_of_even`,
    `fib_mul_eq_fib_mul_chebyshev_U_of_le_two`,
    `fib_mul_ne_fib_mul_chebyshev_U_of_odd`.
  * Section 5 (`eq:fibonacci-matrix`, lines 314–335):
    `fibonacciMatrix_pow_succ`, `fibonacciMatrix_pow_of_one_le`,
    `fibonacciMatrix_pow_zero_one`, `trace_fibonacciMatrix_pow`, `det_fibonacciMatrix_pow`.
  * Section 5.1 (`eq:Fcompact`, `eq:Fexpanded`, `eq:Fchebyshev`, lines 336–366):
    `fib_mul_eq_fib_mul_lucasU`, `vorobtsov_fibonacci_identity`,
    `fib_mul_eq_complex_chebyshev_U`, `fib_mul_eq_complex_chebyshev_U_of_odd`,
    `fib_mul_eq_complex_chebyshev_U_parity`.
-/

public section

namespace Papers.arxiv_2603_19343

open LinearRecurrence Finset

section FibonacciMatrix

/-- Explicit `(n + 1)`-st power of the integer Fibonacci matrix `Matrix.fibonacciMatrix`:
`A ^ (n + 1) = !![F_{n + 2}, F_{n + 1}; F_{n + 1}, F_n]`. -/
theorem fibonacciMatrix_pow_succ (n : ℕ) :
    Matrix.fibonacciMatrix ^ (n + 1) =
      Matrix.of ![![(Nat.fib (n + 2) : ℤ), (Nat.fib (n + 1) : ℤ)],
        ![(Nat.fib (n + 1) : ℤ), (Nat.fib n : ℤ)]] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.fibonacciMatrix_def, Nat.fib_add_two] <;> ring

/-- Centered power formula for `Matrix.fibonacciMatrix ^ n` when `n ≥ 1`:
`A ^ n = !![F_{n + 1}, F_n; F_n, F_{n - 1}]`. -/
theorem fibonacciMatrix_pow_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Matrix.fibonacciMatrix ^ n =
      Matrix.of ![![(Nat.fib (n + 1) : ℤ), (Nat.fib n : ℤ)],
        ![(Nat.fib n : ℤ), (Nat.fib (n - 1) : ℤ)]] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using fibonacciMatrix_pow_succ k

/-- For every `k : ℕ`, the `(0, 1)` entry (1-based `(1, 2)` entry) of `Matrix.fibonacciMatrix ^ k`
is `(Nat.fib k : ℤ)`. -/
theorem fibonacciMatrix_pow_zero_one (k : ℕ) :
    (Matrix.fibonacciMatrix ^ k) 0 1 = (Nat.fib k : ℤ) := by
  cases k with
  | zero => simp
  | succ n =>
    rw [fibonacciMatrix_pow_succ]
    rfl

/-- For every `n : ℕ`, the trace of `Matrix.fibonacciMatrix ^ n` equals the `n`-th Lucas number
`(Nat.lucas n : ℤ)`. -/
theorem trace_fibonacciMatrix_pow (n : ℕ) :
    (Matrix.fibonacciMatrix ^ n).trace = (Nat.lucas n : ℤ) := by
  cases n with
  | zero => simp [Nat.lucas_zero]
  | succ k =>
    rw [fibonacciMatrix_pow_succ, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hL : Nat.lucas (k + 1) = Nat.fib (k + 2) + Nat.fib k := by
      rw [Nat.lucas_succ_eq_fib_add_fib_add_two, add_comm]
    exact_mod_cast hL.symm

/-- For every `n : ℕ`, the determinant of `Matrix.fibonacciMatrix ^ n` is `(-1 : ℤ) ^ n`. -/
theorem det_fibonacciMatrix_pow (n : ℕ) :
    (Matrix.fibonacciMatrix ^ n).det = (-1 : ℤ) ^ n := by
  rw [Matrix.det_pow, Matrix.det_fibonacciMatrix]

end FibonacciMatrix

section VorobtsovIdentity

/-- Matrix-power intermediate identity (`eq:Fcompact`, `main.tex`, lines 338–344) for
Fibonacci numbers, derived by applying `matrix_fin_two_linearMap_pow` to the `(0, 1)`-entry
linear functional `X ↦ X 0 1`: for any `n : ℕ` and `m ≥ 1`,
`F_{n * m} = F_n * lucasU (L_n : ℤ) ((-1) ^ n) m`. -/
theorem fib_mul_eq_fib_mul_lucasU (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.fib (n * m) : ℤ) =
      (Nat.fib n : ℤ) * lucasU (Nat.lucas n : ℤ) ((-1 : ℤ) ^ n) m := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.fibonacciMatrix ^ n
  let lam : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ :=
    { toFun := fun X ↦ X 0 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hlin := matrix_fin_two_linearMap_pow M lam hm
  have hlhs : lam (M ^ m) = (Nat.fib (n * m) : ℤ) := by
    change (M ^ m) 0 1 = (Nat.fib (n * m) : ℤ)
    dsimp [M]
    rw [← pow_mul, fibonacciMatrix_pow_zero_one]
  have hM : lam M = (Nat.fib n : ℤ) := fibonacciMatrix_pow_zero_one n
  have hone : lam (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0
    decide
  rw [hlhs, hM, hone, mul_zero, sub_zero] at hlin
  dsimp [M] at hlin
  rw [trace_fibonacciMatrix_pow, det_fibonacciMatrix_pow, mul_comm (lucasU _ _ m)] at hlin
  exact hlin

/-- Multiple-index Fibonacci--Lucas identity (`eq:Fexpanded`, `main.tex`, lines 346–355;
Johnson 2003, Mc Laughlin 2004, Vorobtsov 2026) derived via `Matrix.fibonacciMatrix`:
for all `n : ℕ` and `m ≥ 1` (in particular for all integers `m, n ≥ 1`),
`F_{n * m} = F_n * ∑ i ∈ range ((m - 1) / 2 + 1), choose (m - 1 - i) i * L_n ^ ...`. -/
theorem vorobtsov_fibonacci_identity (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.fib (n * m) : ℤ) =
      (Nat.fib n : ℤ) *
        ∑ i ∈ range ((m - 1) / 2 + 1),
          ((m - 1 - i).choose i : ℤ) * (Nat.lucas n : ℤ) ^ (m - 1 - 2 * i) *
            (-1 : ℤ) ^ (i * (n + 1)) := by
  rw [fib_mul_eq_fib_mul_lucasU n hm, lucasU_eq_sum_of_one_le _ _ hm]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have hneg : -((-1 : ℤ) ^ n) = (-1 : ℤ) ^ (n + 1) := by
    rw [pow_succ']
    ring
  rw [hneg, ← pow_mul, mul_comm (n + 1) i]

end VorobtsovIdentity

section ChebyshevParityAnalysis

/-- Concrete verification on canonical carriers (`Nat.fib`, `Nat.lucas`,
`Polynomial.Chebyshev.U`) of the `n = 1`, `m = 3` counterexample noted in the Revision note
(`main.tex`, lines 55–62): without the odd-`n` parity factor,
`F_{n * m} = F_n * U_{m - 1}(L_n / 2)` yields `F_3 = 2 ≠ 0 = F_1 * U_2(L_1 / 2)`. -/
theorem intro_chebyshev_formula_counterexample :
    (Nat.fib (1 * 3) : ℚ) ≠
      (Nat.fib 1 : ℚ) *
        (Polynomial.Chebyshev.U ℚ ((3 : ℤ) - 1)).eval ((Nat.lucas 1 : ℚ) / 2) := by
  have hU : (3 : ℤ) - 1 = 2 := by norm_num
  rw [hU, Polynomial.Chebyshev.U_two]
  have hfib3 : Nat.fib (1 * 3) = 2 := by decide
  have hfib1 : Nat.fib 1 = 1 := by decide
  have hL1 : Nat.lucas 1 = 1 := Nat.lucas_one
  rw [hfib3, hfib1, hL1]
  norm_num

/-- Verification of the Revision note (`main.tex`, lines 55–62): the parity-unrestricted formula
`F_{n * m} = F_n * U_{m - 1}(L_n / 2)` does not hold universally for all `n, m ≥ 1`, motivating
the parity-dependent Chebyshev specialization `eq:Fchebyshev` in Section 5.1. -/
theorem not_forall_fib_mul_eq_fib_mul_chebyshev_U :
    ¬ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (Nat.fib (n * m) : ℚ) =
        (Nat.fib n : ℚ) *
          (Polynomial.Chebyshev.U ℚ ((m : ℤ) - 1)).eval ((Nat.lucas n : ℚ) / 2) := by
  intro h
  exact intro_chebyshev_formula_counterexample (h 1 3 (by decide) (by decide))

/-- Even-`n` branch of the Revision note (`main.tex`, lines 55–62) and Section 5.1
`eq:Fchebyshev` (`main.tex`, lines 359–366): over any field `K` with `2 ≠ (0 : K)`, if `Even n`
and `1 ≤ m`, then `F_{n * m} = F_n * U_{m - 1}(L_n / 2)`. -/
theorem fib_mul_eq_fib_mul_chebyshev_U_of_even {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {n m : ℕ} (hn : Even n) (hm : 1 ≤ m) :
    (Nat.fib (n * m) : K) =
      (Nat.fib n : K) *
        (Polynomial.Chebyshev.U K ((m : ℤ) - 1)).eval ((Nat.lucas n : K) / 2) := by
  have h := congr_arg (Int.castRingHom K) (fib_mul_eq_fib_mul_lucasU n hm)
  rw [map_mul, map_lucasU] at h
  simp only [eq_intCast, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  have hneg : (-1 : K) ^ n = 1 := hn.neg_one_pow
  rw [hneg] at h
  have hcheb := lucasU_eq_pow_mul_chebyshev_U h2 (t := (Nat.lucas n : K)) (d := (1 : K))
    (s := (1 : K)) one_ne_zero (one_pow 2) hm
  rw [h, hcheb]
  simp

/-- Small-exponent boundary case complementing the Revision note (`main.tex`, lines 55–62): for
`m ∈ {1, 2}`, the even-index formula `F_{n * m} = F_n * U_{m - 1}(L_n / 2)` holds for every
`n : ℕ` (even or odd) over any field `K` with `2 ≠ (0 : K)`. -/
theorem fib_mul_eq_fib_mul_chebyshev_U_of_le_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (n : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
    (Nat.fib (n * m) : K) =
      (Nat.fib n : K) *
        (Polynomial.Chebyshev.U K ((m : ℤ) - 1)).eval ((Nat.lucas n : K) / 2) := by
  interval_cases m
  · simp
  · rw [mul_comm n 2, Nat.fib_two_mul_eq_fib_mul_lucas, Nat.cast_mul]
    have hU : ((2 : ℕ) : ℤ) - 1 = 1 := by norm_num
    rw [hU, Polynomial.Chebyshev.U_one]
    simp [mul_div_cancel₀ _ h2]

private lemma lucasU_one_lt_lucasU_neg_one {t : ℚ} (ht : 0 < t) {m : ℕ} (hm : 3 ≤ m) :
    lucasU t 1 m < lucasU t (-1) m := by
  have hm1 : 1 ≤ m := by omega
  have hpow_le : ∀ i : ℕ, (-1 : ℚ) ^ i ≤ 1 := by
    intro i
    rcases Nat.even_or_odd i with hi | hi
    · rw [hi.neg_one_pow]
    · rw [hi.neg_one_pow]
      norm_num
  rw [lucasU_eq_sum_of_one_le t 1 hm1, lucasU_eq_sum_of_one_le t (-1) hm1]
  refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  · intro i _
    rw [neg_neg, one_pow, mul_one]
    exact mul_le_of_le_one_right (by positivity) (hpow_le i)
  · rw [neg_neg, one_pow, mul_one]
    have hchoose : 0 < ((m - 1 - 1).choose 1 : ℚ) := by
      exact_mod_cast (by rw [Nat.choose_one_right]; omega : 0 < (m - 1 - 1).choose 1)
    have hpos : 0 < ((m - 1 - 1).choose 1 : ℚ) * t ^ (m - 1 - 2 * 1) :=
      mul_pos hchoose (pow_pos ht _)
    have hneg : (-1 : ℚ) ^ 1 < 1 := by norm_num
    simpa using mul_lt_mul_of_pos_left hneg hpos

/-- Sharp odd-index verification of the Revision note (`main.tex`, lines 55–62), motivating
Section 5.1 `eq:Fchebyshev`: for every odd `n : ℕ` and every `m ≥ 3`,
`F_{n * m} ≠ F_n * U_{m - 1}(L_n / 2)` in `ℚ`. -/
theorem fib_mul_ne_fib_mul_chebyshev_U_of_odd {n m : ℕ} (hn : Odd n) (hm : 3 ≤ m) :
    (Nat.fib (n * m) : ℚ) ≠
      (Nat.fib n : ℚ) *
        (Polynomial.Chebyshev.U ℚ ((m : ℤ) - 1)).eval ((Nat.lucas n : ℚ) / 2) := by
  have hm1 : 1 ≤ m := by omega
  have h := congr_arg (Int.castRingHom ℚ) (fib_mul_eq_fib_mul_lucasU n hm1)
  rw [map_mul, map_lucasU] at h
  simp only [eq_intCast, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [hn.neg_one_pow] at h
  have hcheb := lucasU_eq_pow_mul_chebyshev_U (two_ne_zero : (2 : ℚ) ≠ 0)
    (t := (Nat.lucas n : ℚ)) (d := (1 : ℚ)) (s := (1 : ℚ)) one_ne_zero (one_pow 2) hm1
  simp only [one_pow, one_mul, mul_one] at hcheb
  rw [h, ← hcheb]
  have hfib : (0 : ℚ) < Nat.fib n := Nat.cast_pos.mpr (Nat.fib_pos.mpr hn.pos)
  have hL : (0 : ℚ) < Nat.lucas n := Nat.cast_pos.mpr (Nat.lucas_pos n)
  exact ne_of_gt (mul_lt_mul_of_pos_left (lucasU_one_lt_lucasU_neg_one hL hm) hfib)

/-- Unified complex Chebyshev--Fibonacci identity via `s = Complex.I ^ n` (so `s ^ 2 = (-1) ^ n`),
from which Section 5.1 `eq:Fchebyshev` specializes: for all `n : ℕ` and `1 ≤ m`,
`F_{n * m} = F_n * (I ^ n) ^ (m - 1) * U_{m - 1}(L_n / (2 * I ^ n))`. -/
theorem fib_mul_eq_complex_chebyshev_U (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.fib (n * m) : ℂ) =
      (Nat.fib n : ℂ) * (Complex.I ^ n) ^ (m - 1) *
        (Polynomial.Chebyshev.U ℂ ((m : ℤ) - 1)).eval
          ((Nat.lucas n : ℂ) / (2 * Complex.I ^ n)) := by
  have h := congr_arg (Int.castRingHom ℂ) (fib_mul_eq_fib_mul_lucasU n hm)
  rw [map_mul, map_lucasU] at h
  simp only [eq_intCast, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  have hs0 : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
  have hs : (Complex.I ^ n) ^ 2 = (-1 : ℂ) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, Complex.I_sq]
  have hcheb := lucasU_eq_pow_mul_chebyshev_U (two_ne_zero : (2 : ℂ) ≠ 0)
    (t := (Nat.lucas n : ℂ)) (d := (-1 : ℂ) ^ n) hs0 hs hm
  rw [h, hcheb, mul_assoc]

/-- Odd-`n` branch of Section 5.1 `eq:Fchebyshev` (`main.tex`, lines 359–366): when `Odd n` and
`1 ≤ m`, taking `s = Complex.I` (`Complex.I ^ 2 = -1 = (-1) ^ n`) gives
`F_{n * m} = F_n * I ^ (m - 1) * U_{m - 1}(L_n / (2 * I))` over `ℂ`. -/
theorem fib_mul_eq_complex_chebyshev_U_of_odd {n m : ℕ} (hn : Odd n) (hm : 1 ≤ m) :
    (Nat.fib (n * m) : ℂ) =
      (Nat.fib n : ℂ) * Complex.I ^ (m - 1) *
        (Polynomial.Chebyshev.U ℂ ((m : ℤ) - 1)).eval ((Nat.lucas n : ℂ) / (2 * Complex.I)) := by
  have h := congr_arg (Int.castRingHom ℂ) (fib_mul_eq_fib_mul_lucasU n hm)
  rw [map_mul, map_lucasU] at h
  simp only [eq_intCast, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  have hs : Complex.I ^ 2 = (-1 : ℂ) ^ n := by
    rw [Complex.I_sq, hn.neg_one_pow]
  have hcheb := lucasU_eq_pow_mul_chebyshev_U (two_ne_zero : (2 : ℂ) ≠ 0)
    (t := (Nat.lucas n : ℂ)) (d := (-1 : ℂ) ^ n) Complex.I_ne_zero hs hm
  rw [h, hcheb, mul_assoc]

/-- Parity-dependent Chebyshev--Fibonacci specialization over `ℂ` matching Section 5.1
`eq:Fchebyshev` (`main.tex`, lines 359–366): for all `n : ℕ` and `1 ≤ m`, `F_{n * m}` equals
`F_n * U_{m - 1}(L_n / 2)` when `n` is even and
`F_n * I ^ (m - 1) * U_{m - 1}(L_n / (2 * I))` when `n` is odd. -/
theorem fib_mul_eq_complex_chebyshev_U_parity (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.fib (n * m) : ℂ) =
      if Even n then
        (Nat.fib n : ℂ) *
          (Polynomial.Chebyshev.U ℂ ((m : ℤ) - 1)).eval ((Nat.lucas n : ℂ) / 2)
      else
        (Nat.fib n : ℂ) * Complex.I ^ (m - 1) *
          (Polynomial.Chebyshev.U ℂ ((m : ℤ) - 1)).eval
            ((Nat.lucas n : ℂ) / (2 * Complex.I)) := by
  split_ifs with hn
  · exact fib_mul_eq_fib_mul_chebyshev_U_of_even (two_ne_zero : (2 : ℂ) ≠ 0) hn hm
  · exact fib_mul_eq_complex_chebyshev_U_of_odd (Nat.not_even_iff_odd.mp hn) hm

end ChebyshevParityAnalysis

section Witnesses

/-- Concrete sanity check of Vorobtsov's identity at `n = 2, m = 3`. -/
theorem vorobtsov_fibonacci_identity_witness :
    (Nat.fib (2 * 3) : ℤ) =
      (Nat.fib 2 : ℤ) *
        ∑ i ∈ range ((3 - 1) / 2 + 1),
          ((3 - 1 - i).choose i : ℤ) * (Nat.lucas 2 : ℤ) ^ (3 - 1 - 2 * i) *
            (-1 : ℤ) ^ (i * (2 + 1)) :=
  vorobtsov_fibonacci_identity 2 (m := 3) (by decide)

/-- Concrete sanity check of the complex Chebyshev--Fibonacci identity at `n = 1, m = 3`. -/
theorem fib_mul_eq_complex_chebyshev_U_witness :
    (Nat.fib (1 * 3) : ℂ) =
      (Nat.fib 1 : ℂ) * (Complex.I ^ 1) ^ (3 - 1) *
        (Polynomial.Chebyshev.U ℂ ((3 : ℤ) - 1)).eval
          ((Nat.lucas 1 : ℂ) / (2 * Complex.I ^ 1)) :=
  fib_mul_eq_complex_chebyshev_U 1 (m := 3) (by decide)

/-- Non-degenerate sanity check of the odd-`n` branch of
`fib_mul_eq_complex_chebyshev_U_parity` at `n = 3, m = 3`, where `F_9 = 34`, `F_3 = 2`,
and `L_3 = 4`. -/
theorem fib_mul_eq_complex_chebyshev_U_parity_odd_witness :
    ¬ Even 3 ∧
      (Nat.fib (3 * 3) : ℂ) =
        (if Even 3 then
          (Nat.fib 3 : ℂ) *
            (Polynomial.Chebyshev.U ℂ ((3 : ℤ) - 1)).eval ((Nat.lucas 3 : ℂ) / 2)
        else
          (Nat.fib 3 : ℂ) * Complex.I ^ (3 - 1) *
            (Polynomial.Chebyshev.U ℂ ((3 : ℤ) - 1)).eval
              ((Nat.lucas 3 : ℂ) / (2 * Complex.I))) ∧
      (Nat.fib 3 : ℂ) * Complex.I ^ (3 - 1) *
        (Polynomial.Chebyshev.U ℂ ((3 : ℤ) - 1)).eval
          ((Nat.lucas 3 : ℂ) / (2 * Complex.I)) = 34 := by
  refine ⟨by decide, fib_mul_eq_complex_chebyshev_U_parity 3 (m := 3) (by decide), ?_⟩
  have hU : (3 : ℤ) - 1 = 2 := by norm_num
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hL3 : Nat.lucas 3 = 4 := by
    rw [Nat.lucas_succ_eq_fib_add_fib_add_two]
    decide
  rw [hU, Polynomial.Chebyshev.U_two, hfib3, hL3]
  simp only [Nat.cast_ofNat, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  have hdiv : (4 : ℂ) / (2 * Complex.I) = -2 * Complex.I := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hsq : (-2 * Complex.I) ^ 2 = -4 := by
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hi2 : Complex.I ^ (3 - 1) = -1 := by simp
  rw [hdiv, hsq, hi2]
  norm_num

end Witnesses

end Papers.arxiv_2603_19343
