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

public import Papers.arxiv_2603_15718.ConvolvedChebyshev
public import Papers.arxiv_2603_15718.FibonacciResidueSeries
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convolution Formulas for Fibonacci and Lucas Residue Classes

This module formalizes the `s`-fold convolution formulas from Section 2 ("The $d$-section of
Fibonacci numbers") of Helmut Prodinger, *Fibonacci numbers along residue classes and convolutions*
(`arXiv:2603.15718v1`), building on `ConvolvedChebyshev` and `FibonacciResidueSeries`.

## Main declarations

- `fib_residue_denom_pow_mul_chebyshev`, `fib_residue_denom_pow_eq_ringInverse_chebyshev`,
  `fib_residue_denom_pow_inv_eq_chebyshev`: denominator expansion
  `((1 - L_d Z + (-1)^d Z^2)^{s+1})⁻¹ = \sum_{n \ge 0} \overline{U}_n^{(s)}(L_d / 2) Z^n`
  with `\varepsilon = (-1)^{d-1}` (`chebyshev-convolution.tex`, lines 187–191).
- `fib_residue_convolution_factored`, `fib_residue_rational_convolution_factored`,
  `fib_residue_convolution_expanded`, `fib_residue_rational_convolution_expanded`,
  `fib_residue_convolution_coeff`: the main Theorem (`chebyshev-convolution.tex`, lines 194–208)
  giving the factored, expanded, and coefficientwise `s`-fold convolution formulas for
  `F_{nd+h}`.
- `fib_residue_convolution_zero_shift_factored`, `fib_residue_convolution_zero_shift`,
  `fib_residue_convolution_coeff_zero_shift`: the special case `h = 0`
  (`chebyshev-convolution.tex`, lines 209–213).
- `lucas_residue_convolution_factored`, `lucas_residue_convolution_expanded`,
  `lucas_residue_convolution_coeff`: the Remark (`chebyshev-convolution.tex`, lines 215–219)
  giving the analogous `s`-fold convolution formulas for Lucas numbers `L_{nd+h}`.
- `unhalved_lucas_argument_counterexample`, `zero_shift_index_counterexample`: concrete
  counterexamples documenting two minor source formula repairs in `arXiv:2603.15718v1`.
-/

namespace Papers.arxiv_2603_15718

open Polynomial PowerSeries Finset

public section

private lemma unit_neg_one_zpow_eq_zpow (K : Type*) [Field K] (d : ℤ) :
    (((-1 : Kˣ) ^ d : Kˣ) : K) = (-1 : K) ^ d := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]

private lemma neg_neg_one_unit_zpow (R : Type*) [Ring R] (d : ℤ) :
    - (((-1 : Rˣ) ^ d : Rˣ) : R) = (((-1 : Rˣ) ^ (d - 1) : Rˣ) : R) := by
  have hd : d = (d - 1) + 1 := by ring
  conv_lhs => rw [hd, zpow_add, zpow_one, Units.val_mul, Units.val_neg, Units.val_one]
  simp

private lemma denom_eq_chebyshev_denom (R : Type*) [CommRing R] (d : ℤ) (halfLd : R)
    (hhalf : 2 * halfLd = (Int.lucas d : R)) :
    1 - PowerSeries.C (2 * halfLd) * PowerSeries.X -
        PowerSeries.C (((-1 : Rˣ) ^ (d - 1) : Rˣ) : R) * PowerSeries.X ^ 2 =
      1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
        PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2 := by
  rw [hhalf, ← neg_neg_one_unit_zpow R d, map_neg, neg_mul, sub_neg_eq_add]

/-! ### Denominator expansion (`chebyshev-convolution.tex`, lines 187–191) -/

/-- Cleared-denominator expansion (`chebyshev-convolution.tex`, lines 187–191) over any
commutative ring `R` equipped with a half-Lucas element `halfLd : R` (`2 * halfLd = L_d`):
`(1 - L_d Z + (-1)^d Z^2)^{s+1} * \sum_{n \ge 0} \overline{U}_n^{(s)}(halfLd) Z^n = 1`
with `\varepsilon = (-1)^{d-1}`. -/
theorem fib_residue_denom_pow_mul_chebyshev (R : Type*) [CommRing R] (d : ℤ) (s : ℕ)
    (halfLd : R) (hhalf : 2 * halfLd = (Int.lucas d : R)) :
    (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
        PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun n : ℕ ↦
        (signedConvolvedChebyshevU R (((-1 : Rˣ) ^ (d - 1) : Rˣ) : R) s n).eval halfLd) = 1 := by
  have h := signedConvolvedChebyshevU_generating_eval_mul R
    ((((-1 : Rˣ) ^ (d - 1) : Rˣ) : R)) halfLd s
  rwa [denom_eq_chebyshev_denom R d halfLd hhalf] at h

/-- `Ring.inverse` form of the denominator expansion (`chebyshev-convolution.tex`, lines 187–191)
over any commutative ring `R` equipped with a half-Lucas element `halfLd : R`
(`2 * halfLd = L_d`). -/
theorem fib_residue_denom_pow_eq_ringInverse_chebyshev (R : Type*) [CommRing R] (d : ℤ) (s : ℕ)
    (halfLd : R) (hhalf : 2 * halfLd = (Int.lucas d : R)) :
    Ring.inverse
        ((1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
            PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) ^ (s + 1)) =
      PowerSeries.mk (fun n : ℕ ↦
        (signedConvolvedChebyshevU R (((-1 : Rˣ) ^ (d - 1) : Rˣ) : R) s n).eval halfLd) := by
  have h := signedConvolvedChebyshevU_generating_eq_ringInverse R
    ((((-1 : Rˣ) ^ (d - 1) : Rˣ) : R)) halfLd s
  rwa [denom_eq_chebyshev_denom R d halfLd hhalf] at h

/-- Power-series inverse form of the denominator expansion (`chebyshev-convolution.tex`,
lines 187–191) over any field `K` of characteristic `≠ 2`:
`((1 - L_d Z + (-1)^d Z^2)^{s+1})⁻¹ = \sum_{n \ge 0} \overline{U}_n^{(s)}(L_d / 2) Z^n`
with `\varepsilon = (-1)^{d-1}`. -/
theorem fib_residue_denom_pow_inv_eq_chebyshev (K : Type*) [Field K] [NeZero (2 : K)]
    (d : ℤ) (s : ℕ) :
    ((1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
        PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2) ^ (s + 1))⁻¹ =
      PowerSeries.mk (fun n : ℕ ↦
        (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s n).eval ((Int.lucas d : K) / 2)) := by
  have h := signedConvolvedChebyshevU_generating_eq_powerSeriesInv
    ((-1 : K) ^ (d - 1)) ((Int.lucas d : K) / 2) s
  have hhalf : 2 * ((Int.lucas d : K) / 2) = (Int.lucas d : K) :=
    mul_div_cancel₀ _ (NeZero.ne (2 : K))
  have hsign : -((-1 : K) ^ (d - 1)) = (-1 : K) ^ d := by
    rw [← unit_neg_one_zpow_eq_zpow K (d - 1), ← unit_neg_one_zpow_eq_zpow K d,
      ← neg_neg_one_unit_zpow K d, neg_neg]
  have hD :
      1 - PowerSeries.C (2 * ((Int.lucas d : K) / 2)) * PowerSeries.X -
          PowerSeries.C ((-1 : K) ^ (d - 1)) * PowerSeries.X ^ 2 =
        1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
          PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2 := by
    rw [hhalf, ← hsign, map_neg, neg_mul, sub_eq_add_neg]
  rwa [hD] at h

/-! ### Main Theorem: `s`-fold convolution (`chebyshev-convolution.tex`, lines 194–213) -/

private lemma neg_one_zpow_pow (K : Type*) [Field K] (e : ℤ) (j : ℕ) :
    ((-1 : K) ^ e) ^ j = (-1 : K) ^ ((j : ℤ) * e) := by
  rw [← zpow_natCast ((-1 : K) ^ e) j, ← zpow_mul, mul_comm]

private lemma linear_pow_eq_sum (K : Type*) [Field K] (c₀ c₁ : K) (e : ℤ) (s : ℕ) :
    (PowerSeries.C c₀ + PowerSeries.C ((-1 : K) ^ e * c₁) * PowerSeries.X) ^ (s + 1) =
      ∑ j ∈ range (s + 2),
        PowerSeries.C (((s + 1).choose j : K) * c₀ ^ (s + 1 - j) *
          (-1 : K) ^ (j * e) * c₁ ^ j) * PowerSeries.X ^ j := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, ← map_pow, mul_pow, neg_one_zpow_pow, ← map_pow, ← map_natCast PowerSeries.C,
    mul_right_comm _ (PowerSeries.X ^ j), mul_right_comm _ (PowerSeries.X ^ j),
    ← map_mul, ← map_mul]
  congr 2
  ring

private lemma residue_convolution_factored_of_mul (K : Type*) [Field K] [NeZero (2 : K)]
    (d : ℤ) (s : ℕ) (F : PowerSeries K) (c₀ c₁ : K) (e : ℤ)
    (hmul : (1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
        PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2) * F =
      PowerSeries.C c₀ + PowerSeries.C ((-1 : K) ^ e * c₁) * PowerSeries.X) :
    F ^ (s + 1) =
      (∑ j ∈ range (s + 2),
        PowerSeries.C (((s + 1).choose j : K) * c₀ ^ (s + 1 - j) *
          (-1 : K) ^ (j * e) * c₁ ^ j) * PowerSeries.X ^ j) *
        PowerSeries.mk (fun n : ℕ ↦
          (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s n).eval ((Int.lucas d : K) / 2)) := by
  let D : PowerSeries K :=
    1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
      PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2
  let N : PowerSeries K := PowerSeries.C c₀ + PowerSeries.C ((-1 : K) ^ e * c₁) * PowerSeries.X
  let U : PowerSeries K :=
    PowerSeries.mk (fun n : ℕ ↦
      (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s n).eval ((Int.lucas d : K) / 2))
  have hDU : D ^ (s + 1) * U = 1 := by
    have hmul' := fib_residue_denom_pow_mul_chebyshev K d s ((Int.lucas d : K) / 2)
      (mul_div_cancel₀ _ (NeZero.ne (2 : K)))
    simpa only [unit_neg_one_zpow_eq_zpow] using hmul'
  calc
    F ^ (s + 1) = 1 * F ^ (s + 1) := (one_mul _).symm
    _ = (D ^ (s + 1) * U) * F ^ (s + 1) := by rw [hDU]
    _ = (D ^ (s + 1) * F ^ (s + 1)) * U := by
        rw [mul_assoc, mul_comm U (F ^ (s + 1)), ← mul_assoc]
    _ = (D * F) ^ (s + 1) * U := by rw [mul_pow]
    _ = N ^ (s + 1) * U := by rw [hmul]
    _ = _ := by rw [linear_pow_eq_sum K c₀ c₁ e s]

private lemma coeff_C_mul_X_pow_mul (R : Type*) [CommRing R] (c : R) (j n : ℕ)
    (G : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ j * G) =
      if j ≤ n then c * PowerSeries.coeff (n - j) G else 0 := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have hpow : PowerSeries.C c * PowerSeries.X ^ (j + 1) * G =
        PowerSeries.X * (PowerSeries.C c * PowerSeries.X ^ j * G) := by
      rw [pow_succ]
      ring
    rcases n with _ | n
    · rw [hpow, PowerSeries.coeff_zero_X_mul]
      simp
    · rw [hpow, PowerSeries.coeff_succ_X_mul, ih]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private lemma coeff_poly_mul_mk {R : Type*} [CommRing R] (a : ℕ → R) (u : ℕ → R) (s n : ℕ) :
    PowerSeries.coeff n
        ((∑ j ∈ range (s + 2), PowerSeries.C (a j) * PowerSeries.X ^ j) * PowerSeries.mk u) =
      ∑ j ∈ range (min n (s + 1) + 1), a j * u (n - j) := by
  rw [sum_mul, map_sum]
  simp only [coeff_C_mul_X_pow_mul, PowerSeries.coeff_mk]
  refine (Finset.sum_subset_zero_on_sdiff
    (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)).symm
  · simp only [mem_range] at hj ⊢
    have := Nat.min_le_right n (s + 1)
    omega
  · simp only [mem_sdiff, mem_range] at hj
    have := Nat.min_le_left n (s + 1)
    have hnot_le : ¬ j ≤ n := by omega
    simp [hnot_le]
  · simp only [mem_range] at hj
    have := Nat.min_le_left n (s + 1)
    have hjn : j ≤ n := by omega
    simp [hjn]

/-- **Main Theorem (factored form)** (`chebyshev-convolution.tex`, lines 194–199):
`\left(\sum_{n \ge 0} F_{nd+h} Z^n\right)^{s+1} = \left(\sum_{j=0}^{s+1} \binom{s+1}{j}`
`F_h^{s+1-j} (-1)^{jh} F_{d-h}^j Z^j\right) \sum_{n \ge 0} \overline{U}_n^{(s)}(L_d / 2) Z^n`
in `PowerSeries K` over any field `K` of characteristic `≠ 2`. -/
theorem fib_residue_convolution_factored (K : Type*) [Field K] [NeZero (2 : K)]
    (d h : ℤ) (s : ℕ) :
    (PowerSeries.mk (fun n : ℕ ↦ (Int.fib ((n : ℤ) * d + h) : K))) ^ (s + 1) =
      (∑ j ∈ range (s + 2),
        PowerSeries.C (((s + 1).choose j : K) * (Int.fib h : K) ^ (s + 1 - j) *
          (-1 : K) ^ (j * h) * (Int.fib (d - h) : K) ^ j) * PowerSeries.X ^ j) *
        PowerSeries.mk (fun n : ℕ ↦
          (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s n).eval
            ((Int.lucas d : K) / 2)) := by
  have hmul := fib_residue_generating_mul K d h
  simp only [unit_neg_one_zpow_eq_zpow] at hmul
  exact residue_convolution_factored_of_mul K d s _
    (Int.fib h : K) (Int.fib (d - h) : K) h hmul

/-- **Main Theorem (rational factored form)** (`chebyshev-convolution.tex`, lines 194–199):
`\left(\frac{F_h + (-1)^h F_{d-h} Z}{1 - L_d Z + (-1)^d Z^2}\right)^{s+1}` expressed as the
binomial numerator times `\sum_{n \ge 0} \overline{U}_n^{(s)}(L_d / 2) Z^n`. -/
theorem fib_residue_rational_convolution_factored (K : Type*) [Field K] [NeZero (2 : K)]
    (d h : ℤ) (s : ℕ) :
    ((PowerSeries.C (Int.fib h : K) +
        PowerSeries.C ((-1 : K) ^ h * (Int.fib (d - h) : K)) * PowerSeries.X) *
      (1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
        PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2)⁻¹) ^ (s + 1) =
      (∑ j ∈ range (s + 2),
        PowerSeries.C (((s + 1).choose j : K) * (Int.fib h : K) ^ (s + 1 - j) *
          (-1 : K) ^ (j * h) * (Int.fib (d - h) : K) ^ j) * PowerSeries.X ^ j) *
        PowerSeries.mk (fun n : ℕ ↦
          (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s n).eval
            ((Int.lucas d : K) / 2)) := by
  rw [← fib_residue_generating_eq_mul_powerSeriesInv K d h, fib_residue_convolution_factored]

/-- **Main Theorem (expanded coefficient formula)** (`chebyshev-convolution.tex`, lines 201–205):
the coefficient of `Z^n` in `(\sum_{m \ge 0} F_{md+h} Z^m)^{s+1}` is
`\sum_{j=0}^{\min(n, s+1)} \binom{s+1}{j} F_h^{s+1-j} (-1)^{jh} F_{d-h}^j`
`\overline{U}_{n-j}^{(s)}(L_d / 2)`. -/
theorem fib_residue_convolution_coeff (K : Type*) [Field K] [NeZero (2 : K)]
    (d h : ℤ) (s n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk (fun m : ℕ ↦ (Int.fib ((m : ℤ) * d + h) : K))) ^ (s + 1)) =
      ∑ j ∈ range (min n (s + 1) + 1),
        ((s + 1).choose j : K) * (Int.fib h : K) ^ (s + 1 - j) *
          (-1 : K) ^ (j * h) * (Int.fib (d - h) : K) ^ j *
          (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s (n - j)).eval
            ((Int.lucas d : K) / 2) := by
  rw [fib_residue_convolution_factored K d h s, coeff_poly_mul_mk]

/-- **Main Theorem (expanded power-series form)** (`chebyshev-convolution.tex`, lines 201–205):
full `PowerSeries K` equality for `(\sum_{m \ge 0} F_{md+h} Z^m)^{s+1}`. -/
theorem fib_residue_convolution_expanded (K : Type*) [Field K] [NeZero (2 : K)]
    (d h : ℤ) (s : ℕ) :
    (PowerSeries.mk (fun n : ℕ ↦ (Int.fib ((n : ℤ) * d + h) : K))) ^ (s + 1) =
      PowerSeries.mk (fun n : ℕ ↦
        ∑ j ∈ range (min n (s + 1) + 1),
          ((s + 1).choose j : K) * (Int.fib h : K) ^ (s + 1 - j) *
            (-1 : K) ^ (j * h) * (Int.fib (d - h) : K) ^ j *
            (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s (n - j)).eval
              ((Int.lucas d : K) / 2)) := by
  ext n
  rw [fib_residue_convolution_coeff, PowerSeries.coeff_mk]

/-- **Main Theorem (rational expanded power-series form)** (`chebyshev-convolution.tex`,
lines 201–205): full `PowerSeries K` equality for
`\left(\frac{F_h + (-1)^h F_{d-h} Z}{1 - L_d Z + (-1)^d Z^2}\right)^{s+1}`. -/
theorem fib_residue_rational_convolution_expanded (K : Type*) [Field K] [NeZero (2 : K)]
    (d h : ℤ) (s : ℕ) :
    ((PowerSeries.C (Int.fib h : K) +
        PowerSeries.C ((-1 : K) ^ h * (Int.fib (d - h) : K)) * PowerSeries.X) *
      (1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
        PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2)⁻¹) ^ (s + 1) =
      PowerSeries.mk (fun n : ℕ ↦
        ∑ j ∈ range (min n (s + 1) + 1),
          ((s + 1).choose j : K) * (Int.fib h : K) ^ (s + 1 - j) *
            (-1 : K) ^ (j * h) * (Int.fib (d - h) : K) ^ j *
            (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s (n - j)).eval
              ((Int.lucas d : K) / 2)) := by
  rw [← fib_residue_generating_eq_mul_powerSeriesInv K d h, fib_residue_convolution_expanded]

/-! ### Special case `h = 0` (`chebyshev-convolution.tex`, lines 209–213) -/

/-- **Special case `h = 0` (factored form)** (`chebyshev-convolution.tex`, lines 209–213):
`(\sum_{m \ge 0} F_{md} Z^m)^{s+1} =
  F_d^{s+1} Z^{s+1} \sum_{n \ge 0} \overline{U}_n^{(s)}(L_d / 2) Z^n`. -/
theorem fib_residue_convolution_zero_shift_factored (K : Type*) [Field K] [NeZero (2 : K)]
    (d : ℤ) (s : ℕ) :
    (PowerSeries.mk (fun m : ℕ ↦ (Int.fib ((m : ℤ) * d) : K))) ^ (s + 1) =
      PowerSeries.C ((Int.fib d : K) ^ (s + 1)) * PowerSeries.X ^ (s + 1) *
        PowerSeries.mk (fun n : ℕ ↦
          (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s n).eval
            ((Int.lucas d : K) / 2)) := by
  have h0 := fib_residue_convolution_factored K d 0 s
  simp only [add_zero, sub_zero, Int.fib_zero, Int.cast_zero, mul_zero, zpow_zero] at h0
  rw [h0]
  congr 1
  rw [Finset.sum_eq_single (s + 1)]
  · simp
  · intro j hj _
    have hj_le : j ≤ s + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpos : s + 1 - j ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro hnot
    exact absurd (mem_range.mpr (Nat.lt_succ_self (s + 1))) hnot

/-- **Special case `h = 0` (coefficient formula)** (`chebyshev-convolution.tex`, lines 209–213):
the coefficient of `Z^n` in `(\sum_{m \ge 0} F_{md} Z^m)^{s+1}` vanishes for `n < s + 1` and
equals `F_d^{s+1} \overline{U}_{n-(s+1)}^{(s)}(L_d / 2)` for `s + 1 \le n`. -/
theorem fib_residue_convolution_coeff_zero_shift (K : Type*) [Field K] [NeZero (2 : K)]
    (d : ℤ) (s n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk (fun m : ℕ ↦ (Int.fib ((m : ℤ) * d) : K))) ^ (s + 1)) =
      if s + 1 ≤ n then
        (Int.fib d : K) ^ (s + 1) *
          (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s (n - (s + 1))).eval
            ((Int.lucas d : K) / 2)
      else 0 := by
  rw [fib_residue_convolution_zero_shift_factored K d s, coeff_C_mul_X_pow_mul,
    PowerSeries.coeff_mk]

/-- **Special case `h = 0` (expanded power-series form)** (`chebyshev-convolution.tex`,
lines 209–213): full `PowerSeries K` equality for `(\sum_{m \ge 0} F_{md} Z^m)^{s+1}`. -/
theorem fib_residue_convolution_zero_shift (K : Type*) [Field K] [NeZero (2 : K)]
    (d : ℤ) (s : ℕ) :
    (PowerSeries.mk (fun m : ℕ ↦ (Int.fib ((m : ℤ) * d) : K))) ^ (s + 1) =
      PowerSeries.mk (fun n : ℕ ↦
        if s + 1 ≤ n then
          (Int.fib d : K) ^ (s + 1) *
            (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s (n - (s + 1))).eval
              ((Int.lucas d : K) / 2)
        else 0) := by
  ext n
  rw [fib_residue_convolution_coeff_zero_shift, PowerSeries.coeff_mk]

/-! ### Remark on Lucas numbers (`chebyshev-convolution.tex`, lines 215–219) -/

/-- **Remark (factored form)** (`chebyshev-convolution.tex`, lines 215–219):
`\left(\sum_{n \ge 0} L_{nd+h} Z^n\right)^{s+1} = \left(\sum_{j=0}^{s+1} \binom{s+1}{j}`
`L_h^{s+1-j} (-1)^{j(h-1)} L_{d-h}^j Z^j\right)`
`\sum_{n \ge 0} \overline{U}_n^{(s)}(L_d / 2) Z^n`. -/
theorem lucas_residue_convolution_factored (K : Type*) [Field K] [NeZero (2 : K)]
    (d h : ℤ) (s : ℕ) :
    (PowerSeries.mk (fun n : ℕ ↦ (Int.lucas ((n : ℤ) * d + h) : K))) ^ (s + 1) =
      (∑ j ∈ range (s + 2),
        PowerSeries.C (((s + 1).choose j : K) * (Int.lucas h : K) ^ (s + 1 - j) *
          (-1 : K) ^ (j * (h - 1)) * (Int.lucas (d - h) : K) ^ j) * PowerSeries.X ^ j) *
        PowerSeries.mk (fun n : ℕ ↦
          (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s n).eval
            ((Int.lucas d : K) / 2)) := by
  have hmul := lucas_residue_generating_mul K d h
  simp only [unit_neg_one_zpow_eq_zpow] at hmul
  exact residue_convolution_factored_of_mul K d s _
    (Int.lucas h : K) (Int.lucas (d - h) : K) (h - 1) hmul

/-- **Remark (expanded coefficient formula)** (`chebyshev-convolution.tex`, lines 215–219):
`\mathrm{coeff}_n \left(\sum_{m \ge 0} L_{md+h} Z^m\right)^{s+1} =`
`\sum_{j=0}^{\min(n, s+1)} \binom{s+1}{j} L_h^{s+1-j} (-1)^{j(h-1)} L_{d-h}^j`
`\overline{U}_{n-j}^{(s)}(L_d / 2)`. -/
theorem lucas_residue_convolution_coeff (K : Type*) [Field K] [NeZero (2 : K)]
    (d h : ℤ) (s n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk (fun m : ℕ ↦ (Int.lucas ((m : ℤ) * d + h) : K))) ^ (s + 1)) =
      ∑ j ∈ range (min n (s + 1) + 1),
        ((s + 1).choose j : K) * (Int.lucas h : K) ^ (s + 1 - j) *
          (-1 : K) ^ (j * (h - 1)) * (Int.lucas (d - h) : K) ^ j *
          (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s (n - j)).eval
            ((Int.lucas d : K) / 2) := by
  rw [lucas_residue_convolution_factored K d h s, coeff_poly_mul_mk]

/-- **Remark (expanded power-series form)** (`chebyshev-convolution.tex`, lines 215–219):
full `PowerSeries K` equality for `(\sum_{m \ge 0} L_{md+h} Z^m)^{s+1}`. -/
theorem lucas_residue_convolution_expanded (K : Type*) [Field K] [NeZero (2 : K)]
    (d h : ℤ) (s : ℕ) :
    (PowerSeries.mk (fun n : ℕ ↦ (Int.lucas ((n : ℤ) * d + h) : K))) ^ (s + 1) =
      PowerSeries.mk (fun n : ℕ ↦
        ∑ j ∈ range (min n (s + 1) + 1),
          ((s + 1).choose j : K) * (Int.lucas h : K) ^ (s + 1 - j) *
            (-1 : K) ^ (j * (h - 1)) * (Int.lucas (d - h) : K) ^ j *
            (signedConvolvedChebyshevU K ((-1 : K) ^ (d - 1)) s (n - j)).eval
              ((Int.lucas d : K) / 2)) := by
  ext n
  rw [lucas_residue_convolution_coeff, PowerSeries.coeff_mk]

/-! ### Counterexamples for minor source formula repairs (`arXiv:2603.15718v1`) -/

private lemma chebyshev_unit_zero_eval_nonneg (k : ℕ) :
    0 ≤ (signedConvolvedChebyshevU ℚ 1 0 k).eval (1 / 2) ∧
      0 ≤ (signedConvolvedChebyshevU ℚ 1 0 (k + 1)).eval (1 / 2) := by
  induction k with
  | zero =>
    simp only [signedConvolvedChebyshevU_zero, signedConvolvedChebyshevU_one, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_add, Nat.cast_one, mul_one]
    norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hstep := congrArg (Polynomial.eval (1 / 2 : ℚ))
      (signedConvolvedChebyshevU_zero_add_two ℚ 1 k)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_C, one_mul] at hstep
    linarith

private lemma chebyshev_unit_one_eval_ge_one (k : ℕ) :
    1 ≤ (signedConvolvedChebyshevU ℚ 1 1 k).eval (1 / 2) ∧
      1 ≤ (signedConvolvedChebyshevU ℚ 1 1 (k + 1)).eval (1 / 2) := by
  induction k with
  | zero =>
    simp only [zero_add, signedConvolvedChebyshevU_zero, signedConvolvedChebyshevU_one,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hstep := congrArg (Polynomial.eval (1 / 2 : ℚ))
      (signedConvolvedChebyshevU_step ℚ 1 0 k)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_C, one_mul] at hstep
    have h0 := (chebyshev_unit_zero_eval_nonneg (k + 2)).1
    linarith

private lemma chebyshev_unit_one_eval_ge_two {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ (signedConvolvedChebyshevU ℚ 1 1 k).eval (1 / 2) := by
  rcases k with _ | _ | k
  · omega
  · simp only [zero_add, signedConvolvedChebyshevU_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    norm_num
  · have hstep := congrArg (Polynomial.eval (1 / 2 : ℚ))
      (signedConvolvedChebyshevU_step ℚ 1 0 k)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_C, one_mul] at hstep
    have h1 := (chebyshev_unit_one_eval_ge_one k).1
    have h2 := (chebyshev_unit_one_eval_ge_one k).2
    have h0 := (chebyshev_unit_zero_eval_nonneg (k + 2)).1
    linarith

/-- Counterexample showing that the Chebyshev evaluation point must be `L_d / 2` rather than
`L_d` (`chebyshev-convolution.tex`, lines 189, 198, 204): at `d = 1, s = 0, n = 1`, `L_1 = 1`,
so the `Z^1` coefficient of `(1 - L_1 Z + (-1)^1 Z^2)⁻¹` is `\overline{U}_1^{(0)}(L_1 / 2) = 1`,
whereas `\overline{U}_1^{(0)}(L_1) = 2 ≠ 1`. -/
theorem unhalved_lucas_argument_counterexample :
    PowerSeries.coeff 1
        (((1 - PowerSeries.C (Int.lucas 1 : ℚ) * PowerSeries.X +
            PowerSeries.C ((-1 : ℚ) ^ (1 : ℤ)) * PowerSeries.X ^ 2) ^ (0 + 1))⁻¹) = 1 ∧
      (signedConvolvedChebyshevU ℚ ((-1 : ℚ) ^ ((1 : ℤ) - 1)) 0 1).eval
        ((Int.lucas 1 : ℚ) / 2) = 1 ∧
      (signedConvolvedChebyshevU ℚ ((-1 : ℚ) ^ ((1 : ℤ) - 1)) 0 1).eval (Int.lucas 1 : ℚ) ≠ 1 := by
  have hl1 : Int.lucas 1 = 1 := by simp [Int.lucas_eq_fib_sub_one_add_fib_add_one]
  rw [fib_residue_denom_pow_inv_eq_chebyshev ℚ 1 0, PowerSeries.coeff_mk]
  simp only [hl1, Int.cast_one, signedConvolvedChebyshevU_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  norm_num

/-- Counterexample showing that the `h = 0` specialization (`chebyshev-convolution.tex`, line 212)
requires the specific shift `j = s + 1` with side condition `s + 1 ≤ n` and halved argument
`L_d / 2`: at `d = 1`, no `j` works with unhalved `L_1` when `s = 0`, and with `L_1 / 2` at `s = 1`,
every `j ≠ 2` fails at some `n ≥ j`. -/
theorem zero_shift_index_counterexample :
    (∀ j : ℕ, ∃ n ≥ j,
        PowerSeries.coeff n
            ((PowerSeries.mk (fun m : ℕ ↦ (Int.fib ((m : ℤ) * 1) : ℚ))) ^ (0 + 1)) ≠
          (Int.fib 1 : ℚ) ^ (0 + 1) *
            (signedConvolvedChebyshevU ℚ ((-1 : ℚ) ^ ((1 : ℤ) - 1)) 0 (n - j)).eval
              (Int.lucas 1 : ℚ)) ∧
      (∀ j : ℕ, j ≠ 2 → ∃ n ≥ j,
        PowerSeries.coeff n
            ((PowerSeries.mk (fun m : ℕ ↦ (Int.fib ((m : ℤ) * 1) : ℚ))) ^ (1 + 1)) ≠
          (Int.fib 1 : ℚ) ^ (1 + 1) *
            (signedConvolvedChebyshevU ℚ ((-1 : ℚ) ^ ((1 : ℤ) - 1)) 1 (n - j)).eval
              ((Int.lucas 1 : ℚ) / 2)) := by
  have hl1 : Int.lucas 1 = 1 := by simp [Int.lucas_eq_fib_sub_one_add_fib_add_one]
  have hf1 : Int.fib 1 = 1 := by simp
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have h0 := hno j le_rfl
    have h1 := hno (j + 1) (Nat.le_succ j)
    have h2 := hno (j + 2) (by omega)
    have hU2 : (signedConvolvedChebyshevU ℚ ((-1 : ℚ) ^ ((1 : ℤ) - 1)) 0 2).eval
        (Int.lucas 1 : ℚ) = 5 := by
      have hstep := congrArg (Polynomial.eval (Int.lucas 1 : ℚ))
        (signedConvolvedChebyshevU_zero_add_two ℚ ((-1 : ℚ) ^ ((1 : ℤ) - 1)) 0)
      simp only [hl1, Int.cast_one, sub_self, zpow_zero, zero_add,
        signedConvolvedChebyshevU_zero, signedConvolvedChebyshevU_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_one, Nat.cast_one] at hstep ⊢
      linarith
    simp only [zero_add, pow_one, PowerSeries.coeff_mk, mul_one, hf1, Int.cast_one, one_mul,
      Nat.sub_self, sub_self, zpow_zero, signedConvolvedChebyshevU_zero, Polynomial.eval_one,
      hl1, Nat.add_sub_cancel_left, signedConvolvedChebyshevU_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Nat.cast_one] at h0 h1
    simp only [zero_add, pow_one, PowerSeries.coeff_mk, mul_one, hf1, Int.cast_one, one_mul,
      Nat.add_sub_cancel_left] at h2
    rw [hU2] at h2
    have hfib : (Int.fib (((j + 2 : ℕ) : ℤ)) : ℚ) =
        (Int.fib (((j + 1 : ℕ) : ℤ)) : ℚ) + (Int.fib ((j : ℤ)) : ℚ) := by
      simp only [Int.fib_natCast, Nat.fib_add_two]
      push_cast
      ring
    linarith
  · by_cases hj2 : j < 2
    · refine ⟨j, le_rfl, ?_⟩
      rw [fib_residue_convolution_coeff_zero_shift]
      have hnot : ¬ (1 + 1 ≤ j) := by omega
      simp [hnot, hl1, hf1]
    · refine ⟨j, le_rfl, ?_⟩
      rw [fib_residue_convolution_coeff_zero_shift]
      have hle : 1 + 1 ≤ j := by omega
      have hsub : 1 ≤ j - (1 + 1) := by omega
      have hge2 := chebyshev_unit_one_eval_ge_two hsub
      simp only [hle, ↓reduceIte, hf1, Int.cast_one, one_pow, one_mul, sub_self, zpow_zero,
        Nat.sub_self, signedConvolvedChebyshevU_zero, Polynomial.eval_one, hl1] at hge2 ⊢
      linarith

end

end Papers.arxiv_2603_15718
