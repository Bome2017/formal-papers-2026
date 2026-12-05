module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import Mathlib.NumberTheory.Bernoulli

/-!
# Bernoulli Generating Series, Ordered Bell Polynomials, and Tanny–Kellner Reciprocity

This module formalizes Definition 4.1 and the Tanny–Kellner polynomial reciprocity identity from
Section 4 (`\label{sec:Bell}`) of Martin N. Huxley, Matthew C. Lettington, and Karl Michael
Schmidt, *On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`), under
standard Lean axioms.

## Main declarations

* `coeff_bernoulliPowerSeries`, `coeff_bernoulli'PowerSeries`, `bernoulli'PowerSeries_eq_add_X`,
  `bernoulliPowerSeries_mul_exp`, `bernoulli_initial_values`: exponential generating series and
  initial values $B_0, \dots, B_6$ of the Bernoulli numbers.
* `fubiniPos`, `fubiniPos_eq_orderedBell`, `signedOrderedBell`: standard and signed ordered Bell
  (Fubini) numbers.
* `fubiniPoly`, `signedFubiniPoly`, `reducedFubiniPoly`: standard, signed, and reduced ordered Bell
  polynomials in $\mathbb{Z}[X]$ and their algebraic evaluations.
* `derivative_mul_reducedFubiniPoly`, `comp_neg_one_sub_X_reducedFubiniPoly`,
  `aeval_neg_one_sub_reducedFubiniPoly`: differential recurrence and Tanny–Kellner reciprocity
  $f_n(-1 - X) = (-1)^{n - 1} f_n(X)$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 4
  (`\label{sec:Bell}`):
  * Definition 4.1: `coeff_bernoulliPowerSeries`, `coeff_bernoulli'PowerSeries`,
    `bernoulli'PowerSeries_eq_add_X`, `bernoulliPowerSeries_mul_exp`, `bernoulli_initial_values`,
    `fubiniPos`, `fubiniPos_eq_orderedBell`, `signedOrderedBell`, `fubiniPoly`, `signedFubiniPoly`,
    `reducedFubiniPoly`.
  * Tanny–Kellner reciprocity following Theorem 4.2 (`\label{thm115}`):
    `derivative_mul_reducedFubiniPoly`, `comp_neg_one_sub_X_reducedFubiniPoly`,
    `aeval_neg_one_sub_reducedFubiniPoly`.
-/

public section

namespace Papers.arxiv_2610_13864

open Finset
open scoped Polynomial

/-! ### 1. Bernoulli generating functions and initial values -/

/-- The $n$-th coefficient of `bernoulliPowerSeries A` is $B_n / n!$. -/
theorem coeff_bernoulliPowerSeries (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    PowerSeries.coeff n (bernoulliPowerSeries A) =
      algebraMap ℚ A (bernoulli n / (n.factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

/-- The $n$-th coefficient of `bernoulli'PowerSeries A` is $B_n^+ / n!$. -/
theorem coeff_bernoulli'PowerSeries (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    PowerSeries.coeff n (bernoulli'PowerSeries A) =
      algebraMap ℚ A (bernoulli' n / (n.factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

/-- Generating-series shift identity $\sum_{n=0}^\infty \frac{B_n^+}{n!} X^n =
\sum_{n=0}^\infty \frac{B_n}{n!} X^n + X$ over any commutative $\mathbb{Q}$-algebra $A$. -/
theorem bernoulli'PowerSeries_eq_add_X (A : Type*) [CommRing A] [Algebra ℚ A] :
    bernoulli'PowerSeries A = bernoulliPowerSeries A + PowerSeries.X := by
  ext n
  rw [map_add, coeff_bernoulli'PowerSeries, coeff_bernoulliPowerSeries,
    PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst hn
    simp only [Nat.factorial_one, Nat.cast_one, div_one, bernoulli'_one, bernoulli_one, ↓reduceIte]
    rw [← map_one (algebraMap ℚ A), ← map_add]
    congr 1
    norm_num
  · simp [hn, bernoulli_eq_bernoulli'_of_ne_one hn]

/-- Exponential factor relation $\left(\sum_{n=0}^\infty \frac{B_n}{n!} X^n\right) e^X =
\sum_{n=0}^\infty \frac{B_n^+}{n!} X^n$ over any commutative $\mathbb{Q}$-algebra $A$. -/
theorem bernoulliPowerSeries_mul_exp (A : Type*) [CommRing A] [Algebra ℚ A] :
    bernoulliPowerSeries A * PowerSeries.exp A = bernoulli'PowerSeries A := by
  have hsub : PowerSeries.exp A = (PowerSeries.exp A - 1) + 1 := by ring
  calc
    bernoulliPowerSeries A * PowerSeries.exp A
        = bernoulliPowerSeries A * (PowerSeries.exp A - 1) + bernoulliPowerSeries A := by
          conv_lhs => rw [hsub]
          ring
    _ = PowerSeries.X + bernoulliPowerSeries A := by
          rw [bernoulliPowerSeries_mul_exp_sub_one]
    _ = bernoulli'PowerSeries A := by
          rw [bernoulli'PowerSeries_eq_add_X, add_comm]

/-- Initial values of the Bernoulli sequence $B_0, \dots, B_6$:
$(B_0, B_1, B_2, B_3, B_4, B_5, B_6) = (1, -\frac{1}{2}, \frac{1}{6}, 0, -\frac{1}{30}, 0,
\frac{1}{42})$. -/
theorem bernoulli_initial_values :
    (bernoulli 0, bernoulli 1, bernoulli 2, bernoulli 3, bernoulli 4, bernoulli 5, bernoulli 6) =
      (1, -1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42) := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb6 : bernoulli 6 = 1 / 42 := by
    have hsum := sum_bernoulli 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
      bernoulli_one, bernoulli_two, hb3, hb4, hb5] at hsum
    have hc0 : (Nat.choose 7 0 : ℚ) = 1 := by decide
    have hc1 : (Nat.choose 7 1 : ℚ) = 7 := by decide
    have hc2 : (Nat.choose 7 2 : ℚ) = 21 := by decide
    have hc4 : (Nat.choose 7 4 : ℚ) = 35 := by decide
    have hc6 : (Nat.choose 7 6 : ℚ) = 7 := by decide
    rw [hc0, hc1, hc2, hc4, hc6] at hsum
    norm_num at hsum
    linarith
  simp [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5, hb6]

/-! ### 2. Ordered Bell (Fubini) numbers and polynomials -/


/-! ### 2. Ordered Bell (Fubini) numbers and polynomials -/

/-- The positive-index ordered Bell (Fubini) sum
$F_n = \sum_{k=1}^n k!\, S(n, k)$, which vanishes at $n = 0$ and agrees with `Nat.orderedBell n`
for $n \ge 1$. -/
def fubiniPos (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, k.factorial * n.stirlingSecond k

/-- Definitional unfolding of `fubiniPos`. -/
theorem fubiniPos_def (n : ℕ) :
    fubiniPos n = ∑ k ∈ Finset.Icc 1 n, k.factorial * n.stirlingSecond k := by rfl

@[simp] theorem fubiniPos_zero : fubiniPos 0 = 0 := by simp [fubiniPos_def]

/-- For $n \ge 1$, `fubiniPos n` equals `Nat.orderedBell n`. -/
theorem fubiniPos_eq_orderedBell {n : ℕ} (hn : 1 ≤ n) :
    fubiniPos n = Nat.orderedBell n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [fubiniPos_def, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  have hsplit : Finset.range (m + 1 + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.stirlingSecond_succ_zero, mul_zero, zero_add]

/-- The $n$-th signed ordered Bell number
$F_n^- = \sum_{k=1}^n (-1)^{n - k} k!\, S(n, k) \in \mathbb{Z}$. -/
def signedOrderedBell (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (k.factorial * n.stirlingSecond k : ℤ)

/-- Definitional unfolding of `signedOrderedBell`. -/
theorem signedOrderedBell_def (n : ℕ) :
    signedOrderedBell n =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (k.factorial * n.stirlingSecond k : ℤ) := by rfl

@[simp] theorem signedOrderedBell_zero : signedOrderedBell 0 = 0 := by simp [signedOrderedBell_def]


section OrderedBellPoly

open Polynomial

/-- The $n$-th ordered Bell (Fubini) polynomial
$F_n(X) = \sum_{k=1}^n k!\, S(n, k)\, X^k \in \mathbb{Z}[X]$. -/
noncomputable def fubiniPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 n, (k.factorial * n.stirlingSecond k : ℤ) • X ^ k

/-- Definitional unfolding of `fubiniPoly`. -/
theorem fubiniPoly_def (n : ℕ) :
    fubiniPoly n = ∑ k ∈ Finset.Icc 1 n, (k.factorial * n.stirlingSecond k : ℤ) • X ^ k := by rfl

@[simp] theorem fubiniPoly_zero : fubiniPoly 0 = 0 := by simp [fubiniPoly_def]

@[simp, grind =]
theorem coeff_fubiniPoly (n k : ℕ) :
    (fubiniPoly n).coeff k =
      if 1 ≤ k ∧ k ≤ n then (k.factorial * n.stirlingSecond k : ℤ) else 0 := by
  rw [fubiniPoly_def, finsetSum_coeff]
  simp only [smul_eq_C_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact ite_eq_right hjk.symm
    · intro hk_mem
      exact absurd (Finset.mem_Icc.mpr hk) hk_mem
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
    rintro rfl
    exact hk (Finset.mem_Icc.mp hj)

/-- Evaluating `fubiniPoly n` at $1$ yields `(fubiniPos n : ℤ)`. -/
theorem eval_one_fubiniPoly (n : ℕ) :
    (fubiniPoly n).eval 1 = (fubiniPos n : ℤ) := by
  rw [fubiniPoly_def, fubiniPos_def, eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Evaluation of `fubiniPoly n` in any commutative ring $R$. -/
theorem aeval_fubiniPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (fubiniPoly n) =
      ∑ k ∈ Finset.Icc 1 n, (k.factorial * n.stirlingSecond k : R) * x ^ k := by
  rw [fubiniPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [zsmul_eq_mul]

/-- The $n$-th signed ordered Bell polynomial
$F_n^-(X) = \sum_{k=1}^n (-1)^{n - k} k!\, S(n, k)\, X^k \in \mathbb{Z}[X]$. -/
noncomputable def signedFubiniPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (n - k) * (k.factorial * n.stirlingSecond k : ℤ)) • X ^ k

/-- Definitional unfolding of `signedFubiniPoly`. -/
theorem signedFubiniPoly_def (n : ℕ) :
    signedFubiniPoly n =
      ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℤ) ^ (n - k) * (k.factorial * n.stirlingSecond k : ℤ)) • X ^ k := by rfl

@[simp] theorem signedFubiniPoly_zero : signedFubiniPoly 0 = 0 := by simp [signedFubiniPoly_def]

@[simp, grind =]
theorem coeff_signedFubiniPoly (n k : ℕ) :
    (signedFubiniPoly n).coeff k =
      if 1 ≤ k ∧ k ≤ n then
        (-1 : ℤ) ^ (n - k) * (k.factorial * n.stirlingSecond k : ℤ)
      else 0 := by
  rw [signedFubiniPoly_def, finsetSum_coeff]
  simp only [smul_eq_C_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact ite_eq_right hjk.symm
    · intro hk_mem
      exact absurd (Finset.mem_Icc.mpr hk) hk_mem
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
    rintro rfl
    exact hk (Finset.mem_Icc.mp hj)

/-- Evaluating `signedFubiniPoly n` at $1$ yields `signedOrderedBell n`. -/
theorem eval_one_signedFubiniPoly (n : ℕ) :
    (signedFubiniPoly n).eval 1 = signedOrderedBell n := by
  rw [signedFubiniPoly_def, signedOrderedBell_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Evaluation of `signedFubiniPoly n` in any commutative ring $R$. -/
theorem aeval_signedFubiniPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (signedFubiniPoly n) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (n - k) * (k.factorial * n.stirlingSecond k : R) * x ^ k := by
  rw [signedFubiniPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [zsmul_eq_mul, mul_assoc]

/-- Parity relation $F_n^-(x) = (-1)^n F_n(-x)$ between signed and standard ordered Bell
polynomials over any commutative ring $R$. -/
theorem aeval_signedFubiniPoly_eq_neg_one_pow_mul {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (signedFubiniPoly n) = (-1 : R) ^ n * aeval (-x) (fubiniPoly n) := by
  rw [aeval_signedFubiniPoly, aeval_fubiniPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hneg : (-x) ^ k = (-1 : R) ^ k * x ^ k := by rw [neg_pow', mul_comm]
  have hpow : (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
    have hn : n + k = (n - k) + 2 * k := by omega
    rw [← pow_add, hn, pow_add, pow_mul]
    simp
  rw [hneg]
  calc
    (-1 : R) ^ (n - k) * ((k.factorial : R) * (n.stirlingSecond k : R)) * x ^ k
        = ((-1 : R) ^ n * (-1 : R) ^ k) *
            ((k.factorial : R) * (n.stirlingSecond k : R)) * x ^ k := by
          rw [hpow]
    _ = (-1 : R) ^ n * ((k.factorial : R) * (n.stirlingSecond k : R) * ((-1 : R) ^ k * x ^ k)) := by
          ring

/-- The reduced ordered Bell polynomial
$f_n(X) = \sum_{k=1}^n k!\, S(n, k)\, X^{k - 1} \in \mathbb{Z}[X]$ satisfying $X f_n(X) = F_n(X)$.
-/
noncomputable def reducedFubiniPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 n, (k.factorial * n.stirlingSecond k : ℤ) • X ^ (k - 1)

/-- Definitional unfolding of `reducedFubiniPoly`. -/
theorem reducedFubiniPoly_def (n : ℕ) :
    reducedFubiniPoly n =
      ∑ k ∈ Finset.Icc 1 n, (k.factorial * n.stirlingSecond k : ℤ) • X ^ (k - 1) := by rfl

@[simp] theorem reducedFubiniPoly_zero : reducedFubiniPoly 0 = 0 := by simp [reducedFubiniPoly_def]

@[simp]
theorem reducedFubiniPoly_one : reducedFubiniPoly 1 = 1 := by
  simp [reducedFubiniPoly_def, Nat.stirlingSecond_self]

@[simp, grind =]
theorem coeff_reducedFubiniPoly (n k : ℕ) :
    (reducedFubiniPoly n).coeff k =
      ((k + 1).factorial * n.stirlingSecond (k + 1) : ℤ) := by
  rw [reducedFubiniPoly_def, finsetSum_coeff]
  simp only [smul_eq_C_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k + 1 ≤ n
  · rw [Finset.sum_eq_single (k + 1)]
    · simp
    · intro j hj hjk
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact ite_eq_right (by omega)
    · intro hk_mem
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, hkn⟩) hk_mem
  · have hzero : n.stirlingSecond (k + 1) = 0 :=
      Nat.stirlingSecond_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
    obtain ⟨hj1, hj_le⟩ := Finset.mem_Icc.mp hj
    omega

@[simp]
theorem X_mul_reducedFubiniPoly (n : ℕ) :
    X * reducedFubiniPoly n = fubiniPoly n := by
  rw [reducedFubiniPoly_def, fubiniPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpow : (X : ℤ[X]) * X ^ (k - 1) = X ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  rw [mul_smul_comm, hpow]

/-- Evaluation of `reducedFubiniPoly n` in any commutative ring $R$. -/
theorem aeval_reducedFubiniPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (reducedFubiniPoly n) =
      ∑ k ∈ Finset.Icc 1 n, (k.factorial * n.stirlingSecond k : R) * x ^ (k - 1) := by
  rw [reducedFubiniPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [zsmul_eq_mul]

/-! ### 3. Differential recurrence and Tanny–Kellner reciprocity -/

/-- Differential recurrence $\frac{\mathrm{d}}{\mathrm{d}X}(X (1 + X) f_n(X)) = f_{n + 1}(X)$ in
$\mathbb{Z}[X]$ for every $n \ge 1$. -/
theorem derivative_mul_reducedFubiniPoly {n : ℕ} (hn : 1 ≤ n) :
    derivative (X * (1 + X) * reducedFubiniPoly n) = reducedFubiniPoly (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext k
  have hexpand :
      X * (1 + X) * reducedFubiniPoly (m + 1) =
        X * reducedFubiniPoly (m + 1) + X ^ 2 * reducedFubiniPoly (m + 1) := by
    ring
  rw [hexpand, coeff_derivative, coeff_add, coeff_reducedFubiniPoly]
  cases k with
  | zero =>
    rw [coeff_X_mul, show (0 + 1 : ℕ) = 0 + 1 from rfl]
    have hx2 : (X ^ 2 * reducedFubiniPoly (m + 1)).coeff 1 = 0 := by
      rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
    rw [hx2, add_zero, coeff_reducedFubiniPoly]
    simp [Nat.stirlingSecond_one_right]
  | succ j =>
    have hx1 :
        (X * reducedFubiniPoly (m + 1)).coeff (j + 1 + 1) =
          (reducedFubiniPoly (m + 1)).coeff (j + 1) :=
      coeff_X_mul _ _
    have hx2 :
        (X ^ 2 * reducedFubiniPoly (m + 1)).coeff (j + 1 + 1) =
          (reducedFubiniPoly (m + 1)).coeff j := by
      rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul]
    rw [hx1, hx2, coeff_reducedFubiniPoly, coeff_reducedFubiniPoly,
      Nat.stirlingSecond_succ_succ (m + 1) (j + 1), Nat.factorial_succ (j + 1)]
    push_cast
    ring

/-- **Tanny–Kellner reciprocity**: for every $n \ge 1$, the reduced ordered Bell polynomial
satisfies $f_n(-1 - X) = (-1)^{n - 1} f_n(X)$ in $\mathbb{Z}[X]$. -/
theorem comp_neg_one_sub_X_reducedFubiniPoly {n : ℕ} (hn : 1 ≤ n) :
    (reducedFubiniPoly n).comp (-1 - X) = (-1 : ℤ) ^ (n - 1) • reducedFubiniPoly n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [show m + 1 + 1 - 1 = m + 1 by omega, ← derivative_mul_reducedFubiniPoly hm1]
    set p : ℤ[X] := X * (1 + X) * reducedFubiniPoly (m + 1)
    have hcomp_deriv :
        derivative (p.comp (-1 - X)) = -(derivative p).comp (-1 - X) := by
      rw [derivative_comp]
      have hd : derivative (-1 - X : ℤ[X]) = -1 := by
        rw [derivative_sub, derivative_neg, derivative_one, derivative_X, neg_zero, zero_sub]
      rw [hd, neg_one_mul]
    have hp_comp : p.comp (-1 - X) = (-1 : ℤ) ^ m • p := by
      dsimp [p]
      rw [mul_comp, mul_comp, add_comp, one_comp, X_comp, ih (Nat.succ_pos m)]
      simp only [Nat.add_sub_cancel, smul_eq_C_mul]
      ring
    have hlhs : (derivative p).comp (-1 - X) = -derivative (p.comp (-1 - X)) := by
      rw [hcomp_deriv, neg_neg]
    rw [hlhs, hp_comp, derivative_smul, pow_succ, mul_neg, mul_one, neg_smul]

/-- Pointwise **Tanny–Kellner reciprocity** $f_n(-1 - x) = (-1)^{n - 1} f_n(x)$ for $n \ge 1$ over
any commutative ring $R$. -/
theorem aeval_neg_one_sub_reducedFubiniPoly {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (x : R) :
    aeval (-1 - x) (reducedFubiniPoly n) = (-1 : R) ^ (n - 1) * aeval x (reducedFubiniPoly n) := by
  have hx : (-1 - x : R) = aeval x (-1 - X : ℤ[X]) := by simp
  rw [hx, ← aeval_comp, comp_neg_one_sub_X_reducedFubiniPoly hn, map_zsmul, zsmul_eq_mul]
  simp


end OrderedBellPoly

end Papers.arxiv_2610_13864
