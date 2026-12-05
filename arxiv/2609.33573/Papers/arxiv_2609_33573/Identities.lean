module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa,
   "$k$-Fibonacci and $k$-Lucas numbers with the Hölder inequality", arXiv:2609.33573,
   https://arxiv.org/abs/2609.33573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Sum and Linear Identities for $k$-Fibonacci and $k$-Lucas Sequences

This module formalizes the definitions, characteristic-root Binet representations, monotonicity
properties, quadratic telescoping identities, cross-family product formula, and linear parity-sum
identities for the one-parameter families of $k$-Fibonacci numbers $(F_{k,n})_{n \ge 0}$ and
$k$-Lucas numbers $(L_{k,n})_{n \ge 0}$ from Herbert Batte and Prosper Kaggwa,
*"$k$-Fibonacci and $k$-Lucas numbers with the Hölder inequality"* (`arXiv:2609.33573`).

For a positive integer parameter $k \ge 1$, the sequences are defined by
$$F_{k,0} = 0,\quad F_{k,1} = 1,\quad F_{k,n+2} = k F_{k,n+1} + F_{k,n}$$
and
$$L_{k,0} = 2,\quad L_{k,1} = k,\quad L_{k,n+2} = k L_{k,n+1} + L_{k,n},$$
recovering the classical Fibonacci and Lucas numbers at $k = 1$ and the Pell and Pell–Lucas
numbers at $k = 2$, and agreeing over any commutative ring with the Lucas sequences
$U_n(k, -1)$ and $V_n(k, -1)$ as well as evaluations of the Fibonacci and Lucas polynomials at $k$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_33573.kFib`, `Papers.arxiv_2609_33573.kLucas`: recursive definitions of
  the $k$-Fibonacci and $k$-Lucas sequences on `ℕ`, together with base evaluations, positivity and
  lower bounds (`kFib_pos`, `kLucas_pos`, `one_le_kLucas`, `le_kLucas_of_one_le`), and bridges to
  `Nat.fib`, `Nat.lucas`, `Nat.pell`, `Nat.pellLucas`, `LucasSequence.lucasU`,
  `LucasSequence.lucasV`, `Polynomial.fibonacciPoly`, and `Polynomial.lucasPoly`.
* `Papers.arxiv_2609_33573.sigmaOne`, `Papers.arxiv_2609_33573.sigmaTwo`: characteristic roots
  $\sigma_{1,2} = (k \pm \sqrt{k^2 + 4}) / 2$, Vieta relations, root location `root_bounds`
  ($-1 < \sigma_2 < 0 < 1 < \sigma_1$), and real Binet formulas `kFib_real_eq_binet` and
  `kLucas_real_eq_binet`.
* `Papers.arxiv_2609_33573.kLucasSqSum`, `Papers.arxiv_2609_33573.kLucasAdjSum`: closed-form
  quantities $D_k(n)$ and $P_k(n)$ for the quadratic and adjacent-product $k$-Lucas sums, together
  with positivity and growth bounds (`kLucasSqSum_pos`, `natCast_le_kLucasSqSum`,
  `kLucasAdjSum_pos`).
* `Papers.arxiv_2609_33573.kLucas_succ_sub_pred_int`,
  `Papers.arxiv_2609_33573.kFib_succ_sub_pred_int`,
  `Papers.arxiv_2609_33573.kLucas_sq_eq_int`,
  `Papers.arxiv_2609_33573.kLucas_mul_succ_eq_int`,
  `Papers.arxiv_2609_33573.strictMonoOn_kLucas`,
  `Papers.arxiv_2609_33573.strictMonoOn_kLucas_mul_succ`: two-step difference identities, index
  doubling for $L_{k,m}^2$ and $L_{k,i} L_{k,i+1}$, and strict monotonicity on $\{i \in \mathbb{N}
  \mid 1 \le i\}$ (with sharpness witness `kLucas_one_one_lt_zero` at $i = 0, k = 1$).
* `Papers.arxiv_2609_33573.sum_kLucas_sq_eq`, `Papers.arxiv_2609_33573.sum_kFib_sq_eq`,
  `Papers.arxiv_2609_33573.sum_kLucas_mul_succ_eq`,
  `Papers.arxiv_2609_33573.kFib_mul_kLucas_eq`,
  `Papers.arxiv_2609_33573.k_fib_lucas_identities`: closed-form quadratic sums, adjacent-product
  sum, cross-family duplication formula $F_{k,i} L_{k,i} = F_{k,2i}$, and their classical $k = 1$
  specializations.
* `Papers.arxiv_2609_33573.sum_kFib_eq`, `Papers.arxiv_2609_33573.sum_kLucas_eq`,
  `Papers.arxiv_2609_33573.sum_kFib_odd_eq`, `Papers.arxiv_2609_33573.sum_kFib_even_eq`,
  `Papers.arxiv_2609_33573.sum_kLucas_odd_eq`, `Papers.arxiv_2609_33573.sum_kLucas_even_eq`,
  `Papers.arxiv_2609_33573.further_k_fib_lucas_identities`: linear full, odd-index, and
  even-index telescoping sum identities and their classical $k = 1$ specializations.

## Source correspondence

* Section 1.1:
  * Recurrences and Binet formulas: `kFib`, `kLucas`, `sigmaOne`, `sigmaTwo`,
    `kFib_real_eq_binet`, `kLucas_real_eq_binet`, `kFib_one_left`, `kLucas_one_left`,
    `kFib_two_left`, `kLucas_two_left`, `cast_kFib_eq_lucasU`, `cast_kLucas_eq_lucasV`,
    `cast_kFib_eq_eval_fibonacciPoly`, `cast_kLucas_eq_eval_lucasPoly`.
  * Equation `\eqref{eq:fib-identities}`: `sum_fib_sq_eq`, `sum_fib_mul_succ_eq`.
* Section 1.2 & Section 3.1:
  * Definitions of $D_k(n)$ and $P_k(n)$ (line 116): `kLucasSqSum`, `kLucasAdjSum`.
  * Theorem 1.1: `sum_kLucas_sq_eq`, `sum_kFib_sq_eq`,
    `sum_kLucas_mul_succ_eq`, `kFib_mul_kLucas_eq`, `kFib_mul_kLucas_eq_real`,
    `k_fib_lucas_identities`, `kLucasSqSum_one`, `kLucasAdjSum_one`, `sum_lucas_sq_eq`,
    `sum_fib_sq_eq`, `sum_lucas_mul_succ_eq`, `fib_mul_lucas_eq`.
* Section 2.1:
  * Root bounds (line 221): `sigmaOne_add_sigmaTwo`, `sigmaOne_mul_sigmaTwo`,
    `sigmaOne_sub_sigmaTwo`, `sigmaOne_sub_sigmaTwo_pos`, `root_bounds`.
  * Lemma 2.1: `kLucas_succ_sub_pred_int`, `kLucas_succ_sub_pred_real`,
    `kFib_succ_sub_pred_int`, `kFib_succ_sub_pred_real`.
  * Lemma 2.2: `kLucas_sq_eq_int`, `kLucas_sq_eq_real`.
  * Lemma 2.3: `kLucas_mul_succ_eq_int`, `kLucas_mul_succ_eq_real`.
  * Lemma 2.4: `kLucas_lt_succ`, `strictMonoOn_kLucas`,
    `strictMonoOn_kLucas_real`, `kLucas_mul_succ_lt`, `strictMonoOn_kLucas_mul_succ`,
    `strictMonoOn_kLucas_mul_succ_real`, `kLucas_one_one_lt_zero`.
* Section 4.2:
  * Theorem 4.1 (`\label{thm:further}`, `\eqref{eq:sumF}`–`\eqref{eq:sumLeven}`):
    `sum_kFib_eq`, `sum_kLucas_eq`, `sum_kFib_odd_eq`, `sum_kFib_even_eq`, `sum_kLucas_odd_eq`,
    `sum_kLucas_even_eq`, `further_k_fib_lucas_identities`, `sum_fib_eq`, `sum_lucas_eq`,
    `sum_fib_odd_eq`, `sum_fib_even_eq`, `sum_lucas_odd_eq`, `sum_lucas_even_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33573

/-! ### 1. $k$-Fibonacci and $k$-Lucas sequences -/

/-- The $k$-Fibonacci sequence $(F_{k,n})_{n \ge 0}$, defined recursively by $F_{k,0} = 0$,
$F_{k,1} = 1$, and $F_{k,n+2} = k F_{k,n+1} + F_{k,n}$. -/
def kFib (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => k * kFib k (n + 1) + kFib k n

/-- The $k$-Lucas sequence $(L_{k,n})_{n \ge 0}$, defined recursively by $L_{k,0} = 2$,
$L_{k,1} = k$, and $L_{k,n+2} = k L_{k,n+1} + L_{k,n}$. -/
def kLucas (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => k
  | n + 2 => k * kLucas k (n + 1) + kLucas k n

/-- Explicit recursive unfolding equation for `kFib`. -/
theorem kFib_def (k n : ℕ) :
    kFib k n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => k * kFib k (n + 1) + kFib k n := by
  rcases n with _ | _ | _ <;> rfl

/-- Initial value $F_{k,0} = 0$. -/
@[simp, grind =]
theorem kFib_zero (k : ℕ) : kFib k 0 = 0 := by rfl

/-- Initial value $F_{k,1} = 1$. -/
@[simp, grind =]
theorem kFib_one (k : ℕ) : kFib k 1 = 1 := by rfl

/-- Two-step recurrence $F_{k,n+2} = k F_{k,n+1} + F_{k,n}$ for the $k$-Fibonacci sequence. -/
@[simp, grind =]
theorem kFib_add_two (k n : ℕ) : kFib k (n + 2) = k * kFib k (n + 1) + kFib k n := by rfl

/-- Evaluation $F_{k,2} = k$. -/
theorem kFib_two (k : ℕ) : kFib k 2 = k := by
  simp

/-- Evaluation $F_{k,3} = k^2 + 1$. -/
theorem kFib_three (k : ℕ) : kFib k 3 = k ^ 2 + 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, kFib_add_two, kFib_two, kFib_one, sq]

/-- Explicit recursive unfolding equation for `kLucas`. -/
theorem kLucas_def (k n : ℕ) :
    kLucas k n = match n with
      | 0 => 2
      | 1 => k
      | n + 2 => k * kLucas k (n + 1) + kLucas k n := by
  rcases n with _ | _ | _ <;> rfl

/-- Initial value $L_{k,0} = 2$. -/
@[simp, grind =]
theorem kLucas_zero (k : ℕ) : kLucas k 0 = 2 := by rfl

/-- Initial value $L_{k,1} = k$. -/
@[simp, grind =]
theorem kLucas_one (k : ℕ) : kLucas k 1 = k := by rfl

/-- Two-step recurrence $L_{k,n+2} = k L_{k,n+1} + L_{k,n}$ for the $k$-Lucas sequence. -/
@[simp, grind =]
theorem kLucas_add_two (k n : ℕ) : kLucas k (n + 2) = k * kLucas k (n + 1) + kLucas k n := by rfl

/-- Evaluation $L_{k,2} = k^2 + 2$. -/
theorem kLucas_two (k : ℕ) : kLucas k 2 = k ^ 2 + 2 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, kLucas_add_two, kLucas_one, kLucas_zero, sq]

/-- Evaluation $L_{k,3} = k^3 + 3k$. -/
theorem kLucas_three (k : ℕ) : kLucas k 3 = k ^ 3 + 3 * k := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, kLucas_add_two, kLucas_two, kLucas_one]
  ring

/-- Every $k$-Fibonacci number $F_{k,n}$ with $k \ge 1$ and $n \ge 1$ is strictly positive. -/
theorem kFib_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < kFib k n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more m _ ih1 =>
    rw [kFib_add_two]
    have h1 : 0 < kFib k (m + 1) := ih1 (Nat.le_add_left 1 m)
    exact Nat.add_pos_left (Nat.mul_pos hk h1) (kFib k m)

/-- Every $k$-Lucas number $L_{k,n}$ with $k \ge 1$ is strictly positive. -/
theorem kLucas_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 < kLucas k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; omega
  | more m ih0 _ =>
    rw [kLucas_add_two]
    exact Nat.add_pos_right _ ih0

/-- Every $k$-Lucas number $L_{k,n}$ with $k \ge 1$ is at least $1$. -/
theorem one_le_kLucas {k n : ℕ} (hk : 1 ≤ k) : 1 ≤ kLucas k n :=
  kLucas_pos hk n

/-- For $k \ge 1$ and $i \ge 1$, the $k$-Lucas sequence satisfies $k \le L_{k,i}$. -/
theorem le_kLucas_of_one_le {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) : k ≤ kLucas k i := by
  rcases i with _ | _ | m
  · omega
  · simp
  · rw [kLucas_add_two]
    have h1 : k ≤ k * kLucas k (m + 1) := Nat.le_mul_of_pos_right k (kLucas_pos hk (m + 1))
    omega

/-- At $k = 1$, the $k$-Fibonacci sequence coincides with the ordinary Fibonacci sequence
`Nat.fib`. -/
@[simp]
theorem kFib_one_left (n : ℕ) : kFib 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kFib_add_two, one_mul, ih1, ih0, Nat.fib_add_two, add_comm]

/-- At $k = 1$, the $k$-Lucas sequence coincides with the ordinary companion Lucas sequence
`Nat.lucas`. -/
@[simp]
theorem kLucas_one_left (n : ℕ) : kLucas 1 n = Nat.lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kLucas_add_two, one_mul, ih1, ih0, Nat.lucas_add_two, add_comm]

/-- At $k = 2$, the $k$-Fibonacci sequence coincides with the Pell sequence `Nat.pell`. -/
@[simp]
theorem kFib_two_left (n : ℕ) : kFib 2 n = Nat.pell n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kFib_add_two, ih1, ih0, Nat.pell_add_two]

/-- At $k = 2$, the $k$-Lucas sequence coincides with the companion Pell–Lucas sequence
`Nat.pellLucas`. -/
@[simp]
theorem kLucas_two_left (n : ℕ) : kLucas 2 n = Nat.pellLucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kLucas_add_two, ih1, ih0, Nat.pellLucas_add_two]

local notation "LucasSequence.lucasU" => LinearRecurrence.lucasU
local notation "LucasSequence.lucasV" => LinearRecurrence.lucasV

/-- Over any commutative ring `R`, casting `kFib k n` agrees with the Lucas sequence of the first
kind `LucasSequence.lucasU (k : R) (-1) n`. -/
theorem cast_kFib_eq_lucasU {R : Type*} [CommRing R] (k n : ℕ) :
    (kFib k n : R) = LucasSequence.lucasU (k : R) (-1) n := by
  rw [← Polynomial.eval_fibonacciPoly_eq_lucasU]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kFib_add_two, Nat.cast_add, Nat.cast_mul, ih1, ih0, Polynomial.fibonacciPoly_add_two,
      Polynomial.eval_add, (Polynomial.commute_X _).eq, Polynomial.eval_mul_X,
      (Nat.cast_commute k _).eq]

/-- Over any commutative ring `R`, casting `kLucas k n` agrees with the Lucas sequence of the
second kind `LucasSequence.lucasV (k : R) (-1) n`. -/
theorem cast_kLucas_eq_lucasV {R : Type*} [CommRing R] (k n : ℕ) :
    (kLucas k n : R) = LucasSequence.lucasV (k : R) (-1) n := by
  rw [← Polynomial.eval_lucasPoly_eq_lucasV]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kLucas_add_two, Nat.cast_add, Nat.cast_mul, ih1, ih0, Polynomial.lucasPoly_add_two,
      Polynomial.eval_add, (Polynomial.commute_X _).eq, Polynomial.eval_mul_X,
      (Nat.cast_commute k _).eq]

/-- Over any semiring `R`, casting `kFib k n` equals the evaluation of the $n$-th Fibonacci
polynomial `Polynomial.fibonacciPoly R n` at `(k : R)`. -/
theorem cast_kFib_eq_eval_fibonacciPoly {R : Type*} [Semiring R] (k n : ℕ) :
    (kFib k n : R) = (Polynomial.fibonacciPoly R n).eval (k : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kFib_add_two, Nat.cast_add, Nat.cast_mul, ih1, ih0, Polynomial.fibonacciPoly_add_two,
      Polynomial.eval_add, (Polynomial.commute_X _).eq, Polynomial.eval_mul_X,
      (Nat.cast_commute k _).eq]

/-- Over any semiring `R`, casting `kLucas k n` equals the evaluation of the $n$-th Lucas
polynomial `Polynomial.lucasPoly R n` at `(k : R)`. -/
theorem cast_kLucas_eq_eval_lucasPoly {R : Type*} [Semiring R] (k n : ℕ) :
    (kLucas k n : R) = (Polynomial.lucasPoly R n).eval (k : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [kLucas_add_two, Nat.cast_add, Nat.cast_mul, ih1, ih0, Polynomial.lucasPoly_add_two,
      Polynomial.eval_add, (Polynomial.commute_X _).eq, Polynomial.eval_mul_X,
      (Nat.cast_commute k _).eq]

/-! ### 2. Characteristic roots and Binet formulas -/

/-- Dominant characteristic root $\sigma_1 = (k + \sqrt{k^2 + 4}) / 2$ of $X^2 - k X - 1$. -/
noncomputable def sigmaOne (k : ℕ) : ℝ :=
  ((k : ℝ) + √((k : ℝ) ^ 2 + 4)) / 2

/-- Conjugate characteristic root $\sigma_2 = (k - \sqrt{k^2 + 4}) / 2$ of $X^2 - k X - 1$. -/
noncomputable def sigmaTwo (k : ℕ) : ℝ :=
  ((k : ℝ) - √((k : ℝ) ^ 2 + 4)) / 2

/-- Explicit formula for `sigmaOne`. -/
theorem sigmaOne_def (k : ℕ) : sigmaOne k = ((k : ℝ) + √((k : ℝ) ^ 2 + 4)) / 2 := by rfl

/-- Explicit formula for `sigmaTwo`. -/
theorem sigmaTwo_def (k : ℕ) : sigmaTwo k = ((k : ℝ) - √((k : ℝ) ^ 2 + 4)) / 2 := by rfl

/-- Vieta sum relation $\sigma_1 + \sigma_2 = k$. -/
theorem sigmaOne_add_sigmaTwo (k : ℕ) : sigmaOne k + sigmaTwo k = (k : ℝ) := by
  rw [sigmaOne_def, sigmaTwo_def]
  ring

/-- Vieta product relation $\sigma_1 \sigma_2 = -1$. -/
theorem sigmaOne_mul_sigmaTwo (k : ℕ) : sigmaOne k * sigmaTwo k = -1 := by
  rw [sigmaOne_def, sigmaTwo_def]
  have hsq : √((k : ℝ) ^ 2 + 4) ^ 2 = (k : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  linear_combination -hsq / 4

/-- Root difference $\sigma_1 - \sigma_2 = \sqrt{k^2 + 4}$. -/
theorem sigmaOne_sub_sigmaTwo (k : ℕ) : sigmaOne k - sigmaTwo k = √((k : ℝ) ^ 2 + 4) := by
  rw [sigmaOne_def, sigmaTwo_def]
  ring

/-- Strict positivity $\sigma_1 - \sigma_2 > 0$ of the characteristic root gap. -/
theorem sigmaOne_sub_sigmaTwo_pos (k : ℕ) : 0 < sigmaOne k - sigmaTwo k := by
  rw [sigmaOne_sub_sigmaTwo]
  positivity

/-- For every integer $k \ge 1$, the characteristic roots satisfy
$-1 < \sigma_2 < 0 < 1 < \sigma_1$. -/
theorem root_bounds {k : ℕ} (hk : 1 ≤ k) :
    -1 < sigmaTwo k ∧ sigmaTwo k < 0 ∧ 1 < sigmaOne k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpos : 0 ≤ (k : ℝ) ^ 2 + 4 := by positivity
  have hlt_s : (k : ℝ) < √((k : ℝ) ^ 2 + 4) := by
    nlinarith [Real.sq_sqrt hpos, Real.sqrt_nonneg ((k : ℝ) ^ 2 + 4)]
  have hs_lt : √((k : ℝ) ^ 2 + 4) < (k : ℝ) + 2 := by
    nlinarith [Real.sq_sqrt hpos, Real.sqrt_nonneg ((k : ℝ) ^ 2 + 4)]
  rw [sigmaOne_def, sigmaTwo_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Binet formula $F_{k,n} = (\sigma_1^n - \sigma_2^n) / (\sigma_1 - \sigma_2)$ for the
$k$-Fibonacci numbers over `ℝ`. -/
theorem kFib_real_eq_binet (k n : ℕ) :
    (kFib k n : ℝ) = (sigmaOne k ^ n - sigmaTwo k ^ n) / (sigmaOne k - sigmaTwo k) := by
  have hsub : (sigmaOne k - sigmaTwo k) * (kFib k n : ℝ) = sigmaOne k ^ n - sigmaTwo k ^ n := by
    have h1 : sigmaOne k ^ 2 = (k : ℝ) * sigmaOne k + 1 := by
      have hs := sigmaOne_add_sigmaTwo k
      have hp := sigmaOne_mul_sigmaTwo k
      linear_combination sigmaOne k * hs - hp
    have h2 : sigmaTwo k ^ 2 = (k : ℝ) * sigmaTwo k + 1 := by
      have hs := sigmaOne_add_sigmaTwo k
      have hp := sigmaOne_mul_sigmaTwo k
      linear_combination sigmaTwo k * hs - hp
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more m ih0 ih1 =>
      rw [kFib_add_two, Nat.cast_add, Nat.cast_mul]
      have hlin : (sigmaOne k - sigmaTwo k) *
            ((k : ℝ) * (kFib k (m + 1) : ℝ) + (kFib k m : ℝ)) =
          (k : ℝ) * (sigmaOne k ^ (m + 1) - sigmaTwo k ^ (m + 1)) +
            (sigmaOne k ^ m - sigmaTwo k ^ m) := by
        linear_combination (k : ℝ) * ih1 + ih0
      rw [hlin, show m + 2 = m + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_succ]
      linear_combination -sigmaOne k ^ m * h1 + sigmaTwo k ^ m * h2
  have hne : sigmaOne k - sigmaTwo k ≠ 0 := (sigmaOne_sub_sigmaTwo_pos k).ne'
  exact eq_div_of_mul_eq hne (by linarith)

/-- Binet formula $L_{k,n} = \sigma_1^n + \sigma_2^n$ for the $k$-Lucas numbers over `ℝ`. -/
theorem kLucas_real_eq_binet (k n : ℕ) :
    (kLucas k n : ℝ) = sigmaOne k ^ n + sigmaTwo k ^ n := by
  have h1 : sigmaOne k ^ 2 = (k : ℝ) * sigmaOne k + 1 := by
    have hs := sigmaOne_add_sigmaTwo k
    have hp := sigmaOne_mul_sigmaTwo k
    linear_combination sigmaOne k * hs - hp
  have h2 : sigmaTwo k ^ 2 = (k : ℝ) * sigmaTwo k + 1 := by
    have hs := sigmaOne_add_sigmaTwo k
    have hp := sigmaOne_mul_sigmaTwo k
    linear_combination sigmaTwo k * hs - hp
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp [sigmaOne_add_sigmaTwo]
  | more m ih0 ih1 =>
    rw [kLucas_add_two, Nat.cast_add, Nat.cast_mul, ih1, ih0,
      show m + 2 = m + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_succ]
    linear_combination -sigmaOne k ^ m * h1 - sigmaTwo k ^ m * h2

/-! ### 3. Closed-form quantities $D_k(n)$ and $P_k(n)$ -/

/-- Closed-form expression $D_k(n) = (L_{k,n} L_{k,n+1} - 2k) / k$ for the sum of squares
$\sum_{i=1}^n L_{k,i}^2$. -/
noncomputable def kLucasSqSum (k n : ℕ) : ℝ :=
  ((kLucas k n : ℝ) * (kLucas k (n + 1) : ℝ) - 2 * (k : ℝ)) / (k : ℝ)

/-- Closed-form expression
$P_k(n) = L_{k,n+1}^2 / k - k + ((-1)^n - 1)(2 / k + k / 2)$ for the sum of adjacent products
$\sum_{i=1}^n L_{k,i} L_{k,i+1}$. -/
noncomputable def kLucasAdjSum (k n : ℕ) : ℝ :=
  (kLucas k (n + 1) : ℝ) ^ 2 / (k : ℝ) - (k : ℝ) +
    ((-1 : ℝ) ^ n - 1) * (2 / (k : ℝ) + (k : ℝ) / 2)

/-- Explicit defining formula for `kLucasSqSum`. -/
theorem kLucasSqSum_def (k n : ℕ) :
    kLucasSqSum k n = ((kLucas k n : ℝ) * (kLucas k (n + 1) : ℝ) - 2 * (k : ℝ)) / (k : ℝ) := by
  rfl

/-- Explicit defining formula for `kLucasAdjSum`. -/
theorem kLucasAdjSum_def (k n : ℕ) :
    kLucasAdjSum k n =
      (kLucas k (n + 1) : ℝ) ^ 2 / (k : ℝ) - (k : ℝ) +
        ((-1 : ℝ) ^ n - 1) * (2 / (k : ℝ) + (k : ℝ) / 2) := by
  rfl

/-! ### 4. Step, doubling, product, and monotonicity lemmas -/

/-- Two-step difference identity $L_{k,i+1} - L_{k,i-1} = k L_{k,i}$ over `ℤ` for $i \ge 1$. -/
theorem kLucas_succ_sub_pred_int {k i : ℕ} (hi : 1 ≤ i) :
    (kLucas k (i + 1) : ℤ) - (kLucas k (i - 1) : ℤ) = (k : ℤ) * (kLucas k i : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl, kLucas_add_two]
  push_cast
  ring

/-- Two-step difference identity $L_{k,i+1} - L_{k,i-1} = k L_{k,i}$ over `ℝ` for $i \ge 1$. -/
theorem kLucas_succ_sub_pred_real {k i : ℕ} (hi : 1 ≤ i) :
    (kLucas k (i + 1) : ℝ) - (kLucas k (i - 1) : ℝ) = (k : ℝ) * (kLucas k i : ℝ) := by
  exact_mod_cast kLucas_succ_sub_pred_int hi

/-- Two-step difference identity $F_{k,i+1} - F_{k,i-1} = k F_{k,i}$ over `ℤ` for $i \ge 1$. -/
theorem kFib_succ_sub_pred_int {k i : ℕ} (hi : 1 ≤ i) :
    (kFib k (i + 1) : ℤ) - (kFib k (i - 1) : ℤ) = (k : ℤ) * (kFib k i : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl, kFib_add_two]
  push_cast
  ring

/-- Two-step difference identity $F_{k,i+1} - F_{k,i-1} = k F_{k,i}$ over `ℝ` for $i \ge 1$. -/
theorem kFib_succ_sub_pred_real {k i : ℕ} (hi : 1 ≤ i) :
    (kFib k (i + 1) : ℝ) - (kFib k (i - 1) : ℝ) = (k : ℝ) * (kFib k i : ℝ) := by
  exact_mod_cast kFib_succ_sub_pred_int hi

/-- Square-to-double-index identity $L_{k,m}^2 = L_{k,2m} + 2(-1)^m$ over `ℤ`. -/
theorem kLucas_sq_eq_int (k m : ℕ) :
    (kLucas k m : ℤ) ^ 2 = (kLucas k (2 * m) : ℤ) + 2 * (-1 : ℤ) ^ m := by
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  rw [kLucas_real_eq_binet, kLucas_real_eq_binet, ← sigmaOne_mul_sigmaTwo k,
    mul_comm 2 m, pow_mul, pow_mul, mul_pow]
  ring

/-- Square-to-double-index identity $L_{k,m}^2 = L_{k,2m} + 2(-1)^m$ over `ℝ`. -/
theorem kLucas_sq_eq_real (k m : ℕ) :
    (kLucas k m : ℝ) ^ 2 = (kLucas k (2 * m) : ℝ) + 2 * (-1 : ℝ) ^ m := by
  exact_mod_cast kLucas_sq_eq_int k m

/-- Adjacent-product identity $L_{k,i} L_{k,i+1} = L_{k,2i+1} + k(-1)^i$ over `ℤ`. -/
theorem kLucas_mul_succ_eq_int (k i : ℕ) :
    (kLucas k i : ℤ) * (kLucas k (i + 1) : ℤ) =
      (kLucas k (2 * i + 1) : ℤ) + (k : ℤ) * (-1 : ℤ) ^ i := by
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  rw [kLucas_real_eq_binet, kLucas_real_eq_binet, kLucas_real_eq_binet,
    ← sigmaOne_add_sigmaTwo k, ← sigmaOne_mul_sigmaTwo k, mul_comm 2 i]
  simp only [pow_add, pow_one, pow_mul, mul_pow]
  ring

/-- Adjacent-product identity $L_{k,i} L_{k,i+1} = L_{k,2i+1} + k(-1)^i$ over `ℝ`. -/
theorem kLucas_mul_succ_eq_real (k i : ℕ) :
    (kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ) =
      (kLucas k (2 * i + 1) : ℝ) + (k : ℝ) * (-1 : ℝ) ^ i := by
  exact_mod_cast kLucas_mul_succ_eq_int k i

/-- For $k \ge 1$ and $i \ge 1$, the $k$-Lucas sequence strictly increases from $i$ to $i + 1$. -/
theorem kLucas_lt_succ {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) : kLucas k i < kLucas k (i + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [show m + 1 + 1 = m + 2 from rfl, kLucas_add_two]
  have hmul : kLucas k (m + 1) ≤ k * kLucas k (m + 1) :=
    Nat.le_mul_of_pos_left (kLucas k (m + 1)) hk
  have hpos : 0 < kLucas k m := kLucas_pos hk m
  omega

/-- For $k \ge 1$, `kLucas k` is strictly increasing on $\{i \in \mathbb{N} \mid 1 \le i\}$. -/
theorem strictMonoOn_kLucas {k : ℕ} (hk : 1 ≤ k) : StrictMonoOn (kLucas k) (Set.Ici 1) := by
  have hmono : StrictMono fun n ↦ kLucas k (n + 1) :=
    strictMono_nat_of_lt_succ fun n ↦ kLucas_lt_succ hk (Nat.le_add_left 1 n)
  intro a ha b hb hab
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  exact hmono (by omega)

/-- For $k \ge 1$, the real-cast sequence $i \mapsto (L_{k,i} : \mathbb{R})$ is strictly increasing
on $\{i \in \mathbb{N} \mid 1 \le i\}$. -/
theorem strictMonoOn_kLucas_real {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun i ↦ (kLucas k i : ℝ)) (Set.Ici 1) :=
  fun _ ha _ hb hab ↦ Nat.cast_lt.mpr (strictMonoOn_kLucas hk ha hb hab)

/-- For $k \ge 1$ and $i \ge 1$, the adjacent $k$-Lucas products satisfy
$L_{k,i} L_{k,i+1} < L_{k,i+1} L_{k,i+2}$. -/
theorem kLucas_mul_succ_lt {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    kLucas k i * kLucas k (i + 1) < kLucas k (i + 1) * kLucas k (i + 2) :=
  Nat.mul_lt_mul'' (kLucas_lt_succ hk hi) (kLucas_lt_succ hk (by omega))

/-- For $k \ge 1$, the adjacent-product sequence $i \mapsto L_{k,i} L_{k,i+1}$ is strictly
increasing on $\{i \in \mathbb{N} \mid 1 \le i\}$. -/
theorem strictMonoOn_kLucas_mul_succ {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun i ↦ kLucas k i * kLucas k (i + 1)) (Set.Ici 1) := by
  have hmono : StrictMono fun n ↦ kLucas k (n + 1) * kLucas k (n + 2) :=
    strictMono_nat_of_lt_succ fun n ↦ kLucas_mul_succ_lt hk (Nat.le_add_left 1 n)
  intro a ha b hb hab
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  exact hmono (by omega)

/-- For $k \ge 1$, the real-cast adjacent-product sequence
$i \mapsto (L_{k,i} : \mathbb{R})(L_{k,i+1} : \mathbb{R})$ is strictly increasing on
$\{i \in \mathbb{N} \mid 1 \le i\}$. -/
theorem strictMonoOn_kLucas_mul_succ_real {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun i ↦ (kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ)) (Set.Ici 1) := by
  intro a ha b hb hab
  simpa only [Nat.cast_mul] using
    (Nat.cast_lt (α := ℝ)).mpr (strictMonoOn_kLucas_mul_succ hk ha hb hab)

/-- Strict monotonicity of `kLucas k` fails at $i = 0$ when $k = 1$, since
$L_{1,1} = 1 < 2 = L_{1,0}$. -/
theorem kLucas_one_one_lt_zero : kLucas 1 1 < kLucas 1 0 := by
  decide

/-! ### 5. Quadratic sums, adjacent-product sum, and cross-family identity -/

private lemma sum_Icc_sub_pred (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (f i - f (i - 1)) = f n - f 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Closed form $\sum_{i=1}^n L_{k,i}^2 = D_k(n) = (L_{k,n} L_{k,n+1} - 2k) / k$ for $k \ge 1$ and
$n \ge 1$. -/
theorem sum_kLucas_sq_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ 2 = kLucasSqSum k n := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ 2 =
        (kLucas k n : ℝ) * (kLucas k (n + 1) : ℝ) - 2 * (k : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kLucas k i : ℝ) ^ 2
        = ∑ i ∈ Finset.Icc 1 n,
            ((kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ) -
              (kLucas k (i - 1) : ℝ) * (kLucas k (i - 1 + 1) : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kLucas_succ_sub_pred_real (k := k) hi1
          rw [Nat.sub_add_cancel hi1]
          linear_combination -(kLucas k i : ℝ) * hstep
      _ = (kLucas k n : ℝ) * (kLucas k (n + 1) : ℝ) -
            (kLucas k 0 : ℝ) * (kLucas k (0 + 1) : ℝ) :=
          sum_Icc_sub_pred (fun i ↦ (kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ)) hn
      _ = (kLucas k n : ℝ) * (kLucas k (n + 1) : ℝ) - 2 * (k : ℝ) := by simp
  rw [kLucasSqSum_def]
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Closed form $\sum_{i=1}^n F_{k,i}^2 = F_{k,n} F_{k,n+1} / k$ for $k \ge 1$ and $n \ge 1$. -/
theorem sum_kFib_sq_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kFib k i : ℝ) ^ 2 =
      (kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kFib k i : ℝ) ^ 2 =
        (kFib k n : ℝ) * (kFib k (n + 1) : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kFib k i : ℝ) ^ 2
        = ∑ i ∈ Finset.Icc 1 n,
            ((kFib k i : ℝ) * (kFib k (i + 1) : ℝ) -
              (kFib k (i - 1) : ℝ) * (kFib k (i - 1 + 1) : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kFib_succ_sub_pred_real (k := k) hi1
          rw [Nat.sub_add_cancel hi1]
          linear_combination -(kFib k i : ℝ) * hstep
      _ = (kFib k n : ℝ) * (kFib k (n + 1) : ℝ) -
            (kFib k 0 : ℝ) * (kFib k (0 + 1) : ℝ) :=
          sum_Icc_sub_pred (fun i ↦ (kFib k i : ℝ) * (kFib k (i + 1) : ℝ)) hn
      _ = (kFib k n : ℝ) * (kFib k (n + 1) : ℝ) := by simp
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Closed form $\sum_{i=1}^n L_{k,i} L_{k,i+1} = P_k(n)$ for $k \ge 1$ and $n \ge 1$. -/
theorem sum_kLucas_mul_succ_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ) = kLucasAdjSum k n := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have halt : ∑ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ i = ((-1 : ℝ) ^ n - 1) / 2 := by
    calc
      ∑ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ i
        = ∑ i ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ i / 2 - (-1 : ℝ) ^ (i - 1) / 2) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hi).1
          rw [Nat.add_sub_cancel, pow_succ]
          ring
      _ = (-1 : ℝ) ^ n / 2 - (-1 : ℝ) ^ 0 / 2 :=
          sum_Icc_sub_pred (fun i ↦ (-1 : ℝ) ^ i / 2) hn
      _ = ((-1 : ℝ) ^ n - 1) / 2 := by ring
  have hodd :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i + 1) : ℝ) =
        (kLucas k (n + 1) : ℝ) ^ 2 + 2 * (-1 : ℝ) ^ n - ((k : ℝ) ^ 2 + 2) := by
    rw [Finset.mul_sum]
    have hsq := kLucas_sq_eq_real k (n + 1)
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_succ (-1 : ℝ) n] at hsq
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kLucas k (2 * i + 1) : ℝ)
        = ∑ i ∈ Finset.Icc 1 n,
            ((kLucas k (2 * i + 2) : ℝ) - (kLucas k (2 * (i - 1) + 2) : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kLucas_succ_sub_pred_real (k := k) (i := 2 * i + 1) (by omega)
          rw [show 2 * i + 1 - 1 = 2 * (i - 1) + 2 by omega] at hstep
          linarith
      _ = (kLucas k (2 * n + 2) : ℝ) - (kLucas k 2 : ℝ) :=
          sum_Icc_sub_pred (fun i ↦ (kLucas k (2 * i + 2) : ℝ)) hn
      _ = (kLucas k (n + 1) : ℝ) ^ 2 + 2 * (-1 : ℝ) ^ n - ((k : ℝ) ^ 2 + 2) := by
          rw [kLucas_two]
          push_cast
          linarith
  have hodd_div :
      ∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i + 1) : ℝ) =
        ((kLucas k (n + 1) : ℝ) ^ 2 + 2 * (-1 : ℝ) ^ n - ((k : ℝ) ^ 2 + 2)) / (k : ℝ) :=
    eq_div_of_mul_eq hk_ne (by linarith)
  calc
    ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ)
      = ∑ i ∈ Finset.Icc 1 n, ((kLucas k (2 * i + 1) : ℝ) + (k : ℝ) * (-1 : ℝ) ^ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ kLucas_mul_succ_eq_real k i
    _ = (∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i + 1) : ℝ)) +
          (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = kLucasAdjSum k n := by
        rw [hodd_div, halt, kLucasAdjSum_def]
        field_simp [hk_ne]
        ring

/-- Cross-family duplication identity $F_{k,i} L_{k,i} = F_{k,2i}$ on `ℕ`. -/
theorem kFib_mul_kLucas_eq (k i : ℕ) : kFib k i * kLucas k i = kFib k (2 * i) := by
  rw [← Nat.cast_inj (R := ℝ)]
  push_cast
  rw [kFib_real_eq_binet, kLucas_real_eq_binet, kFib_real_eq_binet]
  have hne : sigmaOne k - sigmaTwo k ≠ 0 := (sigmaOne_sub_sigmaTwo_pos k).ne'
  field_simp [hne]
  rw [mul_comm 2 i, pow_mul, pow_mul]
  ring

/-- Cross-family duplication identity $F_{k,i} L_{k,i} = F_{k,2i}$ over `ℝ`. -/
theorem kFib_mul_kLucas_eq_real (k i : ℕ) :
    (kFib k i : ℝ) * (kLucas k i : ℝ) = (kFib k (2 * i) : ℝ) := by
  exact_mod_cast kFib_mul_kLucas_eq k i

/-- Combined statement of the four fundamental quadratic, adjacent-product, and cross-family
identities for $k$-Fibonacci and $k$-Lucas numbers ($k \ge 1$, $n \ge 1$). -/
theorem k_fib_lucas_identities {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ 2 = kLucasSqSum k n) ∧
      (∑ i ∈ Finset.Icc 1 n, (kFib k i : ℝ) ^ 2 =
        (kFib k n : ℝ) * (kFib k (n + 1) : ℝ) / (k : ℝ)) ∧
      (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) * (kLucas k (i + 1) : ℝ) = kLucasAdjSum k n) ∧
      (∀ i : ℕ, 1 ≤ i → kFib k i * kLucas k i = kFib k (2 * i)) :=
  ⟨sum_kLucas_sq_eq hk hn, sum_kFib_sq_eq hk hn, sum_kLucas_mul_succ_eq hk hn,
    fun i _ ↦ kFib_mul_kLucas_eq k i⟩

/-- For $k \ge 1$ and $n \ge 1$, the quadratic sum $D_k(n)$ satisfies $(n : \mathbb{R}) \le D_k(n)$.
-/
theorem natCast_le_kLucasSqSum {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n : ℝ) ≤ kLucasSqSum k n := by
  rw [← sum_kLucas_sq_eq hk hn]
  calc
    (n : ℝ) = ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) := by
      simp [Nat.card_Icc, show n + 1 - 1 = n by omega]
    _ ≤ ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : (1 : ℝ) ≤ (kLucas k i : ℝ) := Nat.one_le_cast.mpr (one_le_kLucas hk)
      nlinarith

/-- For $k \ge 1$ and $n \ge 1$, $D_k(n) > 0$. -/
theorem kLucasSqSum_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < kLucasSqSum k n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact lt_of_lt_of_le hn_pos (natCast_le_kLucasSqSum hk hn)

/-- For $k \ge 1$ and $n \ge 1$, $P_k(n) > 0$. -/
theorem kLucasAdjSum_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < kLucasAdjSum k n := by
  rw [← sum_kLucas_mul_succ_eq hk hn]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have h1 : (0 : ℝ) < (kLucas k i : ℝ) := Nat.cast_pos.mpr (kLucas_pos hk i)
  have h2 : (0 : ℝ) < (kLucas k (i + 1) : ℝ) := Nat.cast_pos.mpr (kLucas_pos hk (i + 1))
  exact mul_pos h1 h2

/-- Specialization $D_1(n) = L_n L_{n+1} - 2$ at $k = 1$. -/
theorem kLucasSqSum_one (n : ℕ) :
    kLucasSqSum 1 n = (Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2 := by
  rw [kLucasSqSum_def, kLucas_one_left, kLucas_one_left]
  push_cast
  ring

/-- Specialization $P_1(n) = L_{n+1}^2 + (5(-1)^n - 7) / 2$ at $k = 1$. -/
theorem kLucasAdjSum_one (n : ℕ) :
    kLucasAdjSum 1 n = (Nat.lucas (n + 1) : ℝ) ^ 2 + (5 * (-1 : ℝ) ^ n - 7) / 2 := by
  rw [kLucasAdjSum_def, kLucas_one_left]
  push_cast
  ring

/-- Classical Lucas sum-of-squares identity $\sum_{i=1}^n L_i^2 = L_n L_{n+1} - 2$ ($n \ge 1$). -/
theorem sum_lucas_sq_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) ^ 2 =
      (Nat.lucas n : ℝ) * (Nat.lucas (n + 1) : ℝ) - 2 := by
  simpa [kLucas_one_left, kLucasSqSum_one] using sum_kLucas_sq_eq (le_refl 1) hn

/-- Classical Fibonacci sum-of-squares identity $\sum_{i=1}^n F_i^2 = F_n F_{n+1}$ ($n \ge 1$). -/
theorem sum_fib_sq_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.fib i : ℝ) ^ 2 = (Nat.fib n : ℝ) * (Nat.fib (n + 1) : ℝ) := by
  simpa [kFib_one_left] using sum_kFib_sq_eq (le_refl 1) hn

/-- Classical Fibonacci adjacent-product identity
$\sum_{i=1}^n F_i F_{i+1} = F_{n+1}^2 - (1 + (-1)^n) / 2$ ($n \ge 1$). -/
theorem sum_fib_mul_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.fib i : ℝ) * (Nat.fib (i + 1) : ℝ) =
      (Nat.fib (n + 1) : ℝ) ^ 2 - (1 + (-1 : ℝ) ^ n) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hcass :
        (Nat.fib (m + 3) : ℝ) * (Nat.fib (m + 1) : ℝ) - (Nat.fib (m + 2) : ℝ) ^ 2 =
          (-1 : ℝ) ^ (m + 2) := by
      exact_mod_cast Nat.fib_add_two_mul_fib_sub_sq (m + 1)
    have hfib : (Nat.fib (m + 3) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    rw [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    rw [hfib] at hcass ⊢
    rw [pow_succ (-1 : ℝ) (m + 1)] at hcass ⊢
    linarith

/-- Classical Lucas adjacent-product identity
$\sum_{i=1}^n L_i L_{i+1} = L_{n+1}^2 + (5(-1)^n - 7) / 2$ ($n \ge 1$). -/
theorem sum_lucas_mul_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) * (Nat.lucas (i + 1) : ℝ) =
      (Nat.lucas (n + 1) : ℝ) ^ 2 + (5 * (-1 : ℝ) ^ n - 7) / 2 := by
  simpa [kLucas_one_left, kLucasAdjSum_one] using sum_kLucas_mul_succ_eq (le_refl 1) hn

/-- Classical Fibonacci–Lucas duplication identity $F_i L_i = F_{2i}$. -/
theorem fib_mul_lucas_eq (i : ℕ) : Nat.fib i * Nat.lucas i = Nat.fib (2 * i) := by
  simpa [kFib_one_left, kLucas_one_left] using kFib_mul_kLucas_eq 1 i

/-! ### 6. Further linear $k$-Fibonacci and $k$-Lucas sum identities -/

/-- Linear sum identity $\sum_{i=1}^n F_{k,i} = (F_{k,n} + F_{k,n+1} - 1) / k$ for $k \ge 1$ and
$n \ge 1$. -/
theorem sum_kFib_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kFib k i : ℝ) =
      ((kFib k n : ℝ) + (kFib k (n + 1) : ℝ) - 1) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kFib k i : ℝ) =
        (kFib k n : ℝ) + (kFib k (n + 1) : ℝ) - 1 := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kFib k i : ℝ)
        = ∑ i ∈ Finset.Icc 1 n,
            (((kFib k i : ℝ) + (kFib k (i + 1) : ℝ)) -
              ((kFib k (i - 1) : ℝ) + (kFib k (i - 1 + 1) : ℝ))) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kFib_succ_sub_pred_real (k := k) hi1
          rw [Nat.sub_add_cancel hi1]
          linarith
      _ = ((kFib k n : ℝ) + (kFib k (n + 1) : ℝ)) - ((kFib k 0 : ℝ) + (kFib k 1 : ℝ)) :=
          sum_Icc_sub_pred (fun i ↦ (kFib k i : ℝ) + (kFib k (i + 1) : ℝ)) hn
      _ = (kFib k n : ℝ) + (kFib k (n + 1) : ℝ) - 1 := by simp
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Linear sum identity $\sum_{i=1}^n L_{k,i} = (L_{k,n} + L_{k,n+1} - k - 2) / k$ for $k \ge 1$
and $n \ge 1$. -/
theorem sum_kLucas_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) =
      ((kLucas k n : ℝ) + (kLucas k (n + 1) : ℝ) - (k : ℝ) - 2) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) =
        (kLucas k n : ℝ) + (kLucas k (n + 1) : ℝ) - (k : ℝ) - 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kLucas k i : ℝ)
        = ∑ i ∈ Finset.Icc 1 n,
            (((kLucas k i : ℝ) + (kLucas k (i + 1) : ℝ)) -
              ((kLucas k (i - 1) : ℝ) + (kLucas k (i - 1 + 1) : ℝ))) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kLucas_succ_sub_pred_real (k := k) hi1
          rw [Nat.sub_add_cancel hi1]
          linarith
      _ = ((kLucas k n : ℝ) + (kLucas k (n + 1) : ℝ)) - ((kLucas k 0 : ℝ) + (kLucas k 1 : ℝ)) :=
          sum_Icc_sub_pred (fun i ↦ (kLucas k i : ℝ) + (kLucas k (i + 1) : ℝ)) hn
      _ = (kLucas k n : ℝ) + (kLucas k (n + 1) : ℝ) - (k : ℝ) - 2 := by
          simp
          ring
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Odd-index sum identity $\sum_{i=1}^n F_{k,2i-1} = F_{k,2n} / k$ for $k \ge 1$ and $n \ge 1$. -/
theorem sum_kFib_odd_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i - 1) : ℝ) = (kFib k (2 * n) : ℝ) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i - 1) : ℝ) = (kFib k (2 * n) : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kFib k (2 * i - 1) : ℝ)
        = ∑ i ∈ Finset.Icc 1 n, ((kFib k (2 * i) : ℝ) - (kFib k (2 * (i - 1)) : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kFib_succ_sub_pred_real (k := k) (i := 2 * i - 1) (by omega)
          rw [show 2 * i - 1 + 1 = 2 * i by omega,
            show 2 * i - 1 - 1 = 2 * (i - 1) by omega] at hstep
          linarith
      _ = (kFib k (2 * n) : ℝ) - (kFib k 0 : ℝ) :=
          sum_Icc_sub_pred (fun i ↦ (kFib k (2 * i) : ℝ)) hn
      _ = (kFib k (2 * n) : ℝ) := by simp
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Even-index sum identity $\sum_{i=1}^n F_{k,2i} = (F_{k,2n+1} - 1) / k$ for $k \ge 1$ and
$n \ge 1$. -/
theorem sum_kFib_even_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i) : ℝ) = ((kFib k (2 * n + 1) : ℝ) - 1) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i) : ℝ) = (kFib k (2 * n + 1) : ℝ) - 1 := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kFib k (2 * i) : ℝ)
        = ∑ i ∈ Finset.Icc 1 n,
            ((kFib k (2 * i + 1) : ℝ) - (kFib k (2 * (i - 1) + 1) : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kFib_succ_sub_pred_real (k := k) (i := 2 * i) (by omega)
          rw [show 2 * i - 1 = 2 * (i - 1) + 1 by omega] at hstep
          linarith
      _ = (kFib k (2 * n + 1) : ℝ) - (kFib k 1 : ℝ) :=
          sum_Icc_sub_pred (fun i ↦ (kFib k (2 * i + 1) : ℝ)) hn
      _ = (kFib k (2 * n + 1) : ℝ) - 1 := by simp
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Odd-index sum identity $\sum_{i=1}^n L_{k,2i-1} = (L_{k,2n} - 2) / k$ for $k \ge 1$ and
$n \ge 1$. -/
theorem sum_kLucas_odd_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i - 1) : ℝ) =
      ((kLucas k (2 * n) : ℝ) - 2) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i - 1) : ℝ) =
        (kLucas k (2 * n) : ℝ) - 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kLucas k (2 * i - 1) : ℝ)
        = ∑ i ∈ Finset.Icc 1 n, ((kLucas k (2 * i) : ℝ) - (kLucas k (2 * (i - 1)) : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kLucas_succ_sub_pred_real (k := k) (i := 2 * i - 1) (by omega)
          rw [show 2 * i - 1 + 1 = 2 * i by omega,
            show 2 * i - 1 - 1 = 2 * (i - 1) by omega] at hstep
          linarith
      _ = (kLucas k (2 * n) : ℝ) - (kLucas k 0 : ℝ) :=
          sum_Icc_sub_pred (fun i ↦ (kLucas k (2 * i) : ℝ)) hn
      _ = (kLucas k (2 * n) : ℝ) - 2 := by simp
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Even-index sum identity $\sum_{i=1}^n L_{k,2i} = (L_{k,2n+1} - k) / k$ for $k \ge 1$ and
$n \ge 1$. -/
theorem sum_kLucas_even_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i) : ℝ) =
      ((kLucas k (2 * n + 1) : ℝ) - (k : ℝ)) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel :
      (k : ℝ) * ∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i) : ℝ) =
        (kLucas k (2 * n + 1) : ℝ) - (k : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.Icc 1 n, (k : ℝ) * (kLucas k (2 * i) : ℝ)
        = ∑ i ∈ Finset.Icc 1 n,
            ((kLucas k (2 * i + 1) : ℝ) - (kLucas k (2 * (i - 1) + 1) : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hstep := kLucas_succ_sub_pred_real (k := k) (i := 2 * i) (by omega)
          rw [show 2 * i - 1 = 2 * (i - 1) + 1 by omega] at hstep
          linarith
      _ = (kLucas k (2 * n + 1) : ℝ) - (kLucas k 1 : ℝ) :=
          sum_Icc_sub_pred (fun i ↦ (kLucas k (2 * i + 1) : ℝ)) hn
      _ = (kLucas k (2 * n + 1) : ℝ) - (k : ℝ) := by simp
  exact eq_div_of_mul_eq hk_ne (by linarith)

/-- Combined statement of the six linear full, odd-index, and even-index sum identities for
$k$-Fibonacci and $k$-Lucas numbers ($k \ge 1$, $n \ge 1$). -/
theorem further_k_fib_lucas_identities {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (kFib k i : ℝ) =
        ((kFib k n : ℝ) + (kFib k (n + 1) : ℝ) - 1) / (k : ℝ)) ∧
      (∑ i ∈ Finset.Icc 1 n, (kLucas k i : ℝ) =
        ((kLucas k n : ℝ) + (kLucas k (n + 1) : ℝ) - (k : ℝ) - 2) / (k : ℝ)) ∧
      (∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i - 1) : ℝ) = (kFib k (2 * n) : ℝ) / (k : ℝ)) ∧
      (∑ i ∈ Finset.Icc 1 n, (kFib k (2 * i) : ℝ) =
        ((kFib k (2 * n + 1) : ℝ) - 1) / (k : ℝ)) ∧
      (∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i - 1) : ℝ) =
        ((kLucas k (2 * n) : ℝ) - 2) / (k : ℝ)) ∧
      (∑ i ∈ Finset.Icc 1 n, (kLucas k (2 * i) : ℝ) =
        ((kLucas k (2 * n + 1) : ℝ) - (k : ℝ)) / (k : ℝ)) :=
  ⟨sum_kFib_eq hk hn, sum_kLucas_eq hk hn, sum_kFib_odd_eq hk hn, sum_kFib_even_eq hk hn,
    sum_kLucas_odd_eq hk hn, sum_kLucas_even_eq hk hn⟩

/-- Classical Fibonacci sum identity $\sum_{i=1}^n F_i = F_{n+2} - 1$ ($n \ge 1$). -/
theorem sum_fib_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.fib i : ℝ) = (Nat.fib (n + 2) : ℝ) - 1 := by
  have h := sum_kFib_eq (le_refl 1) hn
  have hfib : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_add_two (n := n)
  simp only [kFib_one_left, Nat.cast_one, div_one] at h
  linarith

/-- Classical Lucas sum identity $\sum_{i=1}^n L_i = L_{n+2} - 3$ ($n \ge 1$). -/
theorem sum_lucas_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.lucas i : ℝ) = (Nat.lucas (n + 2) : ℝ) - 3 := by
  have h := sum_kLucas_eq (le_refl 1) hn
  have hluc : (Nat.lucas (n + 2) : ℝ) = (Nat.lucas n : ℝ) + (Nat.lucas (n + 1) : ℝ) := by
    exact_mod_cast Nat.lucas_add_two n
  simp only [kLucas_one_left, Nat.cast_one, div_one] at h
  linarith

/-- Classical odd-index Fibonacci sum identity $\sum_{i=1}^n F_{2i-1} = F_{2n}$ ($n \ge 1$). -/
theorem sum_fib_odd_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.fib (2 * i - 1) : ℝ) = (Nat.fib (2 * n) : ℝ) := by
  simpa [kFib_one_left] using sum_kFib_odd_eq (le_refl 1) hn

/-- Classical even-index Fibonacci sum identity $\sum_{i=1}^n F_{2i} = F_{2n+1} - 1$ ($n \ge 1$). -/
theorem sum_fib_even_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.fib (2 * i) : ℝ) = (Nat.fib (2 * n + 1) : ℝ) - 1 := by
  simpa [kFib_one_left] using sum_kFib_even_eq (le_refl 1) hn

/-- Classical odd-index Lucas sum identity $\sum_{i=1}^n L_{2i-1} = L_{2n} - 2$ ($n \ge 1$). -/
theorem sum_lucas_odd_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.lucas (2 * i - 1) : ℝ) = (Nat.lucas (2 * n) : ℝ) - 2 := by
  simpa [kLucas_one_left] using sum_kLucas_odd_eq (le_refl 1) hn

/-- Classical even-index Lucas sum identity $\sum_{i=1}^n L_{2i} = L_{2n+1} - 1$ ($n \ge 1$). -/
theorem sum_lucas_even_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.lucas (2 * i) : ℝ) = (Nat.lucas (2 * n + 1) : ℝ) - 1 := by
  simpa [kLucas_one_left] using sum_kLucas_even_eq (le_refl 1) hn

end Papers.arxiv_2609_33573
