module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Basic
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Rotating-Memory Fibonacci Numbers (`arXiv:2609.12569`)

Foundational theory of the rotating-memory Fibonacci sequences $R_n^{(k)}$ of period $k \ge 1$
from Sections 2–3 of `main.tex` (`arXiv:2609.12569`).

At each index $n \ge 2$, the recurrence sums the preceding $\ell_k(n) = 2 + (n \bmod k)$ terms
(treating negative-index terms as $0$), starting from $R_0^{(k)} = 0$ and $R_1^{(k)} = 1$.
Although the memory length varies cyclically over $\{2, 3, \ldots, k + 1\}$, consecutive terms
double away from multiples of $k$ and satisfy $R_n^{(k)} = \frac{3}{2} R_{n-1}^{(k)}$ at reset
indices $n \ge 4$ with $k \mid n$. Over a full period this collapses to the constant-coefficient
recurrence $R_{n+k}^{(k)} = c_k R_n^{(k)}$ for $n \ge k$ with period multiplier
$c_k = 3 \cdot 2^{k-2}$, yielding geometric residue-class subsequences, $3$-smoothness, and
C-finite linear recurrence witnesses.

## Main declarations

* `RotatingMemoryFib.rotatingMemoryLength`, `RotatingMemoryFib.rotatingMemoryLength_eq`,
  `RotatingMemoryFib.rotatingMemoryLength_one`, `RotatingMemoryFib.two_le_rotatingMemoryLength`,
  `RotatingMemoryFib.rotatingMemoryLength_le_add_one`: periodic memory length $\ell_k(n)$.
* `RotatingMemoryFib.rotatingMemoryFib`, `RotatingMemoryFib.rotatingMemoryFib_eq_sum_Icc`,
  `RotatingMemoryFib.rotatingMemoryFib_eq_sum_Icc_min`, `RotatingMemoryFib.rotatingMemoryFib_pos`,
  `RotatingMemoryFib.rotatingMemoryFibInt`: rotating-memory Fibonacci sequence and its
  zero-extended integer-indexed version.
* `RotatingMemoryFib.rotatingMemoryFib_one_eq_fib`,
  `RotatingMemoryFib.rotatingMemoryFib_two_even`, `RotatingMemoryFib.rotatingMemoryFib_two_odd`,
  `RotatingMemoryFib.rotatingMemoryFibInt_two_odd`,
  `RotatingMemoryFib.rotatingMemoryFibInt_three_mod_zero`,
  `RotatingMemoryFib.rotatingMemoryFibInt_three_mod_one`,
  `RotatingMemoryFib.rotatingMemoryFibInt_three_mod_two`,
  `RotatingMemoryFib.table_row_one`, `RotatingMemoryFib.table_row_two`,
  `RotatingMemoryFib.table_row_three`, `RotatingMemoryFib.table_row_four`,
  `RotatingMemoryFib.table_row_five`: small-period specializations and initial values.
* `RotatingMemoryFib.rotatingMemoryFib_initial`,
  `RotatingMemoryFib.rotatingMemoryFib_eq_two_mul_pred`,
  `RotatingMemoryFib.two_mul_rotatingMemoryFib_eq_three_mul_pred`,
  `RotatingMemoryFib.cast_rotatingMemoryFib_eq_three_div_two_mul_pred`: initial transient,
  doubling away from resets, and reset ratio $3/2$.
* `RotatingMemoryFib.periodMultiplier`, `RotatingMemoryFib.rotatingMemoryFib_add_period`,
  `RotatingMemoryFib.rmCollapsePoly`, `RotatingMemoryFib.rmCollapseRecurrence`,
  `RotatingMemoryFib.rmCollapseRecurrence_isSolution`, `RotatingMemoryFib.rmFullPoly`,
  `RotatingMemoryFib.rmFullRecurrence`, `RotatingMemoryFib.rmFullRecurrence_isSolution`,
  `RotatingMemoryFib.isCFinite_rotatingMemoryFib`: period-collapse theorem and C-finite
  linear-recurrence formulation.
* `RotatingMemoryFib.rotatingMemoryFib_mul_add`,
  `RotatingMemoryFib.rotatingMemoryFib_mul_add_of_four_le`,
  `RotatingMemoryFib.mem_smoothNumbers_four_rotatingMemoryFib`,
  `RotatingMemoryFib.mem_smoothNumbers_four_rotatingMemoryFib_of_two_le`,
  `RotatingMemoryFib.rotatingMemoryFib_div_pred`,
  `RotatingMemoryFib.rotatingMemoryFib_add_period_div_pred`: geometric residue-class
  subsequences, $3$-smoothness, and periodic consecutive term ratios.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Sections 2–3):
* Definition `\label{def:RMF}`: `RotatingMemoryFib.rotatingMemoryLength`,
  `RotatingMemoryFib.rotatingMemoryFib`, `RotatingMemoryFib.rotatingMemoryFibInt`.
* Specializations $k = 1, 2, 3$: `RotatingMemoryFib.rotatingMemoryFib_one_add_two`,
  `RotatingMemoryFib.rotatingMemoryFib_one_eq_fib`,
  `RotatingMemoryFib.rotatingMemoryFib_two_even`, `RotatingMemoryFib.rotatingMemoryFib_two_odd`,
  `RotatingMemoryFib.rotatingMemoryFibInt_two_odd`,
  `RotatingMemoryFib.rotatingMemoryFibInt_three_mod_zero`,
  `RotatingMemoryFib.rotatingMemoryFibInt_three_mod_one`,
  `RotatingMemoryFib.rotatingMemoryFibInt_three_mod_two`.
* Table `\label{tab:RM-initial-values}`: `RotatingMemoryFib.table_row_one` through
  `RotatingMemoryFib.table_row_five`.
* Lemma `\label{lem:initial}`: `RotatingMemoryFib.rotatingMemoryFib_two_two`,
  `RotatingMemoryFib.rotatingMemoryFib_initial_lt`,
  `RotatingMemoryFib.rotatingMemoryFib_three_three`,
  `RotatingMemoryFib.rotatingMemoryFib_self_of_four_le`,
  `RotatingMemoryFib.rotatingMemoryFib_initial`.
* Lemma `\label{lem:doubling}`: `RotatingMemoryFib.rotatingMemoryFib_eq_two_mul_pred`.
* Lemma `\label{lem:reset}`: `RotatingMemoryFib.two_mul_rotatingMemoryFib_eq_three_mul_pred`,
  `RotatingMemoryFib.cast_rotatingMemoryFib_eq_three_div_two_mul_pred`.
* Theorem `\label{thm:period-collapse}` and C-finite reduction:
  `RotatingMemoryFib.periodMultiplier`, `RotatingMemoryFib.rotatingMemoryFib_add_period`,
  `RotatingMemoryFib.rmCollapsePoly`, `RotatingMemoryFib.rmCollapseRecurrence`,
  `RotatingMemoryFib.rmCollapseRecurrence_isSolution`, `RotatingMemoryFib.rmFullPoly`,
  `RotatingMemoryFib.rmFullRecurrence`, `RotatingMemoryFib.rmFullRecurrence_isSolution`,
  `RotatingMemoryFib.isCFinite_rotatingMemoryFib`.
* Corollary `\label{cor:geometric-subsequences}`:
  `RotatingMemoryFib.rotatingMemoryFib_period_add`,
  `RotatingMemoryFib.rotatingMemoryFib_mul_add`.
* Corollary `\label{cor:explicit-qkr}` and $3$-smoothness:
  `RotatingMemoryFib.rotatingMemoryFib_mul_add_of_four_le`,
  `RotatingMemoryFib.mem_smoothNumbers_four_rotatingMemoryFib`,
  `RotatingMemoryFib.mem_smoothNumbers_four_rotatingMemoryFib_of_two_le`.
* Corollary `\label{cor:ratio-pattern}`:
  `RotatingMemoryFib.rotatingMemoryFib_div_pred`,
  `RotatingMemoryFib.rotatingMemoryFib_add_period_div_pred`.

-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

/-! ### Memory Length and Definition of Rotating-Memory Fibonacci Numbers -/

section Definitions

/-- The periodic memory length $\ell_k(n) = 2 + (n \bmod k)$ used at index `n` for period `k`. -/
def rotatingMemoryLength (k n : ℕ) : ℕ :=
  2 + n % k

/-- Explicit formula for `rotatingMemoryLength`. -/
theorem rotatingMemoryLength_def (k n : ℕ) :
    rotatingMemoryLength k n = 2 + n % k :=
  rfl

/-- Simplification of `rotatingMemoryLength k n` to `2 + n % k`. -/
@[simp, grind =]
theorem rotatingMemoryLength_eq (k n : ℕ) :
    rotatingMemoryLength k n = 2 + n % k :=
  rfl

/-- For period `k = 1`, the memory length is constantly `2`. -/
theorem rotatingMemoryLength_one (n : ℕ) :
    rotatingMemoryLength 1 n = 2 := by
  simp [Nat.mod_one]

/-- The rotating memory length is always at least `2`. -/
theorem two_le_rotatingMemoryLength (k n : ℕ) :
    2 ≤ rotatingMemoryLength k n := by
  simp [rotatingMemoryLength]

/-- For every period `1 ≤ k`, the rotating memory length is at most `k + 1`. -/
theorem rotatingMemoryLength_le_add_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    rotatingMemoryLength k n ≤ k + 1 := by
  have hmod : n % k < k := Nat.mod_lt n hk
  rw [rotatingMemoryLength_eq]
  omega

/-- The rotating-memory Fibonacci sequence of period `k`, satisfying `R 0 = 0`, `R 1 = 1`, and
for `n ≥ 2`, `R n = ∑ j ∈ Finset.Icc 1 (rotatingMemoryLength k n), R (n - j)` where negative
indices contribute `0`. -/
def rotatingMemoryFib (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    ∑ j ∈ Finset.Icc 1 (rotatingMemoryLength k (n + 2)),
      if _h : 1 ≤ j ∧ j ≤ n + 2 then rotatingMemoryFib k (n + 2 - j) else 0
termination_by n => n

/-- Explicit recursive characterization of `rotatingMemoryFib`. -/
theorem rotatingMemoryFib_def (k n : ℕ) :
    rotatingMemoryFib k n =
      match n with
      | 0 => 0
      | 1 => 1
      | m + 2 =>
        ∑ j ∈ Finset.Icc 1 (rotatingMemoryLength k (m + 2)),
          if j ≤ m + 2 then rotatingMemoryFib k (m + 2 - j) else 0 := by
  cases n with
  | zero => simp [rotatingMemoryFib]
  | succ n =>
    cases n with
    | zero => simp [rotatingMemoryFib]
    | succ m =>
      rw [rotatingMemoryFib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      simp [hj1]

/-- At index `0`, `rotatingMemoryFib k 0 = 0`. -/
@[simp, grind =]
theorem rotatingMemoryFib_zero (k : ℕ) : rotatingMemoryFib k 0 = 0 := by
  rw [rotatingMemoryFib]

/-- At index `1`, `rotatingMemoryFib k 1 = 1`. -/
@[simp, grind =]
theorem rotatingMemoryFib_one (k : ℕ) : rotatingMemoryFib k 1 = 1 := by
  rw [rotatingMemoryFib]

/-- Recurrence step for `rotatingMemoryFib k (n + 2)`. -/
theorem rotatingMemoryFib_succ_succ (k n : ℕ) :
    rotatingMemoryFib k (n + 2) =
      ∑ j ∈ Finset.Icc 1 (rotatingMemoryLength k (n + 2)),
        if j ≤ n + 2 then rotatingMemoryFib k (n + 2 - j) else 0 :=
  rotatingMemoryFib_def k (n + 2)

/-- For `2 ≤ n`, `rotatingMemoryFib k n` is the sum of `rotatingMemoryFib k (n - j)` over
`1 ≤ j ≤ rotatingMemoryLength k n` with out-of-range terms (`j > n`) set to `0`. -/
theorem rotatingMemoryFib_eq_sum_Icc (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    rotatingMemoryFib k n =
      ∑ j ∈ Finset.Icc 1 (rotatingMemoryLength k n),
        if j ≤ n then rotatingMemoryFib k (n - j) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact rotatingMemoryFib_succ_succ k m

/-- For `2 ≤ n`, `rotatingMemoryFib k n` sums `rotatingMemoryFib k (n - j)` over
`1 ≤ j ≤ min n (rotatingMemoryLength k n)`. -/
theorem rotatingMemoryFib_eq_sum_Icc_min (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    rotatingMemoryFib k n =
      ∑ j ∈ Finset.Icc 1 (min n (rotatingMemoryLength k n)), rotatingMemoryFib k (n - j) := by
  rw [rotatingMemoryFib_eq_sum_Icc k hn, ← Finset.sum_filter]
  have hfilt :
      (Finset.Icc 1 (rotatingMemoryLength k n)).filter (fun j ↦ j ≤ n) =
        Finset.Icc 1 (min n (rotatingMemoryLength k n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    omega
  rw [hfilt]

/-- Every term `rotatingMemoryFib k n` with `1 ≤ n` is strictly positive. -/
theorem rotatingMemoryFib_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 < rotatingMemoryFib k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · rw [rotatingMemoryFib_eq_sum_Icc_min k hn2]
      have h1 : 1 ∈ Finset.Icc 1 (min n (rotatingMemoryLength k n)) := by
        simp only [Finset.mem_Icc, le_refl, le_min_iff, true_and]
        exact ⟨by omega, (by omega : 1 ≤ 2).trans (two_le_rotatingMemoryLength k n)⟩
      have hle : rotatingMemoryFib k (n - 1) ≤
          ∑ j ∈ Finset.Icc 1 (min n (rotatingMemoryLength k n)), rotatingMemoryFib k (n - j) :=
        Finset.single_le_sum (f := fun j ↦ rotatingMemoryFib k (n - j))
          (fun _ _ ↦ Nat.zero_le _) h1
      have hpos_pred : 0 < rotatingMemoryFib k (n - 1) := ih (n - 1) (by omega) (by omega)
      omega

/-- Every term `rotatingMemoryFib k n` with `1 ≤ n` is nonzero. -/
theorem rotatingMemoryFib_ne_zero (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    rotatingMemoryFib k n ≠ 0 :=
  (rotatingMemoryFib_pos k hn).ne'

/-- Integer-indexed rotating-memory Fibonacci sequence, returning `0` on negative indices. -/
def rotatingMemoryFibInt (k : ℕ) (m : ℤ) : ℕ :=
  if 0 ≤ m then rotatingMemoryFib k m.toNat else 0

/-- Explicit formula for `rotatingMemoryFibInt`. -/
theorem rotatingMemoryFibInt_def (k : ℕ) (m : ℤ) :
    rotatingMemoryFibInt k m = if 0 ≤ m then rotatingMemoryFib k m.toNat else 0 :=
  rfl

/-- On nonnegative integers `n : ℕ`, `rotatingMemoryFibInt k n` coincides with
`rotatingMemoryFib k n`. -/
@[simp, grind =]
theorem rotatingMemoryFibInt_ofNat (k n : ℕ) :
    rotatingMemoryFibInt k (n : ℤ) = rotatingMemoryFib k n := by
  simp [rotatingMemoryFibInt]

/-- On negative integers `m < 0`, `rotatingMemoryFibInt k m = 0`. -/
@[simp, grind =]
theorem rotatingMemoryFibInt_of_neg (k : ℕ) {m : ℤ} (hm : m < 0) :
    rotatingMemoryFibInt k m = 0 := by
  simp [rotatingMemoryFibInt, not_le.mpr hm]

/-- For `2 ≤ n`, `rotatingMemoryFibInt k n` satisfies the unclipped sum over
`Finset.Icc 1 (rotatingMemoryLength k n)`. -/
theorem rotatingMemoryFibInt_eq_sum_Icc (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    rotatingMemoryFibInt k (n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (rotatingMemoryLength k n),
        rotatingMemoryFibInt k ((n : ℤ) - j) := by
  rw [rotatingMemoryFibInt_ofNat, rotatingMemoryFib_eq_sum_Icc k hn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjn : j ≤ n
  · have hnonneg : 0 ≤ (n : ℤ) - j := by omega
    have htoNat : ((n : ℤ) - j).toNat = n - j := by omega
    simp [hjn, htoNat, rotatingMemoryFibInt_def]
  · have hneg : (n : ℤ) - j < 0 := by omega
    simp [hjn, hneg]

end Definitions

/-! ### Small-Period Specializations and Initial Values Table -/

section SmallPeriods

/-- Recurrence relation for period `k = 1`: `R (n + 2) = R (n + 1) + R n`. -/
theorem rotatingMemoryFib_one_add_two (n : ℕ) :
    rotatingMemoryFib 1 (n + 2) = rotatingMemoryFib 1 (n + 1) + rotatingMemoryFib 1 n := by
  rw [rotatingMemoryFib_succ_succ, rotatingMemoryLength_one]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp

/-- Period-`1` rotating-memory Fibonacci numbers coincide with the classical Fibonacci numbers
`Nat.fib n`. -/
@[simp, grind =]
theorem rotatingMemoryFib_one_eq_fib (n : ℕ) :
    rotatingMemoryFib 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [rotatingMemoryFib_one_add_two, Nat.fib_add_two, ih0, ih1, add_comm]

/-- For period `k = 2` and even `n ≥ 2`, `R n = R (n - 1) + R (n - 2)`. -/
theorem rotatingMemoryFib_two_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    rotatingMemoryFib 2 n = rotatingMemoryFib 2 (n - 1) + rotatingMemoryFib 2 (n - 2) := by
  rw [rotatingMemoryFib_eq_sum_Icc 2 hn, rotatingMemoryLength_eq, Nat.even_iff.mp heven, add_zero]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h1 : 1 ≤ n := by omega
  simp [h1, hn]

/-- For period `k = 2` and odd `n ≥ 3`, `R n = R (n - 1) + R (n - 2) + R (n - 3)`. -/
theorem rotatingMemoryFib_two_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    rotatingMemoryFib 2 n =
      rotatingMemoryFib 2 (n - 1) + rotatingMemoryFib 2 (n - 2) +
        rotatingMemoryFib 2 (n - 3) := by
  rw [rotatingMemoryFib_eq_sum_Icc 2 (by omega), rotatingMemoryLength_eq, Nat.odd_iff.mp hodd]
  have hIcc : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  simp [h1, h2, hn, add_assoc]

/-- Integer-indexed period-`2` recurrence for odd `n ≥ 2`. -/
theorem rotatingMemoryFibInt_two_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    rotatingMemoryFibInt 2 (n : ℤ) =
      rotatingMemoryFibInt 2 ((n : ℤ) - 1) + rotatingMemoryFibInt 2 ((n : ℤ) - 2) +
        rotatingMemoryFibInt 2 ((n : ℤ) - 3) := by
  rw [rotatingMemoryFibInt_eq_sum_Icc 2 hn, rotatingMemoryLength_eq, Nat.odd_iff.mp hodd]
  have hIcc : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring_nf

/-- Integer-indexed period-`3` recurrence for `n ≥ 2` with `n % 3 = 0`. -/
theorem rotatingMemoryFibInt_three_mod_zero {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 0) :
    rotatingMemoryFibInt 3 (n : ℤ) =
      rotatingMemoryFibInt 3 ((n : ℤ) - 1) + rotatingMemoryFibInt 3 ((n : ℤ) - 2) := by
  rw [rotatingMemoryFibInt_eq_sum_Icc 3 hn, rotatingMemoryLength_eq, hmod, add_zero]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  ring_nf

/-- Integer-indexed period-`3` recurrence for `n ≥ 2` with `n % 3 = 1`. -/
theorem rotatingMemoryFibInt_three_mod_one {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 1) :
    rotatingMemoryFibInt 3 (n : ℤ) =
      rotatingMemoryFibInt 3 ((n : ℤ) - 1) + rotatingMemoryFibInt 3 ((n : ℤ) - 2) +
        rotatingMemoryFibInt 3 ((n : ℤ) - 3) := by
  rw [rotatingMemoryFibInt_eq_sum_Icc 3 hn, rotatingMemoryLength_eq, hmod]
  have hIcc : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring_nf

/-- Integer-indexed period-`3` recurrence for `n ≥ 2` with `n % 3 = 2`. -/
theorem rotatingMemoryFibInt_three_mod_two {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    rotatingMemoryFibInt 3 (n : ℤ) =
      rotatingMemoryFibInt 3 ((n : ℤ) - 1) + rotatingMemoryFibInt 3 ((n : ℤ) - 2) +
        rotatingMemoryFibInt 3 ((n : ℤ) - 3) + rotatingMemoryFibInt 3 ((n : ℤ) - 4) := by
  rw [rotatingMemoryFibInt_eq_sum_Icc 3 hn, rotatingMemoryLength_eq, hmod]
  have hIcc : Finset.Icc 1 (2 + 2) = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring_nf

/-- Computable fuel-bounded evaluator for `rotatingMemoryFib` avoiding well-founded recursion in
small finite-table evaluations. -/
private def rmEval (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, n + 2 =>
    ∑ j ∈ Finset.Icc 1 (min (n + 2) (2 + (n + 2) % k)), rmEval k fuel (n + 2 - j)

private theorem rmEval_eq_rotatingMemoryFib (k : ℕ) :
    ∀ n fuel : ℕ, n < fuel → rmEval k fuel n = rotatingMemoryFib k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro fuel hnf
    cases fuel with
    | zero => omega
    | succ fuel' =>
      rcases n with _ | _ | m
      · simp [rmEval]
      · simp [rmEval]
      · rw [rmEval, rotatingMemoryFib_eq_sum_Icc_min k (by omega), rotatingMemoryLength_eq]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact ih (m + 2 - j) (by omega) fuel' (by omega)

private theorem list_ofFn_rotatingMemoryFib_eq (k : ℕ) (xs : List ℕ)
    (h : List.ofFn (fun i : Fin 17 ↦ rmEval k 17 i) = xs) :
    List.ofFn (fun i : Fin 17 ↦ rotatingMemoryFib k i) = xs := by
  rw [← h]
  exact congrArg List.ofFn (funext fun i ↦ (rmEval_eq_rotatingMemoryFib k i 17 i.isLt).symm)

/-- Initial values `(R_0^(1), ..., R_16^(1))` for period `k = 1`. -/
theorem table_row_one :
    List.ofFn (fun i : Fin 17 ↦ rotatingMemoryFib 1 i) =
      [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987] :=
  list_ofFn_rotatingMemoryFib_eq 1 _ (by decide)

/-- Initial values `(R_0^(2), ..., R_16^(2))` for period `k = 2`. -/
theorem table_row_two :
    List.ofFn (fun i : Fin 17 ↦ rotatingMemoryFib 2 i) =
      [0, 1, 1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187] :=
  list_ofFn_rotatingMemoryFib_eq 2 _ (by decide)

/-- Initial values `(R_0^(3), ..., R_16^(3))` for period `k = 3`. -/
theorem table_row_three :
    List.ofFn (fun i : Fin 17 ↦ rotatingMemoryFib 3 i) =
      [0, 1, 1, 2, 4, 8, 12, 24, 48, 72, 144, 288, 432, 864, 1728, 2592, 5184] :=
  list_ofFn_rotatingMemoryFib_eq 3 _ (by decide)

/-- Initial values `(R_0^(4), ..., R_16^(4))` for period `k = 4`. -/
theorem table_row_four :
    List.ofFn (fun i : Fin 17 ↦ rotatingMemoryFib 4 i) =
      [0, 1, 1, 2, 3, 6, 12, 24, 36, 72, 144, 288, 432, 864, 1728, 3456, 5184] :=
  list_ofFn_rotatingMemoryFib_eq 4 _ (by decide)

/-- Initial values `(R_0^(5), ..., R_16^(5))` for period `k = 5`. -/
theorem table_row_five :
    List.ofFn (fun i : Fin 17 ↦ rotatingMemoryFib 5 i) =
      [0, 1, 1, 2, 4, 6, 12, 24, 48, 96, 144, 288, 576, 1152, 2304, 3456, 6912] :=
  list_ofFn_rotatingMemoryFib_eq 5 _ (by decide)

end SmallPeriods

/-! ### Initial Transient, Doubling, and Reset Transitions -/

section Transitions

/-- Base value at `k = 2`, `n = 2`: `R_2^(2) = 1`. -/
@[simp]
theorem rotatingMemoryFib_two_two : rotatingMemoryFib 2 2 = 1 := by
  rw [rotatingMemoryFib_two_even le_rfl even_two]
  simp

private theorem rotatingMemoryFib_eq_sum_range_of_lt {k n : ℕ} (hn2 : 2 ≤ n) (hnk : n < k) :
    rotatingMemoryFib k n = ∑ i ∈ Finset.range n, rotatingMemoryFib k i := by
  rw [rotatingMemoryFib_eq_sum_Icc_min k hn2, rotatingMemoryLength_eq, Nat.mod_eq_of_lt hnk,
    min_eq_left (by omega)]
  refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j _
    rfl

/-- Initial transient for `k ≥ 3` and `2 ≤ n ≤ k - 1`: `R_n^(k) = 2 ^ (n - 2)`. -/
theorem rotatingMemoryFib_initial_lt {k n : ℕ} (hk : 3 ≤ k) (hn2 : 2 ≤ n) (hnk : n ≤ k - 1) :
    rotatingMemoryFib k n = 2 ^ (n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · rw [rotatingMemoryFib_eq_sum_range_of_lt le_rfl (by omega)]
      simp [Finset.sum_range_succ]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm2 : 2 ≤ m := by omega
      have hmk : m ≤ k - 1 := by omega
      rw [rotatingMemoryFib_eq_sum_range_of_lt hn2 (by omega), Finset.sum_range_succ,
        ← rotatingMemoryFib_eq_sum_range_of_lt hm2 (by omega), ih m (by omega) hm2 hmk]
      have hpow : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [hpow, pow_succ', two_mul]

/-- Base value at `k = 3`, `n = 3`: `R_3^(3) = 2`. -/
@[simp]
theorem rotatingMemoryFib_three_three : rotatingMemoryFib 3 3 = 2 := by
  rw [rotatingMemoryFib_eq_sum_Icc_min 3 (by omega), rotatingMemoryLength_eq]
  have hIcc : Finset.Icc 1 (min 3 (2 + 3 % 3)) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h2 : rotatingMemoryFib 3 2 = 1 := by
    simpa using rotatingMemoryFib_initial_lt (k := 3) (n := 2) le_rfl le_rfl (by omega)
  simp [h2]

/-- Value at the first reset position `n = k` for `k ≥ 4`: `R_k^(k) = 3 * 2 ^ (k - 4)`. -/
theorem rotatingMemoryFib_self_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    rotatingMemoryFib k k = 3 * 2 ^ (k - 4) := by
  rw [rotatingMemoryFib_eq_sum_Icc_min k (by omega), rotatingMemoryLength_eq, Nat.mod_self,
    add_zero, min_eq_right (by omega)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  rw [rotatingMemoryFib_initial_lt (by omega) (by omega) (by omega),
    rotatingMemoryFib_initial_lt (by omega) (by omega) (by omega)]
  have hexp : k - 1 - 2 = (k - 4) + 1 := by omega
  have hexp2 : k - 2 - 2 = k - 4 := by omega
  rw [hexp, hexp2, pow_succ']
  ring

/-- Complete piecewise formula for the initial terms `2 ≤ n ≤ k` when `k ≥ 2`. -/
theorem rotatingMemoryFib_initial {k n : ℕ} (hk : 2 ≤ k) (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    rotatingMemoryFib k n =
      if k = 2 then 1
      else if n ≤ k - 1 then 2 ^ (n - 2)
      else if k = 3 then 2
      else 3 * 2 ^ (k - 4) := by
  by_cases hk2 : k = 2
  · subst hk2
    have hn_eq : n = 2 := by omega
    subst hn_eq
    simp
  · by_cases hlt : n ≤ k - 1
    · simp [hk2, hlt, rotatingMemoryFib_initial_lt (by omega) hn2 hlt]
    · have hnk_eq : n = k := by omega
      rw [hnk_eq]
      by_cases hk3 : k = 3
      · subst hk3
        simp
      · simp [hk2, show ¬ k ≤ k - 1 by omega, hk3,
          rotatingMemoryFib_self_of_four_le (k := k) (by omega)]

/-- Away from reset positions (`n ≥ 3`, `n % k ≠ 0`, `k ≥ 2`), consecutive terms double:
`R_n^(k) = 2 * R_{n-1}^(k)`. -/
theorem rotatingMemoryFib_eq_two_mul_pred {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n)
    (hmod : n % k ≠ 0) :
    rotatingMemoryFib k n = 2 * rotatingMemoryFib k (n - 1) := by
  set r := n % k
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hmod
  have hrk : r < k := Nat.mod_lt n (by omega)
  have hmod_pred : (n - 1) % k = r - 1 := by
    have hdiv : n = k * (n / k) + r := (Nat.div_add_mod n k).symm
    have hpred : n - 1 = k * (n / k) + (r - 1) := by omega
    rw [hpred, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hlen_n : rotatingMemoryLength k n = r + 2 := by
    rw [rotatingMemoryLength_eq, add_comm]
  have hlen_pred : rotatingMemoryLength k (n - 1) = r + 1 := by
    rw [rotatingMemoryLength_eq, hmod_pred]
    omega
  rw [← rotatingMemoryFibInt_ofNat k n, rotatingMemoryFibInt_eq_sum_Icc k (by omega), hlen_n]
  have hsplit : Finset.Icc 1 (r + 2) = insert 1 (Finset.Icc 2 (r + 2)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hhead : rotatingMemoryFibInt k ((n : ℤ) - (1 : ℕ)) = rotatingMemoryFib k (n - 1) := by
    have hcast : (n : ℤ) - (1 : ℕ) = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hcast, rotatingMemoryFibInt_ofNat]
  have htail :
      ∑ j ∈ Finset.Icc 2 (r + 2), rotatingMemoryFibInt k ((n : ℤ) - j) =
        rotatingMemoryFib k (n - 1) := by
    rw [← rotatingMemoryFibInt_ofNat k (n - 1), rotatingMemoryFibInt_eq_sum_Icc k (by omega),
      hlen_pred]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hcast : ((n - 1 : ℕ) : ℤ) - ((j - 1 : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
      rw [hcast]
  rw [hhead, htail, two_mul]

/-- At reset positions (`n ≥ 4`, `n % k = 0`, `k ≥ 2`), `2 * R_n^(k) = 3 * R_{n-1}^(k)`. -/
theorem two_mul_rotatingMemoryFib_eq_three_mul_pred {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hmod : n % k = 0) :
    2 * rotatingMemoryFib k n = 3 * rotatingMemoryFib k (n - 1) := by
  have hmod_pred : (n - 1) % k ≠ 0 := by
    intro h0
    have hdvd1 : k ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 : k ∣ n - 1 := Nat.dvd_of_mod_eq_zero h0
    have hdvd_one : k ∣ 1 := by
      have hsub : n - (n - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdvd1 hdvd2
    have hle := Nat.le_of_dvd Nat.zero_lt_one hdvd_one
    omega
  have hdoub : rotatingMemoryFib k (n - 1) = 2 * rotatingMemoryFib k (n - 2) := by
    simpa [Nat.sub_sub] using rotatingMemoryFib_eq_two_mul_pred hk (by omega) hmod_pred
  have hrec : rotatingMemoryFib k n =
      rotatingMemoryFib k (n - 1) + rotatingMemoryFib k (n - 2) := by
    rw [rotatingMemoryFib_eq_sum_Icc k (by omega), rotatingMemoryLength_eq, hmod, add_zero]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    simp [h1, h2]
  omega

/-- Rational reset identity: for `k ≥ 2`, `n ≥ 4`, and `n % k = 0`,
`R_n^(k) = (3 / 2) * R_{n-1}^(k)` over `ℚ`. -/
theorem cast_rotatingMemoryFib_eq_three_div_two_mul_pred {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hmod : n % k = 0) :
    (rotatingMemoryFib k n : ℚ) = (3 / 2 : ℚ) * rotatingMemoryFib k (n - 1) := by
  have hnat : 2 * rotatingMemoryFib k n = 3 * rotatingMemoryFib k (n - 1) :=
    two_mul_rotatingMemoryFib_eq_three_mul_pred hk hn hmod
  have hrat : (2 : ℚ) * rotatingMemoryFib k n = (3 : ℚ) * rotatingMemoryFib k (n - 1) := by
    exact_mod_cast hnat
  linarith

end Transitions

/-! ### Period Multiplier, Period-Collapse Theorem, and C-Finite Reduction -/

section PeriodCollapse

/-- The period multiplier $c_k = 3 \cdot 2^{k-2}$ governing the period-collapse recurrence. -/
def periodMultiplier (k : ℕ) : ℕ :=
  3 * 2 ^ (k - 2)

/-- Explicit formula for `periodMultiplier`. -/
theorem periodMultiplier_def (k : ℕ) :
    periodMultiplier k = 3 * 2 ^ (k - 2) :=
  rfl

/-- At `k = 2`, the period multiplier is `3`. -/
@[simp]
theorem periodMultiplier_two : periodMultiplier 2 = 3 := by
  simp [periodMultiplier]

/-- At `k = 3`, the period multiplier is `6`. -/
@[simp]
theorem periodMultiplier_three : periodMultiplier 3 = 6 := by
  simp [periodMultiplier]

/-- The period multiplier `periodMultiplier k` is strictly positive for all `k`. -/
theorem periodMultiplier_pos (k : ℕ) : 0 < periodMultiplier k := by
  rw [periodMultiplier_def]
  positivity

/-- For `k ≥ 4`, `periodMultiplier k = 4 * rotatingMemoryFib k k`. -/
theorem periodMultiplier_eq_four_mul {k : ℕ} (hk : 4 ≤ k) :
    periodMultiplier k = 4 * rotatingMemoryFib k k := by
  rw [periodMultiplier_def, rotatingMemoryFib_self_of_four_le hk]
  have hexp : k - 2 = (k - 4) + 2 := by omega
  rw [hexp, pow_add]
  ring

private theorem rotatingMemoryFib_add_eq_two_pow_mul {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ∀ t : ℕ, (∀ i, 1 ≤ i → i ≤ t → (m + i) % k ≠ 0) →
      rotatingMemoryFib k (m + t) = 2 ^ t * rotatingMemoryFib k m
  | 0, _ => by simp
  | t + 1, hno => by
    have hprev := rotatingMemoryFib_add_eq_two_pow_mul hk hm t
      (fun i hi1 hit ↦ hno i hi1 (by omega))
    have hstep : rotatingMemoryFib k (m + (t + 1)) = 2 * rotatingMemoryFib k (m + t) := by
      simpa [Nat.add_assoc] using
        rotatingMemoryFib_eq_two_mul_pred hk (by omega) (hno (t + 1) (by omega) le_rfl)
    rw [hstep, hprev, pow_succ']
    ring

/-- **Period-collapse theorem**: for `k ≥ 2` and `n ≥ k`,
`R_{n+k}^(k) = periodMultiplier k * R_n^(k)`. -/
theorem rotatingMemoryFib_add_period {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    rotatingMemoryFib k (n + k) = periodMultiplier k * rotatingMemoryFib k n := by
  set a := k - n % k - 1
  set b := n % k
  have hrk : n % k < k := Nat.mod_lt n (by omega)
  have hab : a + b = k - 1 := by omega
  have hleft : rotatingMemoryFib k (n + a) = 2 ^ a * rotatingMemoryFib k n := by
    refine rotatingMemoryFib_add_eq_two_pow_mul hk (by omega) a fun i hi1 hia ↦ ?_
    have hdiv_mod : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hsum : n + i = k * (n / k) + (n % k + i) := by omega
    have hlt : n % k + i < k := by omega
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    omega
  have hdiv_mod : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hsum_reset : n + a + 1 = k * (n / k + 1) := by
    rw [Nat.mul_add, mul_one]
    omega
  have hreset_mod : (n + a + 1) % k = 0 := by
    rw [hsum_reset, Nat.mul_mod_right]
  have hq_pos : 1 ≤ n / k := Nat.div_pos hn (by omega)
  have h4 : 4 ≤ n + a + 1 := by
    rw [hsum_reset]
    exact le_trans (by decide : 4 ≤ 2 * (1 + 1)) (Nat.mul_le_mul hk (Nat.succ_le_succ hq_pos))
  have hreset :
      2 * rotatingMemoryFib k (n + a + 1) = 3 * rotatingMemoryFib k (n + a) := by
    simpa [Nat.add_sub_cancel] using
      two_mul_rotatingMemoryFib_eq_three_mul_pred hk h4 hreset_mod
  have hright : rotatingMemoryFib k (n + a + 1 + b) =
      2 ^ b * rotatingMemoryFib k (n + a + 1) := by
    refine rotatingMemoryFib_add_eq_two_pow_mul hk (by omega) b fun i hi1 hib ↦ ?_
    have hdiv_mod : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hsum : n + a + 1 + i = k * (n / k + 1) + i := by
      rw [Nat.mul_add, mul_one]
      omega
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have hnk : n + a + 1 + b = n + k := by omega
  have htwo_mul :
      2 * rotatingMemoryFib k (n + k) = 2 * (periodMultiplier k * rotatingMemoryFib k n) :=
    calc
      2 * rotatingMemoryFib k (n + k) = 2 * rotatingMemoryFib k (n + a + 1 + b) := by rw [hnk]
      _ = 2 ^ b * (2 * rotatingMemoryFib k (n + a + 1)) := by rw [hright]; ring
      _ = 2 ^ b * (3 * (2 ^ a * rotatingMemoryFib k n)) := by rw [hreset, hleft]
      _ = 3 * 2 ^ (a + b) * rotatingMemoryFib k n := by rw [pow_add]; ring
      _ = 3 * 2 ^ (k - 1) * rotatingMemoryFib k n := by rw [hab]
      _ = 2 * (periodMultiplier k * rotatingMemoryFib k n) := by
        rw [periodMultiplier_def]
        have hexp : k - 1 = (k - 2) + 1 := by omega
        rw [hexp, pow_succ']
        ring
  exact Nat.mul_left_cancel Nat.zero_lt_two htwo_mul

/-- Characteristic polynomial `X ^ k - C (c_k : ℤ)` of the collapsed recurrence. -/
noncomputable def rmCollapsePoly (k : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ k - Polynomial.C (periodMultiplier k : ℤ)

/-- Explicit formula for `rmCollapsePoly`. -/
theorem rmCollapsePoly_def (k : ℕ) :
    rmCollapsePoly k = Polynomial.X ^ k - Polynomial.C (periodMultiplier k : ℤ) :=
  rfl

/-- Evaluation formula for `rmCollapsePoly`. -/
@[simp]
theorem eval_rmCollapsePoly (k : ℕ) (x : ℤ) :
    (rmCollapsePoly k).eval x = x ^ k - (periodMultiplier k : ℤ) := by
  simp [rmCollapsePoly]

/-- For `1 ≤ k`, `rmCollapsePoly k` is monic. -/
theorem monic_rmCollapsePoly {k : ℕ} (hk : 1 ≤ k) : (rmCollapsePoly k).Monic :=
  Polynomial.monic_X_pow_sub_C _ (by omega)

/-- The `natDegree` of `rmCollapsePoly k` equals `k`. -/
@[simp]
theorem natDegree_rmCollapsePoly (k : ℕ) : (rmCollapsePoly k).natDegree = k :=
  Polynomial.natDegree_X_pow_sub_C (R := ℤ) _

/-- The collapsed linear recurrence `LinearRecurrence.ofMonic (rmCollapsePoly k)` over `ℤ`. -/
noncomputable def rmCollapseRecurrence (k : ℕ) : LinearRecurrence ℤ :=
  LinearRecurrence.ofMonic (rmCollapsePoly k)

/-- Explicit formula for `rmCollapseRecurrence`. -/
theorem rmCollapseRecurrence_def (k : ℕ) :
    rmCollapseRecurrence k = LinearRecurrence.ofMonic (rmCollapsePoly k) :=
  rfl

/-- For `1 ≤ k`, the characteristic polynomial of `rmCollapseRecurrence k` is `rmCollapsePoly k`. -/
@[simp]
theorem rmCollapseRecurrence_charPoly {k : ℕ} (hk : 1 ≤ k) :
    (rmCollapseRecurrence k).charPoly = rmCollapsePoly k :=
  LinearRecurrence.charPoly_ofMonic (monic_rmCollapsePoly hk)

/-- The order of `rmCollapseRecurrence k` equals `k`. -/
@[simp, grind =]
theorem rmCollapseRecurrence_order (k : ℕ) :
    (rmCollapseRecurrence k).order = k := by
  rw [rmCollapseRecurrence_def, LinearRecurrence.ofMonic_order, natDegree_rmCollapsePoly]

/-- Coefficients of `rmCollapseRecurrence k`: `(c_k : ℤ)` at index `0` and `0` elsewhere. -/
theorem rmCollapseRecurrence_coeffs (k : ℕ) (i : Fin (rmCollapseRecurrence k).order) :
    (rmCollapseRecurrence k).coeffs i = if (i : ℕ) = 0 then (periodMultiplier k : ℤ) else 0 := by
  have hord : (rmCollapseRecurrence k).order = k := rmCollapseRecurrence_order k
  have hi : (i : ℕ) < k := lt_of_lt_of_eq i.isLt hord
  have hcoeff : (rmCollapseRecurrence k).coeffs i = -(rmCollapsePoly k).coeff i :=
    LinearRecurrence.ofMonic_coeffs (rmCollapsePoly k) i
  rw [hcoeff, rmCollapsePoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right hi.ne, Polynomial.coeff_C, zero_sub]
  split_ifs <;> simp

/-- For `k ≥ 2`, the `k`-shifted sequence `n ↦ (R_{n+k}^(k) : ℤ)` solves
`rmCollapseRecurrence k`. -/
theorem rmCollapseRecurrence_isSolution {k : ℕ} (hk : 2 ≤ k) :
    (rmCollapseRecurrence k).IsSolution (fun n ↦ (rotatingMemoryFib k (n + k) : ℤ)) := by
  intro n
  have hord : (rmCollapseRecurrence k).order = k := rmCollapseRecurrence_order k
  have hkpos : 0 < k := by omega
  have hsum :
      ∑ i : Fin (rmCollapseRecurrence k).order,
          (rmCollapseRecurrence k).coeffs i * (rotatingMemoryFib k (n + (i : ℕ) + k) : ℤ) =
        (periodMultiplier k : ℤ) * (rotatingMemoryFib k (n + k) : ℤ) := by
    rw [Finset.sum_eq_single ⟨0, hord.symm ▸ hkpos⟩]
    · simp [rmCollapseRecurrence_coeffs]
    · intro i _ hne
      have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      simp [rmCollapseRecurrence_coeffs, hi0]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hlhs :
      (rotatingMemoryFib k (n + (rmCollapseRecurrence k).order + k) : ℤ) =
        (rotatingMemoryFib k (n + k + k) : ℤ) := by
    rw [hord]
  have hcol :
      (rotatingMemoryFib k (n + k + k) : ℤ) =
        (periodMultiplier k : ℤ) * (rotatingMemoryFib k (n + k) : ℤ) := by
    exact_mod_cast rotatingMemoryFib_add_period hk (Nat.le_add_left k n)
  change (rotatingMemoryFib k (n + (rmCollapseRecurrence k).order + k) : ℤ) =
    ∑ i : Fin (rmCollapseRecurrence k).order,
      (rmCollapseRecurrence k).coeffs i * (rotatingMemoryFib k (n + (i : ℕ) + k) : ℤ)
  rw [hlhs, hsum, hcol]

/-- Full characteristic polynomial `X ^ k * rmCollapsePoly k` annihilating the unshifted
sequence. -/
noncomputable def rmFullPoly (k : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ k * rmCollapsePoly k

/-- Explicit formula for `rmFullPoly`. -/
theorem rmFullPoly_def (k : ℕ) :
    rmFullPoly k = Polynomial.X ^ k * rmCollapsePoly k :=
  rfl

/-- Evaluation formula for `rmFullPoly`. -/
@[simp]
theorem eval_rmFullPoly (k : ℕ) (x : ℤ) :
    (rmFullPoly k).eval x = x ^ k * (x ^ k - (periodMultiplier k : ℤ)) := by
  simp [rmFullPoly]

/-- For `1 ≤ k`, `rmFullPoly k` is monic. -/
theorem monic_rmFullPoly {k : ℕ} (hk : 1 ≤ k) : (rmFullPoly k).Monic :=
  (Polynomial.monic_X_pow k).mul (monic_rmCollapsePoly hk)

/-- The full linear recurrence `LinearRecurrence.ofMonic (rmFullPoly k)` over `ℤ`. -/
noncomputable def rmFullRecurrence (k : ℕ) : LinearRecurrence ℤ :=
  LinearRecurrence.ofMonic (rmFullPoly k)

/-- Explicit formula for `rmFullRecurrence`. -/
theorem rmFullRecurrence_def (k : ℕ) :
    rmFullRecurrence k = LinearRecurrence.ofMonic (rmFullPoly k) :=
  rfl

/-- For `1 ≤ k`, the characteristic polynomial of `rmFullRecurrence k` is `rmFullPoly k`. -/
@[simp]
theorem rmFullRecurrence_charPoly {k : ℕ} (hk : 1 ≤ k) :
    (rmFullRecurrence k).charPoly = rmFullPoly k :=
  LinearRecurrence.charPoly_ofMonic (monic_rmFullPoly hk)

/-- For `1 ≤ k`, the order of `rmFullRecurrence k` equals `2 * k`. -/
@[simp, grind =]
theorem rmFullRecurrence_order {k : ℕ} (hk : 1 ≤ k) :
    (rmFullRecurrence k).order = 2 * k := by
  rw [rmFullRecurrence_def, LinearRecurrence.ofMonic_order, rmFullPoly_def,
    (Polynomial.monic_X_pow k).natDegree_mul (monic_rmCollapsePoly hk),
    Polynomial.natDegree_X_pow, natDegree_rmCollapsePoly, two_mul]

/-- Coefficients of `rmFullRecurrence k`: `(c_k : ℤ)` at index `k` and `0` elsewhere. -/
theorem rmFullRecurrence_coeffs (k : ℕ) (i : Fin (rmFullRecurrence k).order) :
    (rmFullRecurrence k).coeffs i = if (i : ℕ) = k then (periodMultiplier k : ℤ) else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hord0 : (rmFullRecurrence 0).order = 0 := by
      rw [rmFullRecurrence_def, LinearRecurrence.ofMonic_order, rmFullPoly_def, pow_zero, one_mul,
        natDegree_rmCollapsePoly]
    exact Fin.elim0 (i.cast hord0)
  · have hord : (rmFullRecurrence k).order = 2 * k := rmFullRecurrence_order hk
    have hi : (i : ℕ) < 2 * k := lt_of_lt_of_eq i.isLt hord
    have hcoeff : (rmFullRecurrence k).coeffs i = -(rmFullPoly k).coeff i :=
      LinearRecurrence.ofMonic_coeffs (rmFullPoly k) i
    rw [hcoeff, rmFullPoly_def, rmCollapsePoly_def, mul_sub, ← pow_add, ← two_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right hi.ne, zero_sub,
      mul_comm (Polynomial.X ^ k), Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp

/-- For `k ≥ 2`, the unshifted sequence `n ↦ (R_n^(k) : ℤ)` solves `rmFullRecurrence k`. -/
theorem rmFullRecurrence_isSolution {k : ℕ} (hk : 2 ≤ k) :
    (rmFullRecurrence k).IsSolution (fun n ↦ (rotatingMemoryFib k n : ℤ)) := by
  have hk1 : 1 ≤ k := by omega
  refine (LinearRecurrence.isSolution_iff_shift_of_charPoly_eq_X_pow_mul
    (monic_rmCollapsePoly hk1) (by rw [rmFullRecurrence_charPoly hk1, rmFullPoly_def])).mpr ?_
  simpa [rmCollapseRecurrence_def] using rmCollapseRecurrence_isSolution hk

/-- For every `k ≥ 1`, `n ↦ (R_n^(k) : ℤ)` is C-finite over `ℤ`. -/
theorem isCFinite_rotatingMemoryFib {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.IsCFinite (fun n ↦ (rotatingMemoryFib k n : ℤ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [LinearRecurrence.isCFinite_iff]
    refine ⟨⟨2, ![1, 1]⟩, fun n ↦ ?_⟩
    simp only [Fin.sum_univ_two, Fin.val_zero, add_zero, Matrix.cons_val_zero, Fin.val_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, rotatingMemoryFib_one_eq_fib]
    exact_mod_cast (by rw [Nat.fib_add_two] : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1))
  · exact (rmFullRecurrence_isSolution hk2).isCFinite

end PeriodCollapse

/-! ### Geometric Subsequences, 3-Smoothness, and Consecutive Term Ratios -/

section SubsequencesAndRatios

/-- First block after the initial transient: for `k ≥ 2` and `r < k`,
`R_{k + r}^(k) = 2 ^ r * R_k^(k)`. -/
theorem rotatingMemoryFib_period_add {k r : ℕ} (hk : 2 ≤ k) (hr : r < k) :
    rotatingMemoryFib k (k + r) = 2 ^ r * rotatingMemoryFib k k := by
  refine rotatingMemoryFib_add_eq_two_pow_mul hk hk r fun i hi1 hir ↦ ?_
  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Geometric residue-class subsequences: for `k ≥ 2`, `q ≥ 1`, and `r < k`,
`R_{q * k + r}^(k) = 2 ^ r * R_k^(k) * c_k ^ (q - 1)`. -/
theorem rotatingMemoryFib_mul_add {k q r : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hr : r < k) :
    rotatingMemoryFib k (q * k + r) =
      2 ^ r * rotatingMemoryFib k k * periodMultiplier k ^ (q - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  induction m with
  | zero =>
    simp [rotatingMemoryFib_period_add hk hr]
  | succ m ih =>
    have hq' : 1 ≤ m + 1 := by omega
    have hprev := ih hq'
    have hidx : (m + 1 + 1) * k + r = ((m + 1) * k + r) + k := by ring
    have hge : k ≤ (m + 1) * k + r :=
      Nat.le_trans (Nat.le_mul_of_pos_left k hq') (Nat.le_add_right _ _)
    rw [hidx, rotatingMemoryFib_add_period hk hge, hprev]
    have hsub : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
    rw [hsub, pow_succ']
    ring

/-- Explicit closed form for `k ≥ 4`, `q ≥ 1`, and `r < k`:
`R_{q * k + r}^(k) = 3 ^ q * 2 ^ ((k - 2) * q + r - 2)`. -/
theorem rotatingMemoryFib_mul_add_of_four_le {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q) (hr : r < k) :
    rotatingMemoryFib k (q * k + r) = 3 ^ q * 2 ^ ((k - 2) * q + r - 2) := by
  rw [rotatingMemoryFib_mul_add (by omega) hq hr, rotatingMemoryFib_self_of_four_le hk,
    periodMultiplier_def, mul_pow]
  have h1 : q = 1 + (q - 1) := by omega
  have h2 : (k - 2) * q + r - 2 = r + (k - 4) + (k - 2) * (q - 1) := by
    have hk2 : 2 ≤ k - 2 := by omega
    have hmul : (k - 2) * q = (k - 2) * (q - 1) + (k - 2) := by
      conv_lhs => rw [h1, mul_add, mul_one, add_comm]
    omega
  rw [h2, pow_add, pow_add, ← pow_mul]
  conv_lhs =>
    calc
      2 ^ r * (3 * 2 ^ (k - 4)) * (3 ^ (q - 1) * 2 ^ ((k - 2) * (q - 1))) =
          (3 * 3 ^ (q - 1)) * (2 ^ r * 2 ^ (k - 4) * 2 ^ ((k - 2) * (q - 1))) := by ring
      _ = 3 ^ q * (2 ^ r * 2 ^ (k - 4) * 2 ^ ((k - 2) * (q - 1))) := by
        rw [← pow_succ', show (q - 1) + 1 = q by omega]

private theorem pow_mul_pow_mem_smoothNumbers_four (a b : ℕ) :
    3 ^ a * 2 ^ b ∈ Nat.smoothNumbers 4 := by
  rw [Nat.mem_smoothNumbers_succ_iff]
  refine ⟨by positivity, fun p hp hdiv ↦ ?_⟩
  rcases hp.dvd_mul.mp hdiv with h3 | h2
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    omega
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega

/-- For `k ≥ 4` and `n ≥ k`, every term `R_n^(k)` is `3`-smooth (`∈ Nat.smoothNumbers 4`). -/
theorem mem_smoothNumbers_four_rotatingMemoryFib {k n : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) :
    rotatingMemoryFib k n ∈ Nat.smoothNumbers 4 := by
  have hdiv : (n / k) * k + n % k = n := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n k
  have hq : 1 ≤ n / k := Nat.div_pos hn (by omega)
  have hr : n % k < k := Nat.mod_lt n (by omega)
  rw [← hdiv, rotatingMemoryFib_mul_add_of_four_le hk hq hr]
  exact pow_mul_pow_mem_smoothNumbers_four _ _

/-- For all `k ≥ 2` and `n ≥ 1`, every term `R_n^(k)` is `3`-smooth (`∈ Nat.smoothNumbers 4`). -/
theorem mem_smoothNumbers_four_rotatingMemoryFib_of_two_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    rotatingMemoryFib k n ∈ Nat.smoothNumbers 4 := by
  rcases lt_or_ge n k with hlt | hge
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · simpa using Nat.mem_smoothNumbers_of_lt Nat.zero_lt_one (by decide : 1 < 4)
    · rw [rotatingMemoryFib_initial_lt (by omega) hn2 (by omega)]
      simpa using pow_mul_pow_mem_smoothNumbers_four 0 (n - 2)
  · by_cases hk4 : 4 ≤ k
    · exact mem_smoothNumbers_four_rotatingMemoryFib hk4 hge
    · have hdiv : (n / k) * k + n % k = n := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod n k
      have hq : 1 ≤ n / k := Nat.div_pos hge (by omega)
      have hr : n % k < k := Nat.mod_lt n (by omega)
      rw [← hdiv, rotatingMemoryFib_mul_add hk hq hr]
      have hk23 : k = 2 ∨ k = 3 := by omega
      rcases hk23 with rfl | rfl
      · rw [rotatingMemoryFib_two_two, periodMultiplier_two, mul_one, mul_comm]
        exact pow_mul_pow_mem_smoothNumbers_four (n / 2 - 1) (n % 2)
      · have hval :
            2 ^ (n % 3) * rotatingMemoryFib 3 3 * periodMultiplier 3 ^ (n / 3 - 1) =
              3 ^ (n / 3 - 1) * 2 ^ (n % 3 + 1 + (n / 3 - 1)) := by
          rw [rotatingMemoryFib_three_three, periodMultiplier_three]
          have h6 : (6 : ℕ) = 3 * 2 := rfl
          rw [h6, mul_pow, pow_add, pow_add]
          ring
        rw [hval]
        exact pow_mul_pow_mem_smoothNumbers_four _ _

/-- Exact consecutive term ratios from `n ≥ 4`: for `k ≥ 2`,
`R_n^(k) / R_{n-1}^(k) = 3 / 2` if `n % k = 0` and `2` otherwise. -/
theorem rotatingMemoryFib_div_pred {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) :
    (rotatingMemoryFib k n : ℚ) / rotatingMemoryFib k (n - 1) =
      if n % k = 0 then 3 / 2 else 2 := by
  have hne : (rotatingMemoryFib k (n - 1) : ℚ) ≠ 0 := by
    exact_mod_cast rotatingMemoryFib_ne_zero k (by omega)
  split_ifs with hmod
  · rw [cast_rotatingMemoryFib_eq_three_div_two_mul_pred hk hn hmod, mul_div_cancel_right₀ _ hne]
  · have hnat := rotatingMemoryFib_eq_two_mul_pred hk (by omega) hmod
    have hrat : (rotatingMemoryFib k n : ℚ) = (2 : ℚ) * rotatingMemoryFib k (n - 1) := by
      exact_mod_cast hnat
    rw [hrat, mul_div_cancel_right₀ _ hne]

/-- For `k ≥ 2` and `n ≥ 4`, the consecutive term ratio `R_n^(k) / R_{n-1}^(k)` is periodic
with period `k`. -/
theorem rotatingMemoryFib_add_period_div_pred {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) :
    (rotatingMemoryFib k (n + k) : ℚ) / rotatingMemoryFib k (n + k - 1) =
      (rotatingMemoryFib k n : ℚ) / rotatingMemoryFib k (n - 1) := by
  rw [rotatingMemoryFib_div_pred hk (by omega), rotatingMemoryFib_div_pred hk hn,
    Nat.add_mod_right]

end SubsequencesAndRatios

end Papers.arxiv_2609_12569.RotatingMemoryFib
