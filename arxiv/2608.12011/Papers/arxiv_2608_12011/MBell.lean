module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vencislav Popov, "$m$-Bell and $m$-Stirling
   numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the
   Conway--Maxwell--Poisson distribution", arXiv:2608.12011, https://arxiv.org/abs/2608.12011.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generalized $m$-Bell Sequences and Exponential Generating Functions

This module formalizes the foundational theory of $m$-Bell sequences from Vencislav Popov's
preprint (`arXiv:2608.12011`), under standard Lean axioms.

## Main definitions

* `binomTransform` and `leftShift`: the binomial transform and left-shift operators on sequences.
* `IsMBellSeq`: the $m$-binomial-shift invariance predicate
  `a (n + m) = ∑ k ≤ n, C(n, k) * m^(n - k) * a k`.
* `mBellPrim`: the primitive $m$-Bell sequences $B^{(m,r)}_n$ with $r$-th unit vector initial data.
* `mBell`: the composite $m$-Bell sequence $B^{(m)}_n = ∑ r < m, B^{(m,r)}_n$.
* `egfSeries`: formal exponential generating function in `PowerSeries R`.
* `egfFun`: real-analytic exponential generating function `∑' n, a n * x ^ n / n!`.

## Main results

* `binomTransform_iterate`, `leftShift_iterate`, and `isMBellSeq_iff_iterate`: characterization of
  $m$-Bell sequences via `binomTransform^[m] a = leftShift^[m] a`.
* `isMBellSeq_iff_sum_mBellPrim` and `eq_of_isMBellSeq_of_lt`: spanning and uniqueness of
  $m$-Bell sequences from their first $m$ values.
* `mBell_one_eq_bell`: recovery of the classical Bell numbers `Nat.bell` when `m = 1`.
* Concrete tables for `m = 2, 3, 4` matching `tab-mbell-numbers` and Section 3.
* `egfSeries_iterate_derivative_eq_iff`: formal ODE `(d/dX)^[m] A = (exp)^m * A ↔ IsMBellSeq m a`.
* `analyticOnNhd_egfFun_of_isMBellSeq`, `contDiff_egfFun_of_isMBellSeq`, and
  `iteratedDeriv_egfFun_of_isMBellSeq`: entire analyticity and the analytic ODE
  `iteratedDeriv m (egfFun a) x = Real.exp (m * x) * egfFun a x`, together with the `m = 1`
  specialization `egfFun_mBell_one`.

## Source correspondence

* Sections 1 and 2 (`eq:m-shift-recurrence`, `prop:mbell-egf`, `eq-bell-egf`).
* Section 3 (sequences A007472, A351143, A351028) and Section 7.1 (`tab-mbell-numbers`).
-/

@[expose] public section

namespace Papers.arxiv_2608_12011

open Finset Nat

/-! ### Binomial transform and left shift -/

/-- The binomial transform of a sequence `a : ℕ → R` over a semiring `R`. -/
def binomTransform {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k

theorem binomTransform_def {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    binomTransform a n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k := rfl

@[simp]
theorem binomTransform_zero {R : Type*} [Semiring R] (a : ℕ → R) :
    binomTransform a 0 = a 0 := by
  simp [binomTransform_def]

/-- The left-shift operator `(L a) n = a (n + 1)`. -/
def leftShift {α : Type*} (a : ℕ → α) (n : ℕ) : α := a (n + 1)

theorem leftShift_def {α : Type*} (a : ℕ → α) :
    leftShift a = fun n ↦ a (n + 1) := rfl

@[simp]
theorem leftShift_apply {α : Type*} (a : ℕ → α) (n : ℕ) :
    leftShift a n = a (n + 1) := rfl

/-- Iterating the left-shift operator `m` times shifts indices by `m`. -/
@[simp]
theorem leftShift_iterate {α : Type*} (a : ℕ → α) (m n : ℕ) :
    (leftShift^[m] a) n = a (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', leftShift_apply, ih, add_assoc, add_comm 1 m]

/-- Iterating the binomial transform `m` times yields the `m`-binomial transform formula. -/
theorem binomTransform_iterate {R : Type*} [Semiring R] (a : ℕ → R) (m n : ℕ) :
    (binomTransform^[m] a) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (m : R) ^ (n - k) * a k := by
  induction m generalizing n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
      have hne : n - k ≠ 0 := Nat.sub_ne_zero_of_lt hlt
      simp [zero_pow hne]
    · intro hn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  | succ m ih =>
    rw [Function.iterate_succ_apply', binomTransform_def]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (binomTransform^[m] a) j =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose j : R) * ((j.choose k : R) * (m : R) ^ (j - k) * a k) := by
      intro j hj
      have hjn : j ≤ n := by
        simp only [Finset.mem_range] at hj
        omega
      rw [ih j, Finset.mul_sum]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) ?_
      intro k _ hkj
      have hjk : j < k := by
        rw [Finset.mem_range, not_lt] at hkj
        exact hkj
      simp [Nat.choose_eq_zero_of_lt hjk]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (n.choose j : R) * ((j.choose k : R) * (m : R) ^ (j - k) * a k) =
          if k ≤ j then
            ((n.choose k : R) * (((n - k).choose (j - k) : R) * (m : R) ^ (j - k))) * a k
          else 0 := by
      intro j _
      split_ifs with hkj
      · have hcm := congrArg (Nat.cast (R := R)) (Nat.choose_mul (n := n) hkj)
        push_cast at hcm
        rw [← mul_assoc, ← mul_assoc, hcm]
        simp only [mul_assoc]
      · have hjk : j < k := lt_of_not_ge hkj
        simp [Nat.choose_eq_zero_of_lt hjk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hbij :
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ k ≤ j),
          ((n.choose k : R) * (((n - k).choose (j - k) : R) * (m : R) ^ (j - k))) * a k =
        ∑ i ∈ Finset.range (n - k + 1),
          ((n.choose k : R) * (((n - k).choose i : R) * (m : R) ^ i)) * a k := by
      refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_filter] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨i + k, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · intro j _
        rfl
    rw [hbij, ← Finset.sum_mul, ← Finset.mul_sum]
    have hpow :
        ∑ i ∈ Finset.range (n - k + 1), ((n - k).choose i : R) * (m : R) ^ i =
          ((m : R) + 1) ^ (n - k) := by
      have hcomm : Commute (m : R) 1 := Commute.one_right (m : R)
      have h := (hcomm.add_pow (n - k)).symm
      simp only [one_pow, mul_one] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Nat.cast_commute ((n - k).choose i) ((m : R) ^ i)).eq
    rw [hpow, ← Nat.cast_succ, mul_assoc]

/-! ### The $m$-Bell recurrence predicate and sequences -/

/-- A sequence `a : ℕ → R` is an $m$-Bell sequence (or $m$-binomial-shift sequence) if
`a (n + m) = ∑ k ≤ n, C(n, k) * m^(n - k) * a k` for every `n : ℕ`. -/
def IsMBellSeq {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R) : Prop :=
  ∀ n : ℕ, a (n + m) =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (m : R) ^ (n - k) * a k

theorem isMBellSeq_def {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R) :
    IsMBellSeq m a ↔
      ∀ n : ℕ, a (n + m) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (m : R) ^ (n - k) * a k := Iff.rfl

/-- `IsMBellSeq m a` is equivalent to `binomTransform^[m] a = leftShift^[m] a`. -/
theorem isMBellSeq_iff_iterate {R : Type*} [Semiring R] (m : ℕ) (a : ℕ → R) :
    IsMBellSeq m a ↔ binomTransform^[m] a = leftShift^[m] a := by
  rw [isMBellSeq_def, funext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [binomTransform_iterate, leftShift_iterate, eq_comm]

/-- The $r$-th primitive $m$-Bell sequence $B^{(m,r)}_n$, defined by strong recursion on `n`
with initial values `δ_{n,r}` for `n < m`. Returns `0` for `m = 0` and `n ≥ 0`. -/
def mBellPrim (m r : ℕ) : ℕ → ℕ
  | n =>
    if n < m then if n = r then 1 else 0
    else if m = 0 then 0
    else ∑ k ∈ (Finset.range (n - m + 1)).attach,
      (n - m).choose k.1 * m ^ (n - m - k.1) * mBellPrim m r k.1
termination_by n => n
decreasing_by
  have hk : k.1 < n - m + 1 := Finset.mem_range.mp k.2
  omega

theorem mBellPrim_def (m r n : ℕ) :
    mBellPrim m r n =
      if n < m then (if n = r then 1 else 0)
      else if m = 0 then 0
      else ∑ k ∈ Finset.range (n - m + 1),
        (n - m).choose k * m ^ (n - m - k) * mBellPrim m r k := by
  conv_lhs => rw [mBellPrim]
  by_cases h1 : n < m
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : m = 0
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      exact Finset.sum_attach (Finset.range (n - m + 1))
        (fun k ↦ (n - m).choose k * m ^ (n - m - k) * mBellPrim m r k)

@[simp]
theorem mBellPrim_lt {m r n : ℕ} (h : n < m) :
    mBellPrim m r n = if n = r then 1 else 0 := by
  rw [mBellPrim_def, ite_eq_left h]

@[simp]
theorem mBellPrim_zero_left (r n : ℕ) : mBellPrim 0 r n = 0 := by
  simp [mBellPrim_def]

theorem mBellPrim_add {m : ℕ} (hm : 1 ≤ m) (r n : ℕ) :
    mBellPrim m r (n + m) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * m ^ (n - k) * mBellPrim m r k := by
  rw [mBellPrim_def]
  have h1 : ¬ n + m < m := by omega
  have h2 : m ≠ 0 := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  simp

theorem isMBellSeq_mBellPrim {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    IsMBellSeq m (mBellPrim m r) := by
  rw [isMBellSeq_def]
  intro n
  simpa using mBellPrim_add hm r n

theorem isMBellSeq_cast_mBellPrim {R : Type*} [Semiring R] {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    IsMBellSeq m (fun n ↦ (mBellPrim m r n : R)) := by
  rw [isMBellSeq_def]
  intro n
  have h := congrArg (Nat.cast (R := R)) (mBellPrim_add hm r n)
  push_cast at h
  exact h

/-- The composite $m$-Bell sequence $B^{(m)}_n = \sum_{r=0}^{m-1} B^{(m,r)}_n$. -/
def mBell (m n : ℕ) : ℕ :=
  ∑ r ∈ Finset.range m, mBellPrim m r n

theorem mBell_def (m n : ℕ) :
    mBell m n = ∑ r ∈ Finset.range m, mBellPrim m r n := rfl

@[simp]
theorem mBell_zero_left (n : ℕ) : mBell 0 n = 0 := by
  simp [mBell_def]

@[simp]
theorem mBell_lt {m n : ℕ} (h : n < m) : mBell m n = 1 := by
  rw [mBell_def]
  have hterm : ∀ r ∈ Finset.range m, mBellPrim m r n = if n = r then 1 else 0 :=
    fun r _ ↦ mBellPrim_lt h
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.mem_range.mpr h]

theorem mBell_add {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    mBell m (n + m) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * m ^ (n - k) * mBell m k := by
  simp only [mBell_def, mBellPrim_add hm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Finset.mul_sum]

theorem isMBellSeq_mBell {m : ℕ} (hm : 1 ≤ m) : IsMBellSeq m (mBell m) := by
  rw [isMBellSeq_def]
  intro n
  simpa using mBell_add hm n

theorem isMBellSeq_cast_mBell {R : Type*} [Semiring R] {m : ℕ} (hm : 1 ≤ m) :
    IsMBellSeq m (fun n ↦ (mBell m n : R)) := by
  rw [isMBellSeq_def]
  intro n
  have h := congrArg (Nat.cast (R := R)) (mBell_add hm n)
  push_cast at h
  exact h

/-- For `m = 1`, the composite $1$-Bell sequence coincides with `Nat.bell`. -/
theorem mBell_one_eq_bell (n : ℕ) : mBell 1 n = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [mBell_add (le_refl 1) n, Nat.bell_succ, ← Nat.range_succ_eq_Iic,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : n + 1 - 1 - k = n - k := by omega
      rw [hsub1, one_pow, mul_one, Nat.choose_symm hk_le, ih (n - k) (by omega)]

/-- Every $m$-Bell sequence (`1 ≤ m`) is uniquely spanned by the primitive sequences
`mBellPrim m r` (`r < m`) with coefficients given by its first `m` values. -/
theorem isMBellSeq_iff_sum_mBellPrim {R : Type*} [Semiring R] {m : ℕ} (hm : 1 ≤ m)
    (a : ℕ → R) :
    IsMBellSeq m a ↔
      ∀ n : ℕ, a n = ∑ r ∈ Finset.range m, (mBellPrim m r n : R) * a r := by
  constructor
  · intro ha n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < m
      · have hterm : ∀ r ∈ Finset.range m,
            (mBellPrim m r n : R) * a r = if n = r then a r else 0 := by
          intro r _
          rw [mBellPrim_lt hn]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm]
        simp [Finset.mem_range.mpr hn]
      · have hm_le : m ≤ n := le_of_not_gt hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm_le
        rw [ha k]
        have hstep : ∀ j ∈ Finset.range (k + 1),
            (k.choose j : R) * (m : R) ^ (k - j) * a j =
              ∑ r ∈ Finset.range m,
                ((k.choose j : R) * (m : R) ^ (k - j) * (mBellPrim m r j : R)) * a r := by
          intro j hj
          have hj_lt : j < k + m := by
            rw [Finset.mem_range] at hj
            omega
          rw [ih j hj_lt, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [mul_assoc]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_mul]
        congr 1
        have hcast := congrArg (Nat.cast (R := R)) (mBellPrim_add hm r k)
        push_cast at hcast
        exact hcast.symm
  · intro h
    rw [isMBellSeq_def]
    intro n
    rw [h (n + m)]
    have hstep : ∀ r ∈ Finset.range m,
        (mBellPrim m r (n + m) : R) * a r =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (m : R) ^ (n - k) * ((mBellPrim m r k : R) * a r) := by
      intro r _
      have hcast := congrArg (Nat.cast (R := R)) (mBellPrim_add hm r n)
      push_cast at hcast
      rw [hcast, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← h k]

/-- Two $m$-Bell sequences (`1 ≤ m`) agreeing on `0, ..., m - 1` are equal everywhere. -/
theorem eq_of_isMBellSeq_of_lt {R : Type*} [Semiring R] {m : ℕ} (hm : 1 ≤ m)
    {a b : ℕ → R} (ha : IsMBellSeq m a) (hb : IsMBellSeq m b)
    (h0 : ∀ r < m, a r = b r) : a = b := by
  ext n
  rw [(isMBellSeq_iff_sum_mBellPrim hm a).mp ha n,
    (isMBellSeq_iff_sum_mBellPrim hm b).mp hb n]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [h0 r (Finset.mem_range.mp hr)]

/-! ### Concrete values (`tab-mbell-numbers` and Section 3) -/

/-- First 12 values of `mBell 2` (OEIS A007472). -/
theorem mBell_two_values :
    List.map (mBell 2) (List.range 12) =
      [1, 1, 1, 3, 9, 29, 105, 431, 1969, 9785, 52145, 296155] := by
  have h0 : mBell 2 0 = 1 := by simp
  have h1 : mBell 2 1 = 1 := by simp
  have h2 : mBell 2 2 = 1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0]; decide
  have h3 : mBell 2 3 = 3 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]; decide
  have h4 : mBell 2 4 = 9 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2]; decide
  have h5 : mBell 2 5 = 29 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3]; decide
  have h6 : mBell 2 6 = 105 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4]
    decide
  have h7 : mBell 2 7 = 431 := by
    rw [show (7 : ℕ) = 5 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5]
    decide
  have h8 : mBell 2 8 = 1969 := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6]
    decide
  have h9 : mBell 2 9 = 9785 := by
    rw [show (9 : ℕ) = 7 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3, h4, h5, h6, h7]
    decide
  have h10 : mBell 2 10 = 52145 := by
    rw [show (10 : ℕ) = 8 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3, h4, h5, h6, h7, h8]
    decide
  have h11 : mBell 2 11 = 296155 := by
    rw [show (11 : ℕ) = 9 + 2 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    decide
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- First 9 values of `mBellPrim 2 0` (OEIS A351143). -/
theorem mBellPrim_two_zero_values :
    List.map (mBellPrim 2 0) (List.range 9) = [1, 0, 1, 2, 5, 16, 61, 258, 1177] := by
  have h0 : mBellPrim 2 0 0 = 1 := by simp
  have h1 : mBellPrim 2 0 1 = 0 := by simp
  have h2 : mBellPrim 2 0 2 = 1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0]; decide
  have h3 : mBellPrim 2 0 3 = 2 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]; decide
  have h4 : mBellPrim 2 0 4 = 5 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2]; decide
  have h5 : mBellPrim 2 0 5 = 16 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3]; decide
  have h6 : mBellPrim 2 0 6 = 61 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4]
    decide
  have h7 : mBellPrim 2 0 7 = 258 := by
    rw [show (7 : ℕ) = 5 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5]
    decide
  have h8 : mBellPrim 2 0 8 = 1177 := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6]
    decide
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- First 10 values of `mBellPrim 2 1` (OEIS A351028). -/
theorem mBellPrim_two_one_values :
    List.map (mBellPrim 2 1) (List.range 10) = [0, 1, 0, 1, 4, 13, 44, 173, 792, 4009] := by
  have h0 : mBellPrim 2 1 0 = 0 := by simp
  have h1 : mBellPrim 2 1 1 = 1 := by simp
  have h2 : mBellPrim 2 1 2 = 0 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0]; decide
  have h3 : mBellPrim 2 1 3 = 1 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]; decide
  have h4 : mBellPrim 2 1 4 = 4 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2]; decide
  have h5 : mBellPrim 2 1 5 = 13 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3]; decide
  have h6 : mBellPrim 2 1 6 = 44 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4]
    decide
  have h7 : mBellPrim 2 1 7 = 173 := by
    rw [show (7 : ℕ) = 5 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5]
    decide
  have h8 : mBellPrim 2 1 8 = 792 := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6]
    decide
  have h9 : mBellPrim 2 1 9 = 4009 := by
    rw [show (9 : ℕ) = 7 + 2 from rfl, mBellPrim_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3, h4, h5, h6, h7]
    decide
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem isMBellSeq_three_list_twelve {a : ℕ → ℕ} (ha : IsMBellSeq 3 a)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : ℕ}
    (h0 : a 0 = v0) (h1 : a 1 = v1) (h2 : a 2 = v2)
    (h3 : v0 = v3)
    (h4 : 3 * v0 + v1 = v4)
    (h5 : 9 * v0 + 6 * v1 + v2 = v5)
    (h6 : 27 * v0 + 27 * v1 + 9 * v2 + v3 = v6)
    (h7 : 81 * v0 + 108 * v1 + 54 * v2 + 12 * v3 + v4 = v7)
    (h8 : 243 * v0 + 405 * v1 + 270 * v2 + 90 * v3 + 15 * v4 + v5 = v8)
    (h9 : 729 * v0 + 1458 * v1 + 1215 * v2 + 540 * v3 + 135 * v4 + 18 * v5 + v6 = v9)
    (h10 : 2187 * v0 + 5103 * v1 + 5103 * v2 + 2835 * v3 + 945 * v4 + 189 * v5 +
      21 * v6 + v7 = v10)
    (h11 : 6561 * v0 + 17496 * v1 + 20412 * v2 + 13608 * v3 + 5670 * v4 + 1512 * v5 +
      252 * v6 + 24 * v7 + v8 = v11) :
    List.map a (List.range 12) = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := by
  have h3' : a 3 = v3 := by
    rw [show (3 : ℕ) = 0 + 3 from rfl, ha 0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, ← h3,
      Nat.choose, Nat.cast_id]; ring
  have h4' : a 4 = v4 := by
    rw [show (4 : ℕ) = 1 + 3 from rfl, ha 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, ← h4,
      Nat.choose, Nat.cast_id]; ring
  have h5' : a 5 = v5 := by
    rw [show (5 : ℕ) = 2 + 3 from rfl, ha 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, ← h5,
      Nat.choose, Nat.cast_id]; ring
  have h6' : a 6 = v6 := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, ha 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3', ← h6,
      Nat.choose, Nat.cast_id]; ring
  have h7' : a 7 = v7 := by
    rw [show (7 : ℕ) = 4 + 3 from rfl, ha 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3', h4', ← h7, Nat.choose, Nat.cast_id]; ring
  have h8' : a 8 = v8 := by
    rw [show (8 : ℕ) = 5 + 3 from rfl, ha 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3', h4', h5', ← h8, Nat.choose, Nat.cast_id]; ring
  have h9' : a 9 = v9 := by
    rw [show (9 : ℕ) = 6 + 3 from rfl, ha 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3', h4', h5', h6', ← h9, Nat.choose, Nat.cast_id]; ring
  have h10' : a 10 = v10 := by
    rw [show (10 : ℕ) = 7 + 3 from rfl, ha 7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3', h4', h5', h6', h7', ← h10, Nat.choose, Nat.cast_id]; ring
  have h11' : a 11 = v11 := by
    rw [show (11 : ℕ) = 8 + 3 from rfl, ha 8]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3', h4', h5', h6', h7', h8', ← h11, Nat.choose, Nat.cast_id]; ring
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append,
    h0, h1, h2, h3', h4', h5', h6', h7', h8', h9', h10', h11']

/-- First 12 values of `mBell 3`. -/
theorem mBell_three_values :
    List.map (mBell 3) (List.range 12) =
      [1, 1, 1, 1, 4, 16, 64, 259, 1084, 4834, 23635, 128377] :=
  isMBellSeq_three_list_twelve (isMBellSeq_mBell (by omega))
    (by simp) (by simp) (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- First 12 values of `mBellPrim 3 0`. -/
theorem mBellPrim_three_zero_values :
    List.map (mBellPrim 3 0) (List.range 12) =
      [1, 0, 0, 1, 3, 9, 28, 96, 387, 1864, 10242, 60534] :=
  isMBellSeq_three_list_twelve (isMBellSeq_mBellPrim (by omega) 0)
    (by simp) (by simp) (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- First 12 values of `mBellPrim 3 1`. -/
theorem mBellPrim_three_one_values :
    List.map (mBellPrim 3 1) (List.range 12) =
      [0, 1, 0, 0, 1, 6, 27, 109, 426, 1728, 7858, 42084] :=
  isMBellSeq_three_list_twelve (isMBellSeq_mBellPrim (by omega) 1)
    (by simp) (by simp) (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- First 12 values of `mBellPrim 3 2`. -/
theorem mBellPrim_three_two_values :
    List.map (mBellPrim 3 2) (List.range 12) =
      [0, 0, 1, 0, 0, 1, 9, 54, 271, 1242, 5535, 25759] :=
  isMBellSeq_three_list_twelve (isMBellSeq_mBellPrim (by omega) 2)
    (by simp) (by simp) (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- First 12 values of `mBell 4`. -/
theorem mBell_four_values :
    List.map (mBell 4) (List.range 12) =
      [1, 1, 1, 1, 1, 5, 25, 125, 625, 3129, 15745, 80265] := by
  have h0 : mBell 4 0 = 1 := by simp
  have h1 : mBell 4 1 = 1 := by simp
  have h2 : mBell 4 2 = 1 := by simp
  have h3 : mBell 4 3 = 1 := by simp
  have h4 : mBell 4 4 = 1 := by
    rw [show (4 : ℕ) = 0 + 4 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0]; decide
  have h5 : mBell 4 5 = 5 := by
    rw [show (5 : ℕ) = 1 + 4 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]; decide
  have h6 : mBell 4 6 = 25 := by
    rw [show (6 : ℕ) = 2 + 4 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2]; decide
  have h7 : mBell 4 7 = 125 := by
    rw [show (7 : ℕ) = 3 + 4 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3]; decide
  have h8 : mBell 4 8 = 625 := by
    rw [show (8 : ℕ) = 4 + 4 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4]
    decide
  have h9 : mBell 4 9 = 3129 := by
    rw [show (9 : ℕ) = 5 + 4 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5]
    decide
  have h10 : mBell 4 10 = 15745 := by
    rw [show (10 : ℕ) = 6 + 4 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6]
    decide
  have h11 : mBell 4 11 = 80265 := by
    rw [show (11 : ℕ) = 7 + 4 from rfl, mBell_add (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      h0, h1, h2, h3, h4, h5, h6, h7]
    decide
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-! ### Formal power series e.g.f.s -/

/-- The formal exponential generating function `∑ a_n X^n / n!` in `PowerSeries R`. -/
noncomputable def egfSeries {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ a n * algebraMap ℚ R (1 / (n ! : ℚ))

theorem egfSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    egfSeries a = PowerSeries.mk fun n ↦ a n * algebraMap ℚ R (1 / (n ! : ℚ)) := rfl

@[simp]
theorem coeff_egfSeries {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (egfSeries a) = a n * algebraMap ℚ R (1 / (n ! : ℚ)) := by
  rw [egfSeries_def, PowerSeries.coeff_mk]

theorem coeff_egfSeries_field {R : Type*} [Field R] [CharZero R] (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (egfSeries a) = a n / (n ! : R) := by
  rw [coeff_egfSeries, map_div₀, map_one, map_natCast, mul_one_div]

theorem egfSeries_injective {R : Type*} [CommRing R] [Algebra ℚ R] :
    Function.Injective (egfSeries (R := R)) := by
  intro a b h
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [coeff_egfSeries, coeff_egfSeries] at hn
  have hmul := congrArg (· * algebraMap ℚ R (n ! : ℚ)) hn
  have hrat : (1 / (n ! : ℚ)) * (n ! : ℚ) = 1 := by
    have hne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne]
  have hcast : algebraMap ℚ R (1 / (n ! : ℚ)) * algebraMap ℚ R (n ! : ℚ) = 1 := by
    rw [← map_mul, hrat, map_one]
  have hmul' :
      a n * (algebraMap ℚ R (1 / (n ! : ℚ)) * algebraMap ℚ R (n ! : ℚ)) =
        b n * (algebraMap ℚ R (1 / (n ! : ℚ)) * algebraMap ℚ R (n ! : ℚ)) := by
    simpa only [mul_assoc] using hmul
  simpa only [hcast, mul_one] using hmul'

/-- Multiplying the formal e.g.f. by `PowerSeries.exp R` corresponds to the binomial
transform. -/
theorem egfSeries_binomTransform {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    egfSeries (binomTransform a) = PowerSeries.exp R * egfSeries a := by
  ext n
  rw [coeff_egfSeries, binomTransform_def, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul,
    ← Finset.sum_range_reflect (fun k ↦ PowerSeries.coeff k (PowerSeries.exp R) *
      PowerSeries.coeff (n - k) (egfSeries a)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [hsub1, hsub2, PowerSeries.coeff_exp, coeff_egfSeries]
  have hq :
      (1 / ((n - k)! : ℚ)) * (1 / (k ! : ℚ)) = (n.choose k : ℚ) * (1 / (n ! : ℚ)) := by
    have hchoose := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hkn)
    push_cast at hchoose
    have h1 : ((n - k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2, h3]
    linarith
  have hcast := congrArg (algebraMap ℚ R) hq
  rw [map_mul, map_mul, map_natCast] at hcast
  calc
    (n.choose k : R) * a k * algebraMap ℚ R (1 / (n ! : ℚ))
        = a k * ((n.choose k : R) * algebraMap ℚ R (1 / (n ! : ℚ))) := by ring
    _ = a k * (algebraMap ℚ R (1 / ((n - k)! : ℚ)) * algebraMap ℚ R (1 / (k ! : ℚ))) := by
        rw [← hcast]
    _ = algebraMap ℚ R (1 / ((n - k)! : ℚ)) * (a k * algebraMap ℚ R (1 / (k ! : ℚ))) := by
        ring

/-- Iterating the binomial transform `m` times multiplies the formal e.g.f. by `(exp R)^m`. -/
theorem egfSeries_binomTransform_iterate {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : ℕ → R) (m : ℕ) :
    egfSeries (binomTransform^[m] a) = PowerSeries.exp R ^ m * egfSeries a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', egfSeries_binomTransform, ih]
    ring

/-- Differentiating the formal e.g.f. corresponds to the left-shift operator. -/
theorem egfSeries_leftShift {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    egfSeries (leftShift a) = PowerSeries.derivative (egfSeries a) := by
  ext n
  rw [coeff_egfSeries, leftShift_apply, PowerSeries.coeff_derivative, coeff_egfSeries]
  have hq : (1 / ((n + 1)! : ℚ)) * ((n + 1 : ℕ) : ℚ) = 1 / (n ! : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    have h1 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp [h1, h2]
  have hcast := congrArg (algebraMap ℚ R) hq
  rw [map_mul, map_natCast] at hcast
  have hsucc : ((n + 1 : ℕ) : R) = (n : R) + 1 := by push_cast; rfl
  rw [hsucc] at hcast
  rw [mul_assoc, ← hcast]

/-- Iterating the formal derivative `m` times on `egfSeries a` equals `egfSeries (leftShift^[m] a)`.
-/
theorem egfSeries_leftShift_iterate {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : ℕ → R) (m : ℕ) :
    egfSeries (leftShift^[m] a) =
      (PowerSeries.derivative : PowerSeries R → PowerSeries R)^[m] (egfSeries a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', egfSeries_leftShift, ih, Function.iterate_succ_apply']

/-- Formal power series characterization of $m$-Bell sequences:
`(d/dX)^[m] (egfSeries a) = (PowerSeries.exp R) ^ m * egfSeries a ↔ IsMBellSeq m a`. -/
theorem egfSeries_iterate_derivative_eq_iff {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (a : ℕ → R) :
    (PowerSeries.derivative : PowerSeries R → PowerSeries R)^[m] (egfSeries a) =
        PowerSeries.exp R ^ m * egfSeries a ↔
      IsMBellSeq m a := by
  rw [← egfSeries_leftShift_iterate, ← egfSeries_binomTransform_iterate,
    egfSeries_injective.eq_iff, eq_comm, isMBellSeq_iff_iterate]

/-! ### Analytic e.g.f.s over `ℝ` -/

/-- The real-valued exponential generating function `∑' n, a n * x ^ n / n!` of `a : ℕ → ℝ`. -/
noncomputable def egfFun (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, a n * x ^ n / (n ! : ℝ)

theorem egfFun_def (a : ℕ → ℝ) (x : ℝ) :
    egfFun a x = ∑' n : ℕ, a n * x ^ n / (n ! : ℝ) := rfl

private theorem bell_mono {n k : ℕ} (h : n ≤ k) : Nat.bell n ≤ Nat.bell k := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    rw [Nat.bell_succ]
    have h0 : 0 ∈ Finset.Iic k := Finset.mem_Iic.mpr (Nat.zero_le k)
    calc
      Nat.bell k = k.choose 0 * (k - 0).bell := by simp
      _ ≤ ∑ i ∈ Finset.Iic k, k.choose i * (k - i).bell :=
        Finset.single_le_sum (f := fun i ↦ k.choose i * (k - i).bell)
          (fun _ _ ↦ Nat.zero_le _) h0

private theorem bell_pos (n : ℕ) : 0 < Nat.bell n := by
  have h : 1 ≤ Nat.bell n := by simpa using bell_mono (Nat.zero_le n)
  exact h

private theorem isMBellSeq_nat_le_pow_mul_bell {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : IsMBellSeq m a) (h0 : ∀ r < m, a r ≤ 1) (n : ℕ) :
    a n ≤ m ^ n * Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m
    · have h1 : 1 ≤ m ^ n * Nat.bell n := Nat.mul_pos (Nat.pow_pos hm) (bell_pos n)
      exact (h0 n hn).trans h1
    · have hm_le : m ≤ n := le_of_not_gt hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm_le
      rw [ha k]
      have hsum :
          ∑ j ∈ Finset.range (k + 1), k.choose j * m ^ (k - j) * a j ≤
            ∑ j ∈ Finset.range (k + 1), k.choose j * m ^ (k - j) * (m ^ j * Nat.bell j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < k + m := by
          rw [Finset.mem_range] at hj
          omega
        exact Nat.mul_le_mul_left _ (ih j hj_lt)
      refine hsum.trans ?_
      have hterm :
          ∑ j ∈ Finset.range (k + 1), k.choose j * m ^ (k - j) * (m ^ j * Nat.bell j) =
            m ^ k * ∑ j ∈ Finset.range (k + 1), k.choose j * Nat.bell j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          k.choose j * m ^ (k - j) * (m ^ j * Nat.bell j)
              = (m ^ (k - j) * m ^ j) * (k.choose j * Nat.bell j) := by ring
          _ = m ^ k * (k.choose j * Nat.bell j) := by rw [← pow_add, Nat.sub_add_cancel hj_le]
      rw [hterm]
      have hbell_eq : ∑ j ∈ Finset.range (k + 1), k.choose j * Nat.bell j = Nat.bell (k + 1) := by
        rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub1 : k + 1 - 1 - j = k - j := by omega
        rw [hsub1, Nat.choose_symm hj_le]
      rw [hbell_eq]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hm (by omega)) (bell_mono (by omega))

/-- Pointwise bound on primitive $m$-Bell numbers by `m ^ n * Nat.bell n`. -/
theorem mBellPrim_le_pow_mul_bell {m : ℕ} (hm : 1 ≤ m) (r n : ℕ) :
    mBellPrim m r n ≤ m ^ n * Nat.bell n := by
  refine isMBellSeq_nat_le_pow_mul_bell hm (isMBellSeq_mBellPrim hm r) (fun s hs ↦ ?_) n
  rw [mBellPrim_lt hs]
  split_ifs <;> omega

/-- Pointwise bound on composite $m$-Bell numbers by `m ^ n * Nat.bell n`. -/
theorem mBell_le_pow_mul_bell {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    mBell m n ≤ m ^ n * Nat.bell n := by
  refine isMBellSeq_nat_le_pow_mul_bell hm (isMBellSeq_mBell hm) (fun s hs ↦ ?_) n
  rw [mBell_lt hs]

/-- Exponential growth bound for any real $m$-Bell sequence (`1 ≤ m`). -/
theorem abs_le_of_isMBellSeq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (ha : IsMBellSeq m a)
    (n : ℕ) :
    |a n| ≤ (∑ r ∈ Finset.range m, |a r|) * (m : ℝ) ^ n * (Nat.bell n : ℝ) := by
  rw [(isMBellSeq_iff_sum_mBellPrim hm a).mp ha n]
  calc
    |∑ r ∈ Finset.range m, (mBellPrim m r n : ℝ) * a r|
        ≤ ∑ r ∈ Finset.range m, |(mBellPrim m r n : ℝ) * a r| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range m, (mBellPrim m r n : ℝ) * |a r| := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (mBellPrim m r n))]
    _ ≤ ∑ r ∈ Finset.range m, ((m : ℝ) ^ n * (Nat.bell n : ℝ)) * |a r| := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hle' : (mBellPrim m r n : ℝ) ≤ ((m ^ n * Nat.bell n : ℕ) : ℝ) := by
          exact_mod_cast mBellPrim_le_pow_mul_bell hm r n
        push_cast at hle'
        exact hle'
    _ = (∑ r ∈ Finset.range m, |a r|) * (m : ℝ) ^ n * (Nat.bell n : ℝ) := by
        rw [← Finset.mul_sum]
        ring

private theorem summable_pow_div_factorial_nat (n : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ n / (k ! : ℝ)) := by
  have hdom : Summable (fun k : ℕ ↦ (n ! : ℝ) * ((Real.exp 1) ^ k / (k ! : ℝ))) :=
    (Real.summable_pow_div_factorial (Real.exp 1)).mul_left (n ! : ℝ)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom
  have hpow : (k : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) n
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    simpa [mul_one] using Real.exp_nat_mul (1 : ℝ) k
  rw [hexp] at hpow
  have hpos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hle : (k : ℝ) ^ n ≤ Real.exp 1 ^ k * (n ! : ℝ) :=
    (div_le_iff₀ hpos).mp hpow
  calc
    (k : ℝ) ^ n / (k ! : ℝ) ≤ (Real.exp 1 ^ k * (n ! : ℝ)) / (k ! : ℝ) :=
      div_le_div_of_nonneg_right hle (by positivity)
    _ = (n ! : ℝ) * ((Real.exp 1) ^ k / (k ! : ℝ)) := by ring

/-- Dobiński's formula for the classical Bell numbers. -/
theorem dobinski_bell (n : ℕ) :
    Real.exp 1 * (Nat.bell n : ℝ) = ∑' k : ℕ, (k : ℝ) ^ n / (k ! : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [Nat.bell_zero, Nat.cast_one, mul_one, pow_zero]
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      simp
    | succ n =>
      have hbell : (Nat.bell (n + 1) : ℝ) =
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Nat.bell (n - i) : ℝ) := by
        have h := Nat.bell_succ n
        rw [← Nat.range_succ_eq_Iic] at h
        exact_mod_cast h
      have hstep :
          Real.exp 1 * (Nat.bell (n + 1) : ℝ) =
            ∑ i ∈ Finset.range (n + 1),
              ∑' k : ℕ, (n.choose i : ℝ) * ((k : ℝ) ^ (n - i) / (k ! : ℝ)) := by
        rw [hbell, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : n - i < n + 1 := by
          rw [Finset.mem_range] at hi
          omega
        rw [mul_left_comm, ih (n - i) hi_lt, ← tsum_mul_left]
      rw [hstep, ← Summable.tsum_finsetSum
        (fun i _ ↦ (summable_pow_div_factorial_nat (n - i)).mul_left _)]
      have hbinom : ∀ k : ℕ,
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((k : ℝ) ^ (n - i) / (k ! : ℝ))) =
            ((k + 1 : ℕ) : ℝ) ^ (n + 1) / ((k + 1)! : ℝ) := by
        intro k
        have hpow :
            (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (k : ℝ) ^ (n - i)) =
              ((k : ℝ) + 1) ^ n := by
          have h := ((Commute.all (1 : ℝ) (k : ℝ)).add_pow n).symm
          simp only [one_pow, one_mul, add_comm (1 : ℝ) (k : ℝ)] at h
          rw [← h]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        calc
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((k : ℝ) ^ (n - i) / (k ! : ℝ))
              = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (k : ℝ) ^ (n - i)) / (k ! : ℝ) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
          _ = ((k : ℝ) + 1) ^ n / (k ! : ℝ) := by rw [hpow]
          _ = ((k + 1 : ℕ) : ℝ) ^ (n + 1) / ((k + 1)! : ℝ) := by
                rw [Nat.factorial_succ, pow_succ]
                push_cast
                have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
                field_simp [hk1]
      simp_rw [hbinom]
      have hsum_succ := (summable_pow_div_factorial_nat (n + 1)).tsum_eq_zero_add
      rw [hsum_succ]
      simp

/-- Upper bound `(Nat.bell n : ℝ) ≤ ∑' k : ℕ, (k : ℝ) ^ n / k!`. -/
theorem bell_le_tsum_pow_div_factorial (n : ℕ) :
    (Nat.bell n : ℝ) ≤ ∑' k : ℕ, (k : ℝ) ^ n / (k ! : ℝ) := by
  rw [← dobinski_bell n]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp zero_le_one)

/-- The exponential generating series of `Nat.bell` converges for every real argument `r`. -/
theorem summable_bell_mul_pow_div_factorial (r : ℝ) :
    Summable (fun n : ℕ ↦ (Nat.bell n : ℝ) * r ^ n / (n ! : ℝ)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦ ((p.1 : ℝ) ^ p.2 / (p.1 ! : ℝ)) * (|r| ^ p.2 / (p.2 ! : ℝ))
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ by positivity
  have hf_row : ∀ k : ℕ, Summable (fun n ↦ f (k, n)) := by
    intro k
    have h := (Real.summable_pow_div_factorial ((k : ℝ) * |r|)).mul_left (k ! : ℝ)⁻¹
    refine h.congr fun n ↦ ?_
    simp only [f, mul_pow]
    ring
  have hf_row_sum : ∀ k : ℕ, ∑' n, f (k, n) = (Real.exp |r|) ^ k / (k ! : ℝ) := by
    intro k
    have hterm : (fun n ↦ f (k, n)) = fun n ↦ (k ! : ℝ)⁻¹ * (((k : ℝ) * |r|) ^ n / (n ! : ℝ)) := by
      ext n
      simp only [f, mul_pow]
      ring
    have hexp : ∑' n : ℕ, ((k : ℝ) * |r|) ^ n / (n ! : ℝ) = Real.exp ((k : ℝ) * |r|) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ((k : ℝ) * |r|)).symm
    rw [hterm, tsum_mul_left, hexp, Real.exp_nat_mul, mul_comm, div_eq_mul_inv]
  have hf_col : Summable (fun k ↦ ∑' n, f (k, n)) := by
    simp_rw [hf_row_sum]
    exact Real.summable_pow_div_factorial (Real.exp |r|)
  have hf_prod : Summable f := (summable_prod_of_nonneg (by intro p; exact hf_nonneg p)).mpr
    ⟨hf_row, hf_col⟩
  have hf_swap : Summable (fun p : ℕ × ℕ ↦ f (p.2, p.1)) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff).mpr hf_prod
  have hf_outer : Summable (fun n ↦ ∑' k, f (k, n)) :=
    ((summable_prod_of_nonneg (by intro p; exact hf_nonneg (p.2, p.1))).mp hf_swap).2
  have hf_abs : Summable (fun n : ℕ ↦ (Nat.bell n : ℝ) * |r| ^ n / (n ! : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hf_outer
    have htsum : ∑' k, f (k, n) = (Real.exp 1 * (Nat.bell n : ℝ)) * (|r| ^ n / (n ! : ℝ)) := by
      simp_rw [f]
      rw [tsum_mul_right, ← dobinski_bell n]
    rw [htsum]
    calc
      (Nat.bell n : ℝ) * |r| ^ n / (n ! : ℝ)
          = (Nat.bell n : ℝ) * (|r| ^ n / (n ! : ℝ)) := by ring
      _ ≤ (Real.exp 1 * (Nat.bell n : ℝ)) * (|r| ^ n / (n ! : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp zero_le_one)
  refine Summable.of_norm_bounded hf_abs fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.bell n)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]

/-- Absolute summability of `egfFun a x` for any real $m$-Bell sequence (`1 ≤ m`). -/
theorem summable_abs_egfFun_of_isMBellSeq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : IsMBellSeq m a) (x : ℝ) :
    Summable (fun n : ℕ ↦ |a n| * x ^ n / (n ! : ℝ)) := by
  let C : ℝ := ∑ r ∈ Finset.range m, |a r|
  have hdom : Summable (fun n : ℕ ↦ C * ((Nat.bell n : ℝ) * ((m : ℝ) * |x|) ^ n / (n ! : ℝ))) :=
    (summable_bell_mul_pow_div_factorial ((m : ℝ) * |x|)).mul_left C
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
  have hb := abs_le_of_isMBellSeq hm ha n
  calc
    |a n| * |x| ^ n / (n ! : ℝ)
        ≤ (C * (m : ℝ) ^ n * (Nat.bell n : ℝ)) * |x| ^ n / (n ! : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
            (by positivity)
    _ = C * ((Nat.bell n : ℝ) * ((m : ℝ) * |x|) ^ n / (n ! : ℝ)) := by
          rw [mul_pow]
          ring

/-- Pointwise summability of `egfFun a x` for any real $m$-Bell sequence (`1 ≤ m`). -/
theorem summable_egfFun_of_isMBellSeq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (ha : IsMBellSeq m a)
    (x : ℝ) :
    Summable (fun n : ℕ ↦ a n * x ^ n / (n ! : ℝ)) := by
  refine Summable.of_norm_bounded (summable_abs_egfFun_of_isMBellSeq hm ha |x|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]

private theorem summable_shift_of_summable_abs {a : ℕ → ℝ}
    (ha : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ))) (k : ℕ) (r : ℝ) :
    Summable (fun n : ℕ ↦ |a (n + k)| * r ^ n / (n ! : ℝ)) := by
  let M : ℝ := max |r| 1
  let R : ℝ := 2 * M
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMr : |r| ≤ M := le_max_left _ _
  have hdom : Summable (fun n : ℕ ↦ (k ! : ℝ) * (|a (n + k)| * R ^ (n + k) / ((n + k)! : ℝ))) := by
    have h0 := ((ha R).comp_injective (add_right_injective k)).mul_left (k ! : ℝ)
    simpa [Function.comp_def, add_comm k] using h0
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
  have hr_pow : |r| ^ n ≤ M ^ (n + k) := by
    have hk1 : (1 : ℝ) ^ k ≤ M ^ k := by simpa using one_le_pow₀ (n := k) hM1
    calc
      |r| ^ n ≤ M ^ n := pow_le_pow_left₀ (abs_nonneg r) hMr n
      _ = M ^ n * (1 : ℝ) ^ k := by simp
      _ ≤ M ^ n * M ^ k := mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = M ^ (n + k) := (pow_add M n k).symm
  have hchoose : ((n + k).choose k : ℝ) ≤ (2 : ℝ) ^ (n + k) := by
    exact_mod_cast Nat.choose_le_two_pow (n + k) k
  have hfac : ((n + k)! : ℝ) = ((n + k).choose k : ℝ) * (n ! : ℝ) * (k ! : ℝ) := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  have hnum : |a (n + k)| * |r| ^ n * ((n + k)! : ℝ) ≤
      (k ! : ℝ) * (|a (n + k)| * R ^ (n + k)) * (n ! : ℝ) := by
    rw [hfac]
    calc
      |a (n + k)| * |r| ^ n * (((n + k).choose k : ℝ) * (n ! : ℝ) * (k ! : ℝ))
          = (k ! : ℝ) * |a (n + k)| * (|r| ^ n * ((n + k).choose k : ℝ)) * (n ! : ℝ) := by ring
      _ ≤ (k ! : ℝ) * |a (n + k)| * (M ^ (n + k) * (2 : ℝ) ^ (n + k)) * (n ! : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hr_pow hchoose (by positivity) (by positivity)
      _ = (k ! : ℝ) * (|a (n + k)| * R ^ (n + k)) * (n ! : ℝ) := by
          simp only [R, mul_pow]
          ring
  have h1 : (0 : ℝ) < (n ! : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((n + k)! : ℝ) := by positivity
  calc
    |a (n + k)| * |r| ^ n / (n ! : ℝ)
        = (|a (n + k)| * |r| ^ n * ((n + k)! : ℝ)) / ((n ! : ℝ) * ((n + k)! : ℝ)) := by
          field_simp [h1.ne', h2.ne']
    _ ≤ ((k ! : ℝ) * (|a (n + k)| * R ^ (n + k)) * (n ! : ℝ)) /
          ((n ! : ℝ) * ((n + k)! : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ = (k ! : ℝ) * (|a (n + k)| * R ^ (n + k) / ((n + k)! : ℝ)) := by
          field_simp [h1.ne', h2.ne']

/-- Entire analyticity of `egfFun a` whenever `∑ |a n| * r^n / n!` converges for all `r`. -/
theorem analyticOnNhd_egfFun_of_summable {a : ℕ → ℝ}
    (ha : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ))) :
    AnalyticOnNhd ℝ (egfFun a) Set.univ := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun n ↦ a n / (n ! : ℝ))
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦ ?_
    have hnorm : (fun n ↦ ‖p n‖ * (r : ℝ) ^ n) = fun n ↦ |a n| * (r : ℝ) ^ n / (n ! : ℝ) := by
      ext n
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
      ring
    rw [hnorm]
    exact ha (r : ℝ)
  have hps : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    simpa [hrad] using p.hasFPowerSeriesOnBall (by simp [hrad])
  have hsum : p.sum = egfFun a := by
    ext x
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, egfFun_def]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [← hsum]
  simpa [Metric.eball_top] using hps.analyticOnNhd

/-- Entire analyticity of `egfFun a` for any real $m$-Bell sequence (`1 ≤ m`). -/
theorem analyticOnNhd_egfFun_of_isMBellSeq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : IsMBellSeq m a) :
    AnalyticOnNhd ℝ (egfFun a) Set.univ :=
  analyticOnNhd_egfFun_of_summable fun r ↦ summable_abs_egfFun_of_isMBellSeq hm ha r

/-- Pointwise analyticity of `egfFun a` at every `x : ℝ` for any real $m$-Bell sequence. -/
theorem analyticAt_egfFun_of_isMBellSeq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : IsMBellSeq m a) (x : ℝ) :
    AnalyticAt ℝ (egfFun a) x :=
  analyticOnNhd_egfFun_of_isMBellSeq hm ha x (Set.mem_univ x)

/-- Smoothness (`ContDiff ℝ ⊤`) of `egfFun a` for any real $m$-Bell sequence (`1 ≤ m`). -/
theorem contDiff_egfFun_of_isMBellSeq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : IsMBellSeq m a) :
    ContDiff ℝ ⊤ (egfFun a) :=
  (analyticOnNhd_egfFun_of_isMBellSeq hm ha).contDiff

/-- Termwise differentiation of `egfFun a` yields `egfFun (leftShift a)`. -/
theorem hasDerivAt_egfFun_of_summable {a : ℕ → ℝ}
    (ha : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ))) (x : ℝ) :
    HasDerivAt (egfFun a) (egfFun (leftShift a) x) x := by
  let R : ℝ := |x| + 1
  have hR_pos : 0 < R := by positivity
  let u : ℕ → ℝ
    | 0 => 0
    | n + 1 => |a (n + 1)| * R ^ n / (n ! : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact summable_shift_of_summable_abs ha 1 R
  let g : ℕ → ℝ → ℝ := fun n y ↦ a n * y ^ n / (n ! : ℝ)
  let g' : ℕ → ℝ → ℝ
    | 0 => fun _ ↦ 0
    | n + 1 => fun y ↦ a (n + 1) * y ^ n / (n ! : ℝ)
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
      simp only [g, g', pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact hasDerivAt_const y (a 0)
    | succ n =>
      simp only [g, g']
      have hd := ((hasDerivAt_pow (n + 1) y).const_mul (a (n + 1) / ((n + 1)! : ℝ)))
      convert hd using 1
      · ext z
        ring
      · rw [Nat.factorial_succ]
        push_cast
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    cases n with
    | zero => simp [g', u]
    | succ n =>
      simp only [g', u, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg y) hy.le n
  have hg0 : Summable (fun n ↦ g n 0) := by
    have h0 := ha 0
    refine Summable.of_norm_bounded h0 fun n ↦ ?_
    simp only [g, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !)), abs_zero]
    exact le_rfl
  have hx : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hR_pos) hg0 hx
  have hsum_eq : ∑' n, g' n x = egfFun (leftShift a) x := by
    have hsum_g' : Summable (fun n ↦ g' n x) :=
      Summable.of_norm_bounded hu fun n ↦ hg' n x hx
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', zero_add, egfFun_def, leftShift_apply]
  rw [hsum_eq] at hderiv
  have hfun : (fun z ↦ ∑' n, g n z) = egfFun a := by
    ext z
    rfl
  rw [hfun] at hderiv
  exact hderiv

/-- Iterated differentiation of `egfFun a` yields `egfFun (leftShift^[k] a)`. -/
theorem iteratedDeriv_egfFun_of_summable {a : ℕ → ℝ}
    (ha : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ))) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (egfFun a) x = egfFun (leftShift^[k] a) x := by
  induction k generalizing a x with
  | zero => simp
  | succ k ih =>
    have hderiv_eq : deriv (egfFun a) = egfFun (leftShift a) := by
      ext y
      exact (hasDerivAt_egfFun_of_summable ha y).deriv
    rw [iteratedDeriv_succ', hderiv_eq]
    have ha_shift : ∀ r : ℝ, Summable (fun n : ℕ ↦ |leftShift a n| * r ^ n / (n ! : ℝ)) := by
      intro r
      simpa [leftShift_apply] using summable_shift_of_summable_abs ha 1 r
    rw [ih ha_shift x, Function.iterate_succ_apply]

/-- Multiplying `egfFun a x` by `Real.exp (m * x)` yields `egfFun (binomTransform^[m] a) x`. -/
theorem egfFun_binomTransform_iterate_of_summable {a : ℕ → ℝ}
    (ha : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ))) (m : ℕ) (x : ℝ) :
    Real.exp (m * x) * egfFun a x = egfFun (binomTransform^[m] a) x := by
  have hexp_sum : Summable (fun n : ℕ ↦ ‖((m : ℝ) * x) ^ n / (n ! : ℝ)‖) := by
    have h := Real.summable_pow_div_factorial |(m : ℝ) * x|
    refine h.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
  have ha_sum : Summable (fun n : ℕ ↦ ‖a n * x ^ n / (n ! : ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (ha |x|)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
  have hexp_eq : Real.exp ((m : ℝ) * x) = ∑' n : ℕ, ((m : ℝ) * x) ^ n / (n ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ((m : ℝ) * x)
  rw [hexp_eq, egfFun_def, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hexp_sum ha_sum,
    egfFun_def]
  refine tsum_congr fun n ↦ ?_
  rw [binomTransform_iterate, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_range_reflect (fun k ↦ ((m : ℝ) * x) ^ k / (k ! : ℝ) *
      (a (n - k) * x ^ (n - k) / ((n - k)! : ℝ))) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hkn)
  push_cast at hchoose
  have h1 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
  have hpow : x ^ n = x ^ (n - k) * x ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hsub1, hsub2, hpow, mul_pow]
  field_simp [h1, h2, h3]
  rw [← hchoose]
  ring

/-- Analytic ODE for the e.g.f. of any real $m$-Bell sequence (`1 ≤ m`):
`iteratedDeriv m (egfFun a) x = Real.exp (m * x) * egfFun a x`. -/
theorem iteratedDeriv_egfFun_of_isMBellSeq {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : IsMBellSeq m a) (x : ℝ) :
    iteratedDeriv m (egfFun a) x = Real.exp (m * x) * egfFun a x := by
  have hsum : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ)) :=
    fun r ↦ summable_abs_egfFun_of_isMBellSeq hm ha r
  rw [iteratedDeriv_egfFun_of_summable hsum m x,
    egfFun_binomTransform_iterate_of_summable hsum m x]
  have hseq : binomTransform^[m] a = leftShift^[m] a := (isMBellSeq_iff_iterate m a).mp ha
  rw [hseq]

/-- When `m = 1`, the composite $1$-Bell e.g.f. equals `Real.exp (Real.exp x - 1)`. -/
theorem egfFun_mBell_one (x : ℝ) :
    egfFun (fun n ↦ (mBell 1 n : ℝ)) x = Real.exp (Real.exp x - 1) := by
  let b : ℕ → ℝ := fun n ↦ (mBell 1 n : ℝ)
  have hb : IsMBellSeq 1 b := isMBellSeq_cast_mBell (le_refl 1)
  have hsum : ∀ r : ℝ, Summable (fun n : ℕ ↦ |b n| * r ^ n / (n ! : ℝ)) :=
    fun r ↦ summable_abs_egfFun_of_isMBellSeq (le_refl 1) hb r
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(Real.exp t - 1)) * egfFun b t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(Real.exp s - 1)))
        (Real.exp (-(Real.exp t - 1)) * (-Real.exp t)) t := by
      have hinner : HasDerivAt (fun s : ℝ ↦ -(Real.exp s - 1)) (-Real.exp t) t := by
        convert ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).neg using 1
        ring
      exact hinner.exp
    have h2 : HasDerivAt (egfFun b) (Real.exp t * egfFun b t) t := by
      have hode := iteratedDeriv_egfFun_of_isMBellSeq (le_refl 1) hb t
      have hlhs : iteratedDeriv 1 (egfFun b) t = egfFun (leftShift b) t := by
        simpa using iteratedDeriv_egfFun_of_summable hsum 1 t
      have hderiv := hasDerivAt_egfFun_of_summable hsum t
      rw [← hlhs, hode] at hderiv
      simpa using hderiv
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  have hg_const : g x = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) x 0
  have hg0 : g 0 = 1 := by
    have hsum0 : egfFun b 0 = 1 := by
      have hb0 : b 0 = 1 := by simp [b]
      have hterm0 : (fun n : ℕ ↦ b n * (0 : ℝ) ^ n / (n ! : ℝ)) =
          fun n ↦ if n = 0 then (1 : ℝ) else 0 := by
        ext n
        cases n with
        | zero => simp [hb0]
        | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
      simp only [egfFun_def, hterm0, tsum_ite_eq]
    simp [g, hsum0]
  rw [hg0] at hg_const
  calc
    egfFun b x = Real.exp (Real.exp x - 1) * (Real.exp (-(Real.exp x - 1)) * egfFun b x) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ = Real.exp (Real.exp x - 1) * g x := rfl
    _ = Real.exp (Real.exp x - 1) * 1 := by rw [hg_const]
    _ = Real.exp (Real.exp x - 1) := mul_one _

end Papers.arxiv_2608_12011
