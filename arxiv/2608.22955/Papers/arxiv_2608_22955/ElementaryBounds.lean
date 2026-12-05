module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Maciej Zakarczemny, "The
   asymptotic behavior of the rectangle partition function $p(m,n)$", arXiv:2608.22955,
   https://arxiv.org/abs/2608.22955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22955.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Combinatorics.Enumerative.ColoredPartition
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.Harmonic.HurwitzDoubleSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Elementary Bounds and the Upper Bound for Rectangle Partitions

This module establishes the elementary analytic and harmonic-number estimates from Section 3 of
`arXiv:2608.22955v1` (Lemmas 3.1, 3.2, and 3.6), positivity of $p(m, n)$, the upper bound of
Theorem 1.1 (`\eqref{eq: UB}`), and the classical Hardy--Ramanujan upper bound
$p(n) \le \exp(\pi\sqrt{2n/3})$, all under standard Lean axioms.

## Main declarations

* `log_one_add_lt_and_lt_neg_log_one_sub`, `log_lt_sum_inv_lt_log`, `sum_inv_sq_lt`:
  Lemma 3.1, elementary telescoping bounds for $\sum_{j=u+1}^v 1/j$ and
  $\sum_{j=u+1}^v 1/j^2$.
* `summable_log_one_div_one_sub_exp`, `tsum_log_one_div_one_sub_exp_le`:
  Lemma 3.2, summability and $\pi^2/(6u)$ upper bound for
  $\sum_{j=1}^\infty \log\frac{1}{1 - e^{-ju}}$.
* `harmonic_cast_eq_sum_Icc`, `harmonic_pos`, `mul_sum_inv_sq_floor_div_lt_harmonic`:
  Harmonic-number helpers and Lemma 3.6, showing
  $m \sum_{a=2}^m \frac{1}{a^2 \lfloor m/a \rfloor} < H_m$ for $m \ge 2$.
* `rectPartitionCount_pos`, `rectPartitionCount_le_exp`, `log_rectPartitionCount_le`,
  `card_partition_le_exp`: positivity and the upper bound of Theorem 1.1 (`\label{thm: main}`,
  `\eqref{eq: UB}`) for $p(m, n)$ and $p(n)$.

## Source correspondence

* `main.tex` (`arXiv:2608.22955v1`):
  - Lemma 3.1 (`\label{lm: sums}`, lines 246--287)
  - Lemma 3.2 (`\label{lm: euler product}`, lines 292--313)
  - Lemma 3.6 (`\label{lm: harmonic}`, lines 438--560)
  - Section 4 (`\label{sec: proof}`, upper bound `\eqref{eq: UB}`, lines 569--609, 743)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22955

open scoped BigOperators Finset
open Combinatorics.Grid

/-! ### Lemma 3.1: Elementary Reciprocal Sum Estimates -/

/-- For every $x \in (0, 1)$, $\log(1 + x) < x < -\log(1 - x)$. -/
theorem log_one_add_lt_and_lt_neg_log_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (1 + x) < x ∧ x < -Real.log (1 - x) := by
  have h1 : Real.log (1 + x) < (1 + x) - 1 :=
    Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  have h2 : Real.log (1 - x) < (1 - x) - 1 :=
    Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma sum_Icc_sub_pred (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc (a + 1) b, (f j - f (j - 1)) = f b - f a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hsplit : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih hle]
      simp only [Nat.add_sub_cancel]
      ring

/-- Telescoping comparison $\log\frac{v+1}{u+1} < \sum_{j=u+1}^v \frac{1}{j} < \log\frac{v}{u}$
for integers $1 \le u < v$. -/
theorem log_lt_sum_inv_lt_log {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) :
    Real.log (((v + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) <
      ∑ j ∈ Finset.Icc (u + 1) v, (1 : ℝ) / (j : ℝ) ∧
    ∑ j ∈ Finset.Icc (u + 1) v, (1 : ℝ) / (j : ℝ) < Real.log ((v : ℝ) / (u : ℝ)) := by
  have hne : (Finset.Icc (u + 1) v).Nonempty := Finset.nonempty_Icc.mpr huv
  have hlow : ∀ j ∈ Finset.Icc (u + 1) v,
      Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) < (1 : ℝ) / (j : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hx0 : 0 < (1 : ℝ) / (j : ℝ) := by positivity
    have hx1 : (1 : ℝ) / (j : ℝ) < 1 := by
      rw [div_lt_one hj_pos]
      exact_mod_cast (by omega : 1 < j)
    have hlt := (log_one_add_lt_and_lt_neg_log_one_sub hx0 hx1).1
    have h1x : 1 + (1 : ℝ) / (j : ℝ) = ((j + 1 : ℕ) : ℝ) / (j : ℝ) := by
      push_cast
      field_simp
    rw [h1x, Real.log_div (by positivity) hj_pos.ne'] at hlt
    exact hlt
  have hhi : ∀ j ∈ Finset.Icc (u + 1) v,
      (1 : ℝ) / (j : ℝ) < Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hjm_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
      have : 1 ≤ j - 1 := by omega
      positivity
    have hx0 : 0 < (1 : ℝ) / (j : ℝ) := by positivity
    have hx1 : (1 : ℝ) / (j : ℝ) < 1 := by
      rw [div_lt_one hj_pos]
      exact_mod_cast (by omega : 1 < j)
    have hlt := (log_one_add_lt_and_lt_neg_log_one_sub hx0 hx1).2
    have h1x : 1 - (1 : ℝ) / (j : ℝ) = ((j - 1 : ℕ) : ℝ) / (j : ℝ) := by
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      rw [hcast]
      field_simp
    rw [h1x, Real.log_div hjm_pos.ne' hj_pos.ne'] at hlt
    linarith
  have hsum_low := Finset.sum_lt_sum_of_nonempty hne hlow
  have hsum_hi := Finset.sum_lt_sum_of_nonempty hne hhi
  have htel_low :
      ∑ j ∈ Finset.Icc (u + 1) v, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
        Real.log (((v + 1 : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) := by
    have hcongr :
        ∑ j ∈ Finset.Icc (u + 1) v, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
          ∑ j ∈ Finset.Icc (u + 1) v,
            (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (((j - 1) + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by
        have := (Finset.mem_Icc.mp hj).1
        omega
      rw [Nat.sub_add_cancel hj1]
    rw [hcongr, sum_Icc_sub_pred (fun k ↦ Real.log ((k + 1 : ℕ) : ℝ)) huv.le,
      Real.log_div (by positivity) (by positivity)]
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have htel_hi :
      ∑ j ∈ Finset.Icc (u + 1) v, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) =
        Real.log ((v : ℝ) / (u : ℝ)) := by
    rw [sum_Icc_sub_pred (fun k ↦ Real.log (k : ℝ)) huv.le,
      Real.log_div hv_pos.ne' hu_pos.ne']
  rw [htel_low] at hsum_low
  rw [htel_hi] at hsum_hi
  exact ⟨hsum_low, hsum_hi⟩

/-- Telescoping bound $\sum_{j=u+1}^v \frac{1}{j^2} < \frac{2}{2u+1} - \frac{2}{2v+1}$
for integers $1 \le u < v$. -/
theorem sum_inv_sq_lt {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) :
    ∑ j ∈ Finset.Icc (u + 1) v, (1 : ℝ) / ((j : ℝ) ^ 2) <
      2 / (2 * (u : ℝ) + 1) - 2 / (2 * (v : ℝ) + 1) := by
  have hne : (Finset.Icc (u + 1) v).Nonempty := Finset.nonempty_Icc.mpr huv
  have hterm : ∀ j ∈ Finset.Icc (u + 1) v,
      (1 : ℝ) / ((j : ℝ) ^ 2) <
        (-(2 / (2 * (j : ℝ) + 1))) - (-(2 / (2 * ((j - 1 : ℕ) : ℝ) + 1))) := by
    intro j hj
    have hj1 : 1 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj1, Nat.cast_one]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have h2j_sub : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have h2j_add : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    rw [hcast]
    have hdiff :
        (-(2 / (2 * (j : ℝ) + 1))) - (-(2 / (2 * ((j : ℝ) - 1) + 1))) =
          4 / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1)) := by
      have hsimp : 2 * ((j : ℝ) - 1) + 1 = 2 * (j : ℝ) - 1 := by ring
      rw [hsimp]
      field_simp [h2j_sub.ne', h2j_add.ne']
      ring
    rw [hdiff, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum := Finset.sum_lt_sum_of_nonempty hne hterm
  have htel := sum_Icc_sub_pred (fun k ↦ -(2 / (2 * (k : ℝ) + 1))) huv.le
  rw [htel] at hsum
  linarith

/-! ### Lemma 3.2: Euler Product Logarithm Series Bound -/

private lemma exp_neg_mul_pow (a : ℝ) (n : ℕ) :
    (Real.exp (-a)) ^ n = Real.exp (-(n : ℝ) * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

private lemma hasSum_log_one_div_one_sub_exp_term {u : ℝ} (hu : 0 < u) (j : ℕ) :
    HasSum
      (fun k : ℕ ↦
        Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ))
      (Real.log (1 / (1 - Real.exp (-((j + 1 : ℕ) : ℝ) * u)))) := by
  let x : ℝ := Real.exp (-((j + 1 : ℕ) : ℝ) * u)
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * u := by positivity
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx_lt⟩
  have hpow :
      (fun k : ℕ ↦ x ^ (k + 1) / ((k : ℝ) + 1)) =
        (fun k : ℕ ↦
          Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)) := by
    ext k
    have hpow' : x ^ (k + 1) = Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) := by
      dsimp only [x]
      have hneg : -((j + 1 : ℕ) : ℝ) * u = -(((j + 1 : ℕ) : ℝ) * u) := by ring
      rw [hneg, exp_neg_mul_pow]
      congr 1
      ring
    rw [hpow']
    norm_cast
  have hlog : -Real.log (1 - x) = Real.log (1 / (1 - x)) := by
    have h1x : 0 < 1 - x := by linarith
    rw [one_div, Real.log_inv]
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
  rw [hpow, hlog] at hs
  exact hs

private lemma hasSum_inv_sq_succ :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h0 : ((1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2) = 0 := by simp
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, h0, sub_zero] at h
  exact h.congr_fun fun k ↦ by ring_nf

private lemma summable_exp_double_series {u : ℝ} (hu : 0 < u) :
    (∀ k : ℕ, Summable fun j : ℕ ↦
      Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)) ∧
    Summable (fun k : ℕ ↦ ∑' j : ℕ,
      Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)) ∧
    (∑' k : ℕ, ∑' j : ℕ,
      Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)) ≤
        Real.pi ^ 2 / (6 * u) := by
  let f : ℕ → ℕ → ℝ := fun k j ↦
    Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)
  have hgeom : ∀ k : ℕ, HasSum (f k)
      ((Real.exp (-((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)) *
        (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * u))⁻¹) := by
    intro k
    let r : ℝ := Real.exp (-((k + 1 : ℕ) : ℝ) * u)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * u := by positivity
    have hr_nn : 0 ≤ r := (Real.exp_pos _).le
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hs := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left (r / ((k + 1 : ℕ) : ℝ))
    refine hs.congr_fun fun j ↦ ?_
    dsimp only [f, r]
    have hpow : (Real.exp (-((k + 1 : ℕ) : ℝ) * u)) ^ j =
        Real.exp (-(j : ℝ) * (((k + 1 : ℕ) : ℝ) * u)) := by
      have hneg : -((k + 1 : ℕ) : ℝ) * u = -(((k + 1 : ℕ) : ℝ) * u) := by ring
      rw [hneg, exp_neg_mul_pow]
    rw [div_mul_eq_mul_div, hpow, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have h_inner : ∀ k : ℕ, Summable (f k) := fun k ↦ (hgeom k).summable
  have hbound : ∀ k : ℕ,
      (∑' j : ℕ, f k j) ≤ (1 / u) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    rw [(hgeom k).tsum_eq]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * u := by positivity
    have hexp_gt : ((k + 1 : ℕ) : ℝ) * u + 1 < Real.exp (((k + 1 : ℕ) : ℝ) * u) :=
      Real.add_one_lt_exp hk_pos.ne'
    have hden_pos : 0 < Real.exp (((k + 1 : ℕ) : ℝ) * u) - 1 := by linarith
    have hexp_neg : Real.exp (-((k + 1 : ℕ) : ℝ) * u) =
        (Real.exp (((k + 1 : ℕ) : ℝ) * u))⁻¹ := by
      have hneg : -((k + 1 : ℕ) : ℝ) * u = -(((k + 1 : ℕ) : ℝ) * u) := by ring
      rw [hneg, Real.exp_neg]
    have h1r_pos : 0 < 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * u) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      linarith
    have heq :
        (Real.exp (-((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)) *
            (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * u))⁻¹ =
          1 / (((k + 1 : ℕ) : ℝ) * (Real.exp (((k + 1 : ℕ) : ℝ) * u) - 1)) := by
      rw [hexp_neg]
      have hexp_ne : Real.exp (((k + 1 : ℕ) : ℝ) * u) ≠ 0 := (Real.exp_pos _).ne'
      have h1_ne : 1 - (Real.exp (((k + 1 : ℕ) : ℝ) * u))⁻¹ ≠ 0 := by
        rw [← hexp_neg]
        exact h1r_pos.ne'
      field_simp [hexp_ne, h1_ne]
    rw [heq]
    have hle :
        ((k + 1 : ℕ) : ℝ) ^ 2 * u ≤
          ((k + 1 : ℕ) : ℝ) * (Real.exp (((k + 1 : ℕ) : ℝ) * u) - 1) := by
      have : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * u) ≤
          ((k + 1 : ℕ) : ℝ) * (Real.exp (((k + 1 : ℕ) : ℝ) * u) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith [sq ((k + 1 : ℕ) : ℝ)]
    have hrhs :
        (1 / u) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) =
          1 / (((k + 1 : ℕ) : ℝ) ^ 2 * u) := by
      ring
    rw [hrhs]
    exact one_div_le_one_div_of_le (by positivity) hle
  have hzeta_u :
      HasSum (fun k : ℕ ↦ (1 / u) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2))
        (Real.pi ^ 2 / (6 * u)) := by
    have h := hasSum_inv_sq_succ.mul_left (1 / u)
    convert h using 1
    ring
  have h_outer : Summable (fun k : ℕ ↦ ∑' j : ℕ, f k j) :=
    hzeta_u.summable.of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun j ↦ by dsimp only [f]; positivity)
      hbound
  have htsum_le : (∑' k : ℕ, ∑' j : ℕ, f k j) ≤ Real.pi ^ 2 / (6 * u) := by
    calc (∑' k : ℕ, ∑' j : ℕ, f k j)
        ≤ ∑' k : ℕ, (1 / u) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
          h_outer.tsum_le_tsum hbound hzeta_u.summable
      _ = Real.pi ^ 2 / (6 * u) := hzeta_u.tsum_eq
  exact ⟨h_inner, h_outer, htsum_le⟩

/-- Summability of $\sum_{j=1}^\infty \log\frac{1}{1 - e^{-ju}}$ for $u > 0$. -/
theorem summable_log_one_div_one_sub_exp {u : ℝ} (hu : 0 < u) :
    Summable fun j : ℕ ↦ Real.log (1 / (1 - Real.exp (-((j + 1 : ℕ) : ℝ) * u))) := by
  let f : ℕ → ℕ → ℝ := fun k j ↦
    Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)
  rcases summable_exp_double_series hu with ⟨h_inner, h_outer, _⟩
  have h_swap : Summable (fun j : ℕ ↦ ∑' k : ℕ, f k j) :=
    Harmonic.summable_tsum_fst_of_nonneg (fun k j ↦ by dsimp only [f]; positivity)
      h_inner h_outer
  refine h_swap.congr fun j ↦ ?_
  exact (hasSum_log_one_div_one_sub_exp_term hu j).tsum_eq

/-- Upper bound $\sum_{j=1}^\infty \log\frac{1}{1 - e^{-ju}} \le \frac{\pi^2}{6u}$ for $u > 0$. -/
theorem tsum_log_one_div_one_sub_exp_le {u : ℝ} (hu : 0 < u) :
    (∑' j : ℕ, Real.log (1 / (1 - Real.exp (-((j + 1 : ℕ) : ℝ) * u)))) ≤
      Real.pi ^ 2 / (6 * u) := by
  let f : ℕ → ℕ → ℝ := fun k j ↦
    Real.exp (-((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * u) / ((k + 1 : ℕ) : ℝ)
  rcases summable_exp_double_series hu with ⟨h_inner, h_outer, htsum_le⟩
  have hcomm := Harmonic.tsum_comm_of_nonneg (fun k j ↦ by positivity) h_inner h_outer
  have heq : (∑' j : ℕ, Real.log (1 / (1 - Real.exp (-((j + 1 : ℕ) : ℝ) * u)))) =
      ∑' j : ℕ, ∑' k : ℕ, f k j := by
    refine tsum_congr fun j ↦ ?_
    exact (hasSum_log_one_div_one_sub_exp_term hu j).tsum_eq.symm
  rw [heq, ← hcomm]
  exact htsum_le

/-! ### Harmonic Number Helpers and Lemma 3.6 -/

/-- The real-cast harmonic number $H_m$ equals $\sum_{a=1}^m \frac{1}{a}$. -/
theorem harmonic_cast_eq_sum_Icc (m : ℕ) :
    (harmonic m : ℝ) = ∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / (a : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]

/-- Positivity of the harmonic number $H_m$ for $m \ge 1$. -/
theorem harmonic_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (harmonic m : ℝ) := by
  rw [harmonic_cast_eq_sum_Icc]
  exact Finset.sum_pos (fun a ha ↦ by
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩

private lemma harmonic_sub_one_eq_sum_Icc_two {m : ℕ} (hm : 1 ≤ m) :
    (harmonic m : ℝ) - 1 = ∑ a ∈ Finset.Icc 2 m, (1 : ℝ) / (a : ℝ) := by
  rw [harmonic_cast_eq_sum_Icc]
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  norm_num

private lemma sum_Icc_two_div_rem_lt_split {m : ℕ} (hm : 4 ≤ m) :
    ∑ a ∈ Finset.Icc 2 m, ((m % a : ℕ) : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ)) <
      (∑ j ∈ Finset.Icc (m - m / 2) (m - 2), (1 : ℝ) / (j : ℝ)) +
        ((m : ℝ) * (∑ a ∈ Finset.Icc (m / 2 + 1) m, (1 : ℝ) / (a : ℝ) ^ 2) -
          ∑ a ∈ Finset.Icc (m / 2 + 1) m, (1 : ℝ) / (a : ℝ)) := by
  let h : ℕ := m / 2
  have hh : 2 ≤ h := by dsimp only [h]; omega
  let f : ℕ → ℝ := fun a ↦ ((m % a : ℕ) : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ))
  have hsplit : Finset.Icc 2 m = Finset.Icc 2 h ∪ Finset.Icc (h + 1) m := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 2 h) (Finset.Icc (h + 1) m) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc] at ha1 ha2
    omega
  have hleft_lt : ∑ a ∈ Finset.Icc 2 h, f a <
      ∑ a ∈ Finset.Icc 2 h, (1 : ℝ) / ((m : ℝ) - (a : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hh) fun a ha ↦ ?_
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
    have hah : a ≤ h := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hdivmod : (a : ℝ) * ((m / a : ℕ) : ℝ) + ((m % a : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.div_add_mod m a
    have hr_lt : ((m % a : ℕ) : ℝ) < (a : ℝ) := by
      exact_mod_cast Nat.mod_lt m (by omega : 0 < a)
    have hma_pos : (0 : ℝ) < (m : ℝ) - (a : ℝ) := by
      have : (a : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : a < m)
      linarith
    have hmr_pos : (0 : ℝ) < (m : ℝ) - ((m % a : ℕ) : ℝ) := by linarith
    have heq : f a = ((m % a : ℕ) : ℝ) / ((a : ℝ) * ((m : ℝ) - ((m % a : ℕ) : ℝ))) := by
      dsimp only [f]
      have hden : (a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ) =
          (a : ℝ) * ((m : ℝ) - ((m % a : ℕ) : ℝ)) := by
        calc (a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ)
            = (a : ℝ) * ((a : ℝ) * ((m / a : ℕ) : ℝ)) := by ring
          _ = (a : ℝ) * ((m : ℝ) - ((m % a : ℕ) : ℝ)) := by rw [← hdivmod]; ring
      rw [hden]
    rw [heq, div_lt_div_iff₀ (mul_pos ha_pos hmr_pos) hma_pos]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    nlinarith
  have hbij : ∑ a ∈ Finset.Icc 2 h, (1 : ℝ) / ((m : ℝ) - (a : ℝ)) =
      ∑ j ∈ Finset.Icc (m - h) (m - 2), (1 : ℝ) / (j : ℝ) := by
    refine Finset.sum_bij (fun a _ ↦ m - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_Icc] at ha₁ ha₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      have ham : a ≤ m := by
        have := (Finset.mem_Icc.mp ha).2
        omega
      rw [Nat.cast_sub ham]
  have hright_eq : ∑ a ∈ Finset.Icc (h + 1) m, f a =
      (m : ℝ) * (∑ a ∈ Finset.Icc (h + 1) m, (1 : ℝ) / (a : ℝ) ^ 2) -
        ∑ a ∈ Finset.Icc (h + 1) m, (1 : ℝ) / (a : ℝ) := by
    have hterm : ∀ a ∈ Finset.Icc (h + 1) m,
        f a = (m : ℝ) * ((1 : ℝ) / (a : ℝ) ^ 2) - (1 : ℝ) / (a : ℝ) := by
      intro a ha
      have ha_lo : h + 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have ha_hi : a ≤ m := (Finset.mem_Icc.mp ha).2
      have hq1 : m / a = 1 := by
        have hlt : m - a < a := by
          dsimp only [h] at ha_lo
          omega
        rw [Nat.div_eq_sub_div (by omega) ha_hi, Nat.div_eq_of_lt hlt]
      have hr1 : m % a = m - a := by
        have := Nat.div_add_mod m a
        rw [hq1, mul_one] at this
        omega
      dsimp only [f]
      rw [hq1, hr1, Nat.cast_sub ha_hi]
      have ha_ne : (a : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        exact this.ne'
      field_simp [ha_ne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, Finset.sum_union hdisj, hright_eq, ← hbij]
  linarith

private lemma sum_Icc_two_div_rem_lt_one_of_even {h : ℕ} (hh : 2 ≤ h) :
    ∑ a ∈ Finset.Icc 2 (2 * h),
        ((2 * h % a : ℕ) : ℝ) / ((a : ℝ) ^ 2 * ((2 * h / a : ℕ) : ℝ)) < 1 := by
  have hsplit := sum_Icc_two_div_rem_lt_split (m := 2 * h) (by omega)
  have hdiv2 : 2 * h / 2 = h := by omega
  have hsubh : 2 * h - h = h := by omega
  rw [hdiv2, hsubh] at hsplit
  have hlog1 : ∑ j ∈ Finset.Icc h (2 * h - 2), (1 : ℝ) / (j : ℝ) < Real.log 2 := by
    have hcongr : Finset.Icc h (2 * h - 2) = Finset.Icc ((h - 1) + 1) (2 * h - 2) := by
      congr 1; omega
    rw [hcongr]
    have hres := (log_lt_sum_inv_lt_log (u := h - 1) (v := 2 * h - 2)
      (by omega) (by omega)).2
    have hrat : ((2 * h - 2 : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * h), Nat.cast_sub (by omega : 1 ≤ h)]
      push_cast
      have hne : (h : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      field_simp [hne]
    rwa [hrat] at hres
  have hsq_lt : ((2 * h : ℕ) : ℝ) * ∑ a ∈ Finset.Icc (h + 1) (2 * h), (1 : ℝ) / (a : ℝ) ^ 2 <
      1 - (6 * (h : ℝ) + 1) / ((2 * (h : ℝ) + 1) * (4 * (h : ℝ) + 1)) := by
    have hs := sum_inv_sq_lt (u := h) (v := 2 * h) (by omega) (by omega)
    have hm_pos : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * h)
    have hmul := mul_lt_mul_of_pos_left hs hm_pos
    have halg :
        ((2 * h : ℕ) : ℝ) * (2 / (2 * (h : ℝ) + 1) - 2 / (2 * ((2 * h : ℕ) : ℝ) + 1)) =
          1 - (6 * (h : ℝ) + 1) / ((2 * (h : ℝ) + 1) * (4 * (h : ℝ) + 1)) := by
      push_cast
      have h1 : 2 * (h : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 4 * (h : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    linarith
  have hlog2 :
      Real.log (((2 * h + 1 : ℕ) : ℝ) / ((h + 1 : ℕ) : ℝ)) <
        ∑ a ∈ Finset.Icc (h + 1) (2 * h), (1 : ℝ) / (a : ℝ) :=
    (log_lt_sum_inv_lt_log (u := h) (v := 2 * h) (by omega) (by omega)).1
  have hlog_diff :
      Real.log 2 - Real.log (((2 * h + 1 : ℕ) : ℝ) / ((h + 1 : ℕ) : ℝ)) =
        Real.log (1 + 1 / (2 * (h : ℝ) + 1)) := by
    rw [Real.log_div (by positivity) (by positivity)]
    have h2 : 2 * ((h + 1 : ℕ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ) =
        1 + 1 / (2 * (h : ℝ) + 1) := by
      push_cast
      have : 2 * (h : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]
      ring
    rw [← h2, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    ring
  have hlog_final : Real.log (1 + 1 / (2 * (h : ℝ) + 1)) < 1 / (2 * (h : ℝ) + 1) := by
    have hx0 : 0 < 1 / (2 * (h : ℝ) + 1) := by positivity
    have hx1 : 1 / (2 * (h : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    exact (log_one_add_lt_and_lt_neg_log_one_sub hx0 hx1).1
  have hrem_le :
      1 / (2 * (h : ℝ) + 1) ≤
        (6 * (h : ℝ) + 1) / ((2 * (h : ℝ) + 1) * (4 * (h : ℝ) + 1)) := by
    have h1 : 1 / (2 * (h : ℝ) + 1) =
        (4 * (h : ℝ) + 1) / ((2 * (h : ℝ) + 1) * (4 * (h : ℝ) + 1)) := by
      have : 4 * (h : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

private lemma sum_Icc_two_div_rem_lt_one_of_odd {h : ℕ} (hh : 2 ≤ h) :
    ∑ a ∈ Finset.Icc 2 (2 * h + 1),
        (((2 * h + 1) % a : ℕ) : ℝ) / ((a : ℝ) ^ 2 * (((2 * h + 1) / a : ℕ) : ℝ)) < 1 := by
  have hsplit := sum_Icc_two_div_rem_lt_split (m := 2 * h + 1) (by omega)
  have hdiv2 : (2 * h + 1) / 2 = h := by omega
  have hsubh : (2 * h + 1) - h = h + 1 := by omega
  have hsub2 : (2 * h + 1) - 2 = 2 * h - 1 := by omega
  rw [hdiv2, hsubh, hsub2] at hsplit
  have hlog1 : ∑ j ∈ Finset.Icc (h + 1) (2 * h - 1), (1 : ℝ) / (j : ℝ) <
      Real.log (((2 * h - 1 : ℕ) : ℝ) / (h : ℝ)) :=
    (log_lt_sum_inv_lt_log (u := h) (v := 2 * h - 1) (by omega) (by omega)).2
  have hsq_lt :
      ((2 * h + 1 : ℕ) : ℝ) * ∑ a ∈ Finset.Icc (h + 1) (2 * h + 1), (1 : ℝ) / (a : ℝ) ^ 2 <
        1 + 1 / (4 * (h : ℝ) + 3) := by
    have hs := sum_inv_sq_lt (u := h) (v := 2 * h + 1) (by omega) (by omega)
    have hm_pos : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_lt_mul_of_pos_left hs hm_pos
    have halg :
        ((2 * h + 1 : ℕ) : ℝ) *
            (2 / (2 * (h : ℝ) + 1) - 2 / (2 * ((2 * h + 1 : ℕ) : ℝ) + 1)) =
          1 + 1 / (4 * (h : ℝ) + 3) := by
      push_cast
      have h1 : 2 * (h : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 4 * (h : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    linarith
  have hlog2 : Real.log 2 < ∑ a ∈ Finset.Icc (h + 1) (2 * h + 1), (1 : ℝ) / (a : ℝ) := by
    have hres := (log_lt_sum_inv_lt_log (u := h) (v := 2 * h + 1) (by omega) (by omega)).1
    have hrat : (((2 * h + 1) + 1 : ℕ) : ℝ) / ((h + 1 : ℕ) : ℝ) = 2 := by
      have hm1 : (2 * h + 1) + 1 = 2 * (h + 1) := by omega
      rw [hm1]
      push_cast
      have : (h : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]
    rwa [hrat] at hres
  have hlog_diff :
      Real.log (((2 * h - 1 : ℕ) : ℝ) / (h : ℝ)) - Real.log 2 =
        Real.log (1 - 1 / (2 * (h : ℝ))) := by
    have h2h_pos : (0 : ℝ) < ((2 * h - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * h - 1 := by omega
      positivity
    have h1x : 1 - 1 / (2 * (h : ℝ)) = ((2 * h - 1 : ℕ) : ℝ) / (2 * (h : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * h), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      field_simp [hh_pos.ne']
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    rw [h1x, Real.log_div h2h_pos.ne' hh_pos.ne',
      Real.log_div h2h_pos.ne' (by positivity), Real.log_mul (by norm_num) hh_pos.ne']
    ring
  have hlog_final : 1 / (2 * (h : ℝ)) < -Real.log (1 - 1 / (2 * (h : ℝ))) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hx1 : 1 / (2 * (h : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    exact (log_one_add_lt_and_lt_neg_log_one_sub (by positivity) hx1).2
  have hrem_lt : 1 / (4 * (h : ℝ) + 3) < 1 / (2 * (h : ℝ)) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  linarith

/-- For every integer $m \ge 2$, $m \sum_{a=2}^m \frac{1}{a^2 \lfloor m/a \rfloor} < H_m$. -/
theorem mul_sum_inv_sq_floor_div_lt_harmonic {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * ∑ a ∈ Finset.Icc 2 m, (1 : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ)) <
      (harmonic m : ℝ) := by
  have hsum_eq :
      (m : ℝ) * ∑ a ∈ Finset.Icc 2 m, (1 : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ)) =
        ((harmonic m : ℝ) - 1) +
          ∑ a ∈ Finset.Icc 2 m, ((m % a : ℕ) : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, harmonic_sub_one_eq_sum_Icc_two (by omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
    have ham : a ≤ m := (Finset.mem_Icc.mp ha).2
    have hq_pos : 0 < m / a := Nat.div_pos ham (by omega)
    have hdivmod : (a : ℝ) * ((m / a : ℕ) : ℝ) + ((m % a : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.div_add_mod m a
    have ha_ne : (a : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      exact this.ne'
    have hq_ne : ((m / a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    field_simp [ha_ne, hq_ne]
    rw [← hdivmod]
  have hrem_lt :
      ∑ a ∈ Finset.Icc 2 m, ((m % a : ℕ) : ℝ) / ((a : ℝ) ^ 2 * ((m / a : ℕ) : ℝ)) < 1 := by
    rcases le_or_gt m 3 with hm3 | hm4
    · have hm_eq : m = 2 ∨ m = 3 := by omega
      rcases hm_eq with rfl | rfl
      · norm_num [Finset.Icc_self]
      · have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
        rw [hIcc, Finset.sum_pair (by decide)]
        norm_num
    · let h : ℕ := m / 2
      have hh : 2 ≤ h := by dsimp only [h]; omega
      have hm_cases : m = 2 * h ∨ m = 2 * h + 1 := by dsimp only [h]; omega
      rcases hm_cases with hm_even | hm_odd
      · rw [hm_even]
        exact sum_Icc_two_div_rem_lt_one_of_even hh
      · rw [hm_odd]
        exact sum_Icc_two_div_rem_lt_one_of_odd hh
  linarith

/-! ### Positivity and Upper Bound of Theorem 1.1 -/

/-- Positivity $0 < p(m, n)$ for all $m, n \in \mathbb{N}$, proved by tiling `rectBoard m n` with
$mn$ unit $1 \times 1$ squares. -/
theorem rectPartitionCount_pos (m n : ℕ) :
    0 < rectPartitionCount m n := by
  rw [rectPartitionCount_def, Set.ncard_pos (finite_isRectPartition m n)]
  let unitTile : RectTile := ⟨1, 1, Nat.one_pos, Nat.one_pos⟩
  let tiles : Fin (m * n) → RectTile := fun _ ↦ unitTile
  let anchors : Fin (m * n) → ℤ × ℤ := fun i ↦ ((i.1 / n : ℕ), (i.1 % n : ℕ))
  let P : Multiset CanonRect :=
    Multiset.ofList (List.ofFn fun i : Fin (m * n) ↦ CanonRect.ofRectTile (tiles i))
  refine ⟨P, ?_⟩
  change IsRectPartition m n P
  rw [isRectPartition_def]
  refine ⟨m * n, tiles, anchors, rfl, fun i p hp ↦ ?_, fun i j hij ↦ ?_, fun p hp ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 (by simpa using i)
    · rw [RectTile.mem_cellsAt] at hp
      rw [mem_rectBoard]
      have hdiv : i.1 / n < m :=
        Nat.div_lt_of_lt_mul (i.isLt.trans_eq (Nat.mul_comm m n))
      have hmod : i.1 % n < n := Nat.mod_lt i.1 hn
      have hdiv_z : ((i.1 / n : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast hdiv
      have hmod_z : ((i.1 % n : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hmod
      have hdiv_nn : (0 : ℤ) ≤ ((i.1 / n : ℕ) : ℤ) := Int.natCast_nonneg _
      have hmod_nn : (0 : ℤ) ≤ ((i.1 % n : ℕ) : ℤ) := Int.natCast_nonneg _
      dsimp only [anchors, tiles, unitTile] at hp
      refine ⟨by omega, by omega, by omega, by omega⟩
  · rw [Finset.disjoint_left]
    intro p hpi hpj
    rw [RectTile.mem_cellsAt] at hpi hpj
    have hw : ∀ k, (tiles k).width = 1 := fun _ ↦ rfl
    have hh : ∀ k, (tiles k).height = 1 := fun _ ↦ rfl
    simp only [hw, hh] at hpi hpj
    have ha_eq : anchors i = anchors j := Prod.ext (by omega) (by omega)
    have hdiv_eq : i.1 / n = j.1 / n := by
      have h1 := congrArg Prod.fst ha_eq
      dsimp only [anchors] at h1
      exact_mod_cast h1
    have hmod_eq : i.1 % n = j.1 % n := by
      have h2 := congrArg Prod.snd ha_eq
      dsimp only [anchors] at h2
      exact_mod_cast h2
    have hval : i.1 = j.1 := by
      calc i.1 = n * (i.1 / n) + i.1 % n := (Nat.div_add_mod i.1 n).symm
        _ = n * (j.1 / n) + j.1 % n := by rw [hdiv_eq, hmod_eq]
        _ = j.1 := Nat.div_add_mod j.1 n
    exact hij (Fin.ext hval)
  · rw [mem_rectBoard] at hp
    let x : ℕ := Int.toNat p.1
    let y : ℕ := Int.toNat p.2
    have hx_eq : (x : ℤ) = p.1 := Int.toNat_of_nonneg hp.1
    have hy_eq : (y : ℤ) = p.2 := Int.toNat_of_nonneg hp.2.2.1
    have hx_lt : x < m := by omega
    have hy_lt : y < n := by omega
    have hidx_lt : x * n + y < m * n := by
      calc x * n + y < x * n + n := by omega
        _ = (x + 1) * n := by ring
        _ ≤ m * n := Nat.mul_le_mul_right n (by omega)
    let i : Fin (m * n) := ⟨x * n + y, hidx_lt⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RectTile.mem_cellsAt]
    have hn_pos : 0 < n := by omega
    have hdiv : i.1 / n = x := by
      dsimp only [i]
      rw [mul_comm x n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hy_lt, add_zero]
    have hmod : i.1 % n = y := by
      dsimp only [i]
      rw [mul_comm x n, Nat.mul_add_mod, Nat.mod_eq_of_lt hy_lt]
    refine ⟨i, ?_, ?_, ?_, ?_⟩
    · dsimp only [anchors]; rw [hdiv, hx_eq]
    · dsimp only [anchors, tiles]; rw [hdiv, hx_eq]; change p.1 < p.1 + 1; omega
    · dsimp only [anchors]; rw [hmod, hy_eq]
    · dsimp only [anchors, tiles]; rw [hmod, hy_eq]; change p.2 < p.2 + 1; omega

private def rectAreaCount (m k : ℕ) : ℕ :=
  #((Finset.Icc 1 m).filter fun a ↦ a ∣ k ∧ a * a ≤ k)

private lemma rectAreaCount_le (m k : ℕ) : rectAreaCount m k ≤ m := by
  calc rectAreaCount m k
      ≤ #(Finset.Icc 1 m) := Finset.card_filter_le _ _
    _ = m := by rw [Nat.card_Icc]; omega

private lemma hasPolyWeightGrowth_rectAreaCount (m : ℕ) :
    Combinatorics.HasPolyWeightGrowth (rectAreaCount m) :=
  (Combinatorics.hasPolyWeightGrowth_const m).mono fun k _ ↦ rectAreaCount_le m k

private def rectColor (m : ℕ) (r : CanonRect) : ℕ :=
  #(((Finset.Icc 1 m).filter fun a ↦ a ∣ r.area ∧ a * a ≤ r.area).filter (· < r.width))

private lemma rectColor_lt {m : ℕ} {r : CanonRect} (hr : r.width ≤ m) :
    rectColor m r < rectAreaCount m r.area := by
  dsimp only [rectColor, rectAreaCount]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem : r.width ∈ (Finset.Icc 1 m).filter fun a ↦ a ∣ r.area ∧ a * a ≤ r.area := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨r.width_pos, hr⟩, ?_, ?_⟩
    · rw [CanonRect.area_def]
      exact dvd_mul_right r.width r.height
    · rw [CanonRect.area_def]
      exact Nat.mul_le_mul_left r.width r.width_le_height
  have := Finset.mem_filter.mp (hsub hmem)
  exact lt_irrefl r.width this.2

private lemma encodeRect_injOn (m : ℕ) :
    Set.InjOn (fun r : CanonRect ↦ (r.area, rectColor m r)) {r : CanonRect | r.width ≤ m} := by
  intro r₁ hr₁ r₂ hr₂ heq
  have harea : r₁.area = r₂.area := congrArg Prod.fst heq
  have hcol : rectColor m r₁ = rectColor m r₂ := congrArg Prod.snd heq
  let S : Finset ℕ := (Finset.Icc 1 m).filter fun a ↦ a ∣ r₁.area ∧ a * a ≤ r₁.area
  have hmem₁ : r₁.width ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨r₁.width_pos, hr₁⟩, ?_, ?_⟩
    · rw [CanonRect.area_def]; exact dvd_mul_right _ _
    · rw [CanonRect.area_def]; exact Nat.mul_le_mul_left _ r₁.width_le_height
  have hmem₂ : r₂.width ∈ S := by
    dsimp only [S]
    rw [harea]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨r₂.width_pos, hr₂⟩, ?_, ?_⟩
    · rw [CanonRect.area_def]; exact dvd_mul_right _ _
    · rw [CanonRect.area_def]; exact Nat.mul_le_mul_left _ r₂.width_le_height
  have hcol_S : #(S.filter (· < r₁.width)) = #(S.filter (· < r₂.width)) := by
    have h1 : rectColor m r₁ = #(S.filter (· < r₁.width)) := rfl
    have h2 : rectColor m r₂ = #(S.filter (· < r₂.width)) := by
      dsimp only [rectColor, S]
      rw [harea]
    linarith
  have hw : r₁.width = r₂.width := by
    rcases lt_trichotomy r₁.width r₂.width with hlt | heqw | hgt
    · have hss : S.filter (· < r₁.width) ⊂ S.filter (· < r₂.width) := by
        rw [Finset.ssubset_iff_of_subset (fun a ha ↦ by
          have := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨this.1, this.2.trans hlt⟩)]
        exact ⟨r₁.width, Finset.mem_filter.mpr ⟨hmem₁, hlt⟩, by simp⟩
      exact absurd hcol_S (Finset.card_lt_card hss).ne
    · exact heqw
    · have hss : S.filter (· < r₂.width) ⊂ S.filter (· < r₁.width) := by
        rw [Finset.ssubset_iff_of_subset (fun a ha ↦ by
          have := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨this.1, this.2.trans hgt⟩)]
        exact ⟨r₂.width, Finset.mem_filter.mpr ⟨hmem₂, hgt⟩, by simp⟩
      exact absurd hcol_S.symm (Finset.card_lt_card hss).ne
  have hh : r₁.height = r₂.height := by
    have hmul : r₁.width * r₁.height = r₁.width * r₂.height := by
      calc r₁.width * r₁.height = r₁.area := (CanonRect.area_def r₁).symm
        _ = r₂.area := harea
        _ = r₂.width * r₂.height := CanonRect.area_def r₂
        _ = r₁.width * r₂.height := by rw [hw]
    exact Nat.mul_left_cancel r₁.width_pos hmul
  exact CanonRect.ext hw hh

private lemma unconstrainedAreaCount_le_weightedPartitionCount (m l : ℕ) :
    unconstrainedAreaCount m l ≤ Combinatorics.weightedPartitionCount (rectAreaCount m) l := by
  let S : Set (Multiset CanonRect) :=
    {P : Multiset CanonRect | (∀ r ∈ P, r.width ≤ m) ∧ (P.map CanonRect.area).sum = l}
  let enc : CanonRect → ℕ × ℕ := fun r ↦ (r.area, rectColor m r)
  let φ : S → Combinatorics.ColoredPartition (rectAreaCount m) l := fun ⟨P, hP⟩ ↦
    { parts := P.map enc
      parts_pos := fun {p} hp ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp
        exact r.area_pos
      parts_color := fun {p} hp ↦ by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
        exact rectColor_lt (hP.1 r hr)
      parts_sum := by
        rw [Multiset.map_map]
        exact hP.2 }
  have hφ_inj : Function.Injective φ := by
    intro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ heq
    have hmap : P₁.map enc = P₂.map enc := congrArg Combinatorics.ColoredPartition.parts heq
    ext r
    by_cases hr : r.width ≤ m
    · have hcount₁ : (P₁.map enc).count (enc r) = P₁.count r := by
        rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
        congr 1
        refine Multiset.filter_congr fun x hx ↦ ?_
        constructor
        · intro h
          exact encodeRect_injOn m hr (hP₁.1 x hx) h
        · rintro rfl
          rfl
      have hcount₂ : (P₂.map enc).count (enc r) = P₂.count r := by
        rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
        congr 1
        refine Multiset.filter_congr fun x hx ↦ ?_
        constructor
        · intro h
          exact encodeRect_injOn m hr (hP₂.1 x hx) h
        · rintro rfl
          rfl
      rw [← hcount₁, ← hcount₂, hmap]
    · have hr1 : r ∉ P₁ := fun h ↦ hr (hP₁.1 r h)
      have hr2 : r ∉ P₂ := fun h ↦ hr (hP₂.1 r h)
      rw [Multiset.count_eq_zero_of_notMem hr1, Multiset.count_eq_zero_of_notMem hr2]
  rw [unconstrainedAreaCount_def, Set.ncard_def]
  calc Nat.card S
      ≤ Nat.card (Combinatorics.ColoredPartition (rectAreaCount m) l) :=
        Nat.card_le_card_of_injective φ hφ_inj
    _ = Fintype.card (Combinatorics.ColoredPartition (rectAreaCount m) l) :=
        Nat.card_eq_fintype_card
    _ = Combinatorics.weightedPartitionCount (rectAreaCount m) l :=
        Combinatorics.card_coloredPartition (rectAreaCount m) l

private lemma prod_weightedPartition_factor_le_exp (m : ℕ) {t : ℝ} (ht : 0 < t)
    (N : ℕ) :
    (∏ k ∈ Finset.range N,
      ((1 - (Real.exp (-t)) ^ (k + 1)) ^ rectAreaCount m (k + 1))⁻¹) ≤
        Real.exp (Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t)) := by
  let q : ℝ := Real.exp (-t)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfac_pos : ∀ k : ℕ, 0 < ((1 - q ^ (k + 1)) ^ rectAreaCount m (k + 1))⁻¹ := fun k ↦ by
    have hq_pow : q ^ (k + 1) < 1 := pow_lt_one₀ hq_pos.le hq_lt (Nat.succ_ne_zero k)
    exact inv_pos.mpr (pow_pos (sub_pos.mpr hq_pow) _)
  have hprod_pos :
      0 < ∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) ^ rectAreaCount m (k + 1))⁻¹ :=
    Finset.prod_pos fun k _ ↦ hfac_pos k
  rw [← Real.exp_log hprod_pos, Real.exp_le_exp]
  rw [Real.log_prod fun k _ ↦ (hfac_pos k).ne']
  have hlog_eq : ∀ k : ℕ,
      Real.log (((1 - q ^ (k + 1)) ^ rectAreaCount m (k + 1))⁻¹) =
        (rectAreaCount m (k + 1) : ℝ) * Real.log (1 / (1 - q ^ (k + 1))) := by
    intro k
    rw [Real.log_inv, Real.log_pow, one_div, Real.log_inv]
    ring
  simp_rw [hlog_eq]
  have hlog_nn : ∀ k : ℕ, 0 ≤ Real.log (1 / (1 - q ^ (k + 1))) := fun k ↦ by
    have hq_pow_pos : 0 < q ^ (k + 1) := pow_pos hq_pos _
    have hq_pow_lt : q ^ (k + 1) < 1 := pow_lt_one₀ hq_pos.le hq_lt (Nat.succ_ne_zero k)
    refine Real.log_nonneg ?_
    rw [one_le_div (by linarith)]
    linarith
  have hstep1 :
      ∑ k ∈ Finset.range N, (rectAreaCount m (k + 1) : ℝ) * Real.log (1 / (1 - q ^ (k + 1))) ≤
        ∑ k ∈ Finset.range N, ∑ a ∈ Finset.Icc 1 m,
          (if a ∣ k + 1 then Real.log (1 / (1 - q ^ (k + 1))) else 0) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcnt : rectAreaCount m (k + 1) ≤ #((Finset.Icc 1 m).filter (fun a ↦ a ∣ k + 1)) := by
      dsimp only [rectAreaCount]
      refine Finset.card_le_card fun a ha ↦ ?_
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
    have hmul : (rectAreaCount m (k + 1) : ℝ) * Real.log (1 / (1 - q ^ (k + 1))) ≤
        (#((Finset.Icc 1 m).filter (fun a ↦ a ∣ k + 1)) : ℝ) *
          Real.log (1 / (1 - q ^ (k + 1))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (hlog_nn k)
    have hsum_ite :
        (#((Finset.Icc 1 m).filter (fun a ↦ a ∣ k + 1)) : ℝ) *
            Real.log (1 / (1 - q ^ (k + 1))) =
          ∑ a ∈ Finset.Icc 1 m,
            (if a ∣ k + 1 then Real.log (1 / (1 - q ^ (k + 1))) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    exact hmul.trans_eq hsum_ite
  rw [Finset.sum_comm] at hstep1
  have hstep2 :
      ∑ a ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range N,
          (if a ∣ k + 1 then Real.log (1 / (1 - q ^ (k + 1))) else 0) ≤
        ∑ a ∈ Finset.Icc 1 m, Real.pi ^ 2 / (6 * ((a : ℝ) * t)) := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hau : 0 < (a : ℝ) * t := by positivity
    let g : ℕ → ℝ := fun k ↦ Real.log (1 / (1 - q ^ (k + 1)))
    have hg_nn : ∀ k, 0 ≤ g k := hlog_nn
    have hfilter_eq :
        ∑ k ∈ Finset.range N, (if a ∣ k + 1 then g k else 0) =
          ∑ k ∈ (Finset.range N).filter (fun k ↦ a ∣ k + 1), g k := by
      rw [Finset.sum_filter]
    have hinj : Set.InjOn (fun j : ℕ ↦ (j + 1) * a - 1) ↑(Finset.range N) := by
      intro j₁ _ j₂ _ heq
      have h1 : 1 ≤ (j₁ + 1) * a := Nat.mul_pos (Nat.succ_pos j₁) ha1
      have h2 : 1 ≤ (j₂ + 1) * a := Nat.mul_pos (Nat.succ_pos j₂) ha1
      have hmul : (j₁ + 1) * a = (j₂ + 1) * a := by
        have h' := congrArg (· + 1) heq
        dsimp only at h'
        rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at h'
      exact Nat.succ.inj (Nat.mul_right_cancel ha1 hmul)
    have hsub :
        (Finset.range N).filter (fun k ↦ a ∣ k + 1) ⊆
          (Finset.range N).image (fun j : ℕ ↦ (j + 1) * a - 1) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_image]
      let qk : ℕ := (k + 1) / a
      have hqk_pos : 1 ≤ qk := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hk.2) ha1
      have hqk_le : qk ≤ k + 1 := Nat.div_le_self (k + 1) a
      refine ⟨qk - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hmul : (qk - 1 + 1) * a = k + 1 := by
        rw [Nat.sub_add_cancel hqk_pos]
        exact Nat.div_mul_cancel hk.2
      omega
    have hterm_eq : ∀ j : ℕ,
        g ((j + 1) * a - 1) =
          Real.log (1 / (1 - Real.exp (-((j + 1 : ℕ) : ℝ) * ((a : ℝ) * t)))) := by
      intro j
      dsimp only [g, q]
      have h1 : 1 ≤ (j + 1) * a := Nat.mul_pos (Nat.succ_pos j) ha1
      rw [Nat.sub_add_cancel h1, exp_neg_mul_pow]
      congr 4
      push_cast
      ring
    calc ∑ k ∈ Finset.range N, (if a ∣ k + 1 then g k else 0)
        = ∑ k ∈ (Finset.range N).filter (fun k ↦ a ∣ k + 1), g k := hfilter_eq
      _ ≤ ∑ k ∈ (Finset.range N).image (fun j : ℕ ↦ (j + 1) * a - 1), g k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hg_nn k
      _ = ∑ j ∈ Finset.range N, g ((j + 1) * a - 1) := Finset.sum_image hinj
      _ = ∑ j ∈ Finset.range N,
            Real.log (1 / (1 - Real.exp (-((j + 1 : ℕ) : ℝ) * ((a : ℝ) * t)))) :=
          Finset.sum_congr rfl fun j _ ↦ hterm_eq j
      _ ≤ ∑' j : ℕ, Real.log (1 / (1 - Real.exp (-((j + 1 : ℕ) : ℝ) * ((a : ℝ) * t)))) :=
          (summable_log_one_div_one_sub_exp hau).sum_le_tsum (Finset.range N) fun j _ ↦ by
            rw [← hterm_eq j]
            exact hg_nn _
      _ ≤ Real.pi ^ 2 / (6 * ((a : ℝ) * t)) := tsum_log_one_div_one_sub_exp_le hau
  have hharmonic :
      ∑ a ∈ Finset.Icc 1 m, Real.pi ^ 2 / (6 * ((a : ℝ) * t)) =
        Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t) := by
    rw [harmonic_cast_eq_sum_Icc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  exact hstep1.trans (hstep2.trans_eq hharmonic)

/-- For $1 \le m \le n$,
$p(m, n) \le \exp\bigl(\pi\sqrt{\tfrac{2m H_m}{3}}\sqrt{n}\bigr)$. -/
theorem rectPartitionCount_le_exp {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (rectPartitionCount m n : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ)) := by
  have hn : 1 ≤ n := hm.trans hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hH_pos : (0 : ℝ) < (harmonic m : ℝ) := harmonic_pos hm
  let t : ℝ := Real.pi * Real.sqrt ((harmonic m : ℝ) / (6 * (m : ℝ) * (n : ℝ)))
  have ht_pos : 0 < t := by
    dsimp only [t]
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  let q : ℝ := Real.exp (-t)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_abs : |q| < 1 := abs_lt.mpr ⟨by linarith, hq_lt⟩
  let α := rectAreaCount m
  have hα := hasPolyWeightGrowth_rectAreaCount m
  have hprod_tendsto :=
    (Combinatorics.hasProd_real_weightedPartitionCount hα hq_abs).tendsto_prod_nat
  have htsum_le :
      (∑' l : ℕ, (Combinatorics.weightedPartitionCount α l : ℝ) * q ^ l) ≤
        Real.exp (Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t)) :=
    le_of_tendsto hprod_tendsto (Filter.Eventually.of_forall
      (prod_weightedPartition_factor_le_exp m ht_pos))
  have hterm_le :
      (Combinatorics.weightedPartitionCount α (m * n) : ℝ) * q ^ (m * n) ≤
        ∑' l : ℕ, (Combinatorics.weightedPartitionCount α l : ℝ) * q ^ l := by
    have hs := Combinatorics.summable_real_weightedPartitionCount_mul_pow hα hq_abs
    simpa only [Finset.sum_singleton] using
      hs.sum_le_tsum {m * n} (fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_pos.le l))
  have hp_le_w :
      (rectPartitionCount m n : ℝ) ≤
        (Combinatorics.weightedPartitionCount α (m * n) : ℝ) := by
    exact_mod_cast (rectPartitionCount_le_unconstrainedAreaCount hmn).trans
      (unconstrainedAreaCount_le_weightedPartitionCount m (m * n))
  have hq_pow : q ^ (m * n) = Real.exp (-(t * ((m : ℝ) * (n : ℝ)))) := by
    dsimp only [q]
    rw [exp_neg_mul_pow]
    congr 1
    push_cast
    ring
  have hcomb :
      (rectPartitionCount m n : ℝ) ≤
        Real.exp (t * ((m : ℝ) * (n : ℝ)) + Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t)) := by
    have h1 :
        (rectPartitionCount m n : ℝ) * Real.exp (-(t * ((m : ℝ) * (n : ℝ)))) ≤
          Real.exp (Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t)) := by
      calc (rectPartitionCount m n : ℝ) * Real.exp (-(t * ((m : ℝ) * (n : ℝ))))
          = (rectPartitionCount m n : ℝ) * q ^ (m * n) := by rw [hq_pow]
        _ ≤ (Combinatorics.weightedPartitionCount α (m * n) : ℝ) * q ^ (m * n) :=
            mul_le_mul_of_nonneg_right hp_le_w (pow_nonneg hq_pos.le _)
        _ ≤ Real.exp (Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t)) := hterm_le.trans htsum_le
    have h2 :
        (rectPartitionCount m n : ℝ) ≤
          Real.exp (Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t)) *
            Real.exp (t * ((m : ℝ) * (n : ℝ))) := by
      calc (rectPartitionCount m n : ℝ)
          = ((rectPartitionCount m n : ℝ) * Real.exp (-(t * ((m : ℝ) * (n : ℝ))))) *
              Real.exp (t * ((m : ℝ) * (n : ℝ))) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ Real.exp (Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t)) *
              Real.exp (t * ((m : ℝ) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_add, add_comm] at h2
    exact h2
  let target : ℝ := Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ)
  have hhalf_sq : (target / 2) ^ 2 = Real.pi ^ 2 * (harmonic m : ℝ) * (m : ℝ) * (n : ℝ) / 6 := by
    have hsqrt2 : Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) ^ 2 =
        2 * (m : ℝ) * (harmonic m : ℝ) / 3 :=
      Real.sq_sqrt (by positivity)
    have hsqrt3 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    dsimp only [target]
    calc (Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) *
            Real.sqrt (n : ℝ) / 2) ^ 2
        = Real.pi ^ 2 * (Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) ^ 2 *
            Real.sqrt (n : ℝ) ^ 2) / 4 := by ring
      _ = Real.pi ^ 2 * ((2 * (m : ℝ) * (harmonic m : ℝ) / 3) * (n : ℝ)) / 4 := by
          rw [hsqrt2, hsqrt3]
      _ = Real.pi ^ 2 * (harmonic m : ℝ) * (m : ℝ) * (n : ℝ) / 6 := by ring
  have hleft_eq : t * ((m : ℝ) * (n : ℝ)) = target / 2 := by
    rw [← sq_eq_sq₀ (by positivity) (by dsimp only [target]; positivity), hhalf_sq]
    have hsqrt1 : Real.sqrt ((harmonic m : ℝ) / (6 * (m : ℝ) * (n : ℝ))) ^ 2 =
        (harmonic m : ℝ) / (6 * (m : ℝ) * (n : ℝ)) :=
      Real.sq_sqrt (by positivity)
    dsimp only [t]
    calc (Real.pi * Real.sqrt ((harmonic m : ℝ) / (6 * (m : ℝ) * (n : ℝ))) *
            ((m : ℝ) * (n : ℝ))) ^ 2
        = Real.pi ^ 2 * (Real.sqrt ((harmonic m : ℝ) / (6 * (m : ℝ) * (n : ℝ))) ^ 2) *
            ((m : ℝ) * (n : ℝ)) ^ 2 := by ring
      _ = Real.pi ^ 2 * ((harmonic m : ℝ) / (6 * (m : ℝ) * (n : ℝ))) *
            ((m : ℝ) * (n : ℝ)) ^ 2 := by rw [hsqrt1]
      _ = Real.pi ^ 2 * (harmonic m : ℝ) * (m : ℝ) * (n : ℝ) / 6 := by
          field_simp
  have hright_eq : Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t) = target / 2 := by
    have hprod_sq :
        (Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t)) * (t * ((m : ℝ) * (n : ℝ))) =
          (target / 2) ^ 2 := by
      have ht_ne : t ≠ 0 := ht_pos.ne'
      rw [hhalf_sq]
      field_simp [ht_ne]
    rw [hleft_eq] at hprod_sq
    have htgt_pos : 0 < target / 2 := by
      rw [← hleft_eq]
      positivity
    exact mul_right_cancel₀ htgt_pos.ne' (by linarith [sq (target / 2)])
  have hexp_eq :
      t * ((m : ℝ) * (n : ℝ)) + Real.pi ^ 2 * (harmonic m : ℝ) / (6 * t) = target := by
    linarith
  rwa [hexp_eq] at hcomb

/-- Logarithmic upper bound $\log p(m, n) \le \pi\sqrt{\tfrac{2m H_m}{3}}\sqrt{n}$ for
$1 \le m \le n$. -/
theorem log_rectPartitionCount_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.log (rectPartitionCount m n : ℝ) ≤
      Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ) := by
  have hp_pos : (0 : ℝ) < (rectPartitionCount m n : ℝ) := by
    exact_mod_cast rectPartitionCount_pos m n
  calc Real.log (rectPartitionCount m n : ℝ)
      ≤ Real.log (Real.exp
          (Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ))) :=
        Real.log_le_log hp_pos (rectPartitionCount_le_exp hm hmn)
    _ = Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ) :=
        Real.log_exp _

/-- Classical Hardy--Ramanujan upper bound $p(n) \le \exp\bigl(\pi\sqrt{2n/3}\bigr)$ for every
$n \in \mathbb{N}$, deduced from $p(1, n) = p(n)$. -/
theorem card_partition_le_exp (n : ℕ) :
    (Fintype.card n.Partition : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← rectPartitionCount_one_eq n]
    have h := rectPartitionCount_le_exp (m := 1) le_rfl hn
    have hH1 : (harmonic 1 : ℝ) = 1 := by
      rw [harmonic_succ, harmonic_zero]
      norm_num
    have hsqrt :
        Real.pi * Real.sqrt (2 * ((1 : ℕ) : ℝ) * (harmonic 1 : ℝ) / 3) * Real.sqrt (n : ℝ) =
          Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
      rw [hH1, Nat.cast_one, mul_assoc, ← Real.sqrt_mul (by norm_num)]
      congr 2
      ring
    rwa [hsqrt] at h

end Papers.arxiv_2608_22955
