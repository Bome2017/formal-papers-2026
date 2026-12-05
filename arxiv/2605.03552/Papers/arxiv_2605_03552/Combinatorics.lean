module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Della Fiore, "Pareto-type
   finite-block optimality for source codes: a constrained Markov example", arXiv:2605.03552
   (v1), https://arxiv.org/abs/2605.03552. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Order.Filter.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Generating-Function Machinery for the Constrained Markov Code

This module formalizes the combinatorial array `uCoeff`, the central imbalance sequences
`centralC`, `centralD`, `centralB`, `centralA`, the formal and analytic generating function for
`centralD`, and the Stirling and ratio asymptotics needed for the finite-block Pareto improvement
bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_03552.uCoeff`: the weighted binomial array
  `U(m, j) = Nat.choose (m - j) j * 2 ^ j` for `0 ≤ j` and `2 * j ≤ m` (and `0` otherwise),
  together with its Pascal recurrence `uCoeff_recurrence`, row-sum closed form
  `four_mul_sum_uCoeff_eq`, and tail saturation inequality `uCoeff_tail_ineq`.
* `Papers.arxiv_2605_03552.centralC`, `Papers.arxiv_2605_03552.centralD`,
  `Papers.arxiv_2605_03552.centralB`, `Papers.arxiv_2605_03552.centralA`: central binomial
  and slice-imbalance sequences, with identities `centralD_eq_two_mul_centralA_add_centralB`,
  `centralD_add_prev`, `two_mul_centralB_add_centralD`, `centralD_eq_alternating_sum`,
  `centralB_eq`, and strict positivity/upper bounds `centralD_pos_and_lt`,
  `centralD_real_bounds`, `centralB_pos_and_lt`, `centralB_real_bounds`.
* `Papers.arxiv_2605_03552.centralDSeries`, `Papers.arxiv_2605_03552.centralDSeries_mul_eq`,
  `Papers.arxiv_2605_03552.centralDSeries_eq`, `Papers.arxiv_2605_03552.centralD_hasSum`:
  formal power series identity in `ℚ⟦X⟧` and convergent series identity in `ℝ` for `|z| < 1 / 8`.
* `Papers.arxiv_2605_03552.centralBinomProb`,
  `Papers.arxiv_2605_03552.centralBinomProb_isEquivalent`,
  `Papers.arxiv_2605_03552.tendsto_sqrt_pi_mul_centralBinomProb`,
  `Papers.arxiv_2605_03552.tendsto_centralD_div_centralC`: Stirling asymptotic equivalence for
  `Nat.centralBinom t * 4 ^ (-t)` and convergence `centralD t / centralC t → 1 / 9`.

## Source correspondence

* `arXiv:2605.03552v1`, Section 3 & Section 4:
  * Cost-class size recurrence and closed form (Lemma 2): `four_mul_sum_uCoeff_eq`.
  * Weighted binomial array `U(m, j)` and Pascal recurrence: `uCoeff`, `uCoeff_recurrence`.
  * Tail saturation (Lemma 6): `uCoeff_tail_ineq`.
  * Alternating-sum and central-sequence estimates (Lemma 7): `centralC`, `centralD`, `centralB`,
    `centralD_add_prev`, `two_mul_centralB_add_centralD`, `centralD_eq_alternating_sum`,
    `centralD_pos_and_lt`, `centralB_eq`, `centralB_pos_and_lt`, `centralDSeries`,
    `centralDSeries_mul_eq`, `centralDSeries_eq`, `centralD_hasSum`.
  * Even-block slice decomposition (Lemma 8): `centralA`,
    `centralD_eq_two_mul_centralA_add_centralB`.
  * Asymptotic improvement (Corollary 2): `centralBinomProb`, `centralBinomProb_isEquivalent`,
    `tendsto_sqrt_pi_mul_centralBinomProb`, `tendsto_centralD_div_centralC`.
-/

@[expose] public section

namespace Papers.arxiv_2605_03552

/-! ### The Weighted Binomial Array `uCoeff` -/

/-- Weighted binomial array `U(m, j) = Nat.choose (m - j) j * 2 ^ j` when `0 ≤ j` and `2 * j ≤ m`,
and `0` otherwise. -/
def uCoeff (m : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ j ∧ 2 * j ≤ m then Nat.choose (m - j.toNat) j.toNat * 2 ^ j.toNat else 0

/-- Definitional expansion of `uCoeff`. -/
theorem uCoeff_def (m : ℕ) (j : ℤ) :
    uCoeff m j =
      if 0 ≤ j ∧ 2 * j ≤ m then Nat.choose (m - j.toNat) j.toNat * 2 ^ j.toNat else 0 :=
  rfl

/-- `uCoeff m j` vanishes for negative `j`. -/
@[simp]
theorem uCoeff_of_neg {m : ℕ} {j : ℤ} (hj : j < 0) : uCoeff m j = 0 := by
  rw [uCoeff_def]
  split_ifs with h
  · omega
  · rfl

/-- `uCoeff m j` vanishes when `2 * j > m`. -/
@[simp]
theorem uCoeff_of_two_mul_gt {m : ℕ} {j : ℤ} (hj : (m : ℤ) < 2 * j) : uCoeff m j = 0 := by
  rw [uCoeff_def]
  split_ifs with h
  · omega
  · rfl

/-- Evaluation of `uCoeff m j` on nonnegative integers `j : ℕ`. -/
@[simp, grind =]
theorem uCoeff_nat (m j : ℕ) :
    uCoeff m (j : ℤ) = if 2 * j ≤ m then Nat.choose (m - j) j * 2 ^ j else 0 := by
  rw [uCoeff_def]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · omega
  · rfl

/-- `uCoeff m 0 = 1` for every `m : ℕ`. -/
@[simp, grind =]
theorem uCoeff_zero (m : ℕ) : uCoeff m 0 = 1 := by
  have h := uCoeff_nat m 0
  simpa using h

/-- Pascal-type recurrence `uCoeff (m + 1) j = uCoeff m j + 2 * uCoeff (m - 1) (j - 1)` for
`1 ≤ m` and `j : ℤ`. -/
theorem uCoeff_recurrence (m : ℕ) (hm : 1 ≤ m) (j : ℤ) :
    uCoeff (m + 1) j = uCoeff m j + 2 * uCoeff (m - 1) (j - 1) := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hj1 : j - 1 < 0 := by omega
    rw [uCoeff_of_neg hj, uCoeff_of_neg hj, uCoeff_of_neg hj1, mul_zero, add_zero]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = ((k + 1 : ℕ) : ℤ) := ⟨(j - 1).toNat, by omega⟩
    have hj1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hj1, uCoeff_nat, uCoeff_nat, uCoeff_nat]
    split_ifs with h1 h2 h3 h3
    · have hc : Nat.choose (m + 1 - (k + 1)) (k + 1) =
          Nat.choose (m - (k + 1)) (k + 1) + Nat.choose (m - 1 - k) k := by
        rw [show m + 1 - (k + 1) = (m - k - 1) + 1 by omega,
          show m - (k + 1) = m - k - 1 by omega,
          show m - 1 - k = m - k - 1 by omega, Nat.choose_succ_succ, Nat.add_comm]
      rw [hc]
      ring
    · omega
    · have hm_eq : m = 2 * k + 1 := by omega
      subst hm_eq
      rw [show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega,
        show 2 * k + 1 - 1 - k = k by omega, Nat.choose_self, Nat.choose_self]
      ring
    · omega
    · omega
    · omega
    · omega
    · rfl

private lemma sum_uCoeff_eq_of_le {m N : ℕ} (h : m + 1 ≤ N) :
    ∑ j ∈ Finset.range N, uCoeff m j = ∑ j ∈ Finset.range (m + 1), uCoeff m j := by
  symm
  refine Finset.sum_subset (Finset.range_mono h) fun j hj1 hj2 => ?_
  rw [Finset.mem_range] at hj1 hj2
  exact uCoeff_of_two_mul_gt (by omega)

private lemma sum_uCoeff_recurrence {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 2), uCoeff (m + 1) j =
      ∑ j ∈ Finset.range (m + 1), uCoeff m j +
        2 * ∑ j ∈ Finset.range m, uCoeff (m - 1) j := by
  simp_rw [uCoeff_recurrence m hm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_uCoeff_eq_of_le (by omega)]
  congr 1
  rw [Finset.sum_range_succ']
  have hneg : uCoeff (m - 1) (((0 : ℕ) : ℤ) - 1) = 0 := uCoeff_of_neg (by omega)
  rw [hneg, add_zero]
  have hshift : ∑ k ∈ Finset.range (m + 1), uCoeff (m - 1) (((k + 1 : ℕ) : ℤ) - 1) =
      ∑ k ∈ Finset.range (m + 1), uCoeff (m - 1) k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega
  rw [hshift, sum_uCoeff_eq_of_le (by omega), Nat.sub_add_cancel hm]

/-- Closed form for `3 * (4 * ∑ j ∈ Finset.range (m + 1), uCoeff m j)` in `ℤ`. -/
theorem four_mul_sum_uCoeff_eq (m : ℕ) :
    (3 * (4 * ∑ j ∈ Finset.range (m + 1), uCoeff m j) : ℤ) =
      2 ^ (m + 3) + 4 * (-1 : ℤ) ^ (m + 2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · norm_num
    · norm_num [Finset.sum_range_succ]
    · have hrec := sum_uCoeff_recurrence (m := k + 1) (by omega)
      have hrecZ : (∑ j ∈ Finset.range (k + 3), (uCoeff (k + 2) j : ℤ)) =
          (∑ j ∈ Finset.range (k + 2), (uCoeff (k + 1) j : ℤ)) +
            2 * (∑ j ∈ Finset.range (k + 1), (uCoeff k j : ℤ)) := by
        exact_mod_cast hrec
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      push_cast at ih1 ih0 ⊢
      rw [hrecZ]
      calc
        3 * (4 * ((∑ j ∈ Finset.range (k + 2), (uCoeff (k + 1) j : ℤ)) +
            2 * ∑ j ∈ Finset.range (k + 1), (uCoeff k j : ℤ)))
            = 3 * (4 * ∑ j ∈ Finset.range (k + 2), (uCoeff (k + 1) j : ℤ)) +
                2 * (3 * (4 * ∑ j ∈ Finset.range (k + 1), (uCoeff k j : ℤ))) := by ring
        _ = (2 ^ (k + 1 + 3) + 4 * (-1 : ℤ) ^ (k + 1 + 2)) +
              2 * (2 ^ (k + 3) + 4 * (-1 : ℤ) ^ (k + 2)) := by rw [ih1, ih0]
        _ = 2 ^ (k + 2 + 3) + 4 * (-1 : ℤ) ^ (k + 2 + 2) := by ring

private lemma uCoeff_succ_mul {m k : ℕ} (hk : 2 * k + 2 ≤ m) :
    2 * (m - 2 * k) * (m - 2 * k - 1) * uCoeff m k =
      (m - k) * (k + 1) * uCoeff m (k + 1) := by
  rw [uCoeff_nat, ← Nat.cast_succ, uCoeff_nat]
  split_ifs with h1 h2
  · have hc1 : Nat.choose (m - k) (k + 1) * (k + 1) = Nat.choose (m - k) k * (m - 2 * k) := by
      have := Nat.choose_succ_right_eq (m - k) k
      rwa [show m - k - k = m - 2 * k by omega] at this
    have hc2 : Nat.choose (m - k) (k + 1) * (m - 2 * k - 1) =
        Nat.choose (m - k - 1) (k + 1) * (m - k) := by
      have := Nat.choose_mul_succ_eq (m - k - 1) (k + 1)
      rw [show m - k - 1 + 1 = m - k by omega,
        show m - k - (k + 1) = m - 2 * k - 1 by omega] at this
      exact this.symm
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    calc
      2 * (m - 2 * k) * (m - 2 * k - 1) * (Nat.choose (m - k) k * 2 ^ k)
          = (Nat.choose (m - k) k * (m - 2 * k)) * (m - 2 * k - 1) * 2 ^ (k + 1) := by
              rw [hpow]; ring
      _ = (Nat.choose (m - k) (k + 1) * (m - 2 * k - 1)) * (k + 1) * 2 ^ (k + 1) := by
              rw [← hc1]; ring
      _ = (Nat.choose (m - k - 1) (k + 1) * (m - k)) * (k + 1) * 2 ^ (k + 1) := by
              rw [hc2]
      _ = (m - k) * (k + 1) * (Nat.choose (m - (k + 1)) (k + 1) * 2 ^ (k + 1)) := by
              rw [show m - (k + 1) = m - k - 1 by omega]; ring
  · omega
  · omega
  · omega

private lemma uCoeff_tail_term_le {x y r : ℕ} (hxy : y + 2 ≤ x) (hr : 2 * r ≤ y) :
    uCoeff (2 * x + y) (x + r) ≤ uCoeff (2 * x + y) (x - 1 - r) := by
  induction r with
  | zero =>
    rw [Nat.cast_zero, add_zero, sub_zero]
    have hm := uCoeff_succ_mul (m := 2 * x + y) (k := x - 1) (by omega)
    have hx1 : x - 1 + 1 = x := by omega
    rw [show ((x - 1 : ℕ) : ℤ) + 1 = (x : ℤ) by omega, hx1,
      show 2 * x + y - 2 * (x - 1) = y + 2 by omega,
      show y + 2 - 1 = y + 1 by omega,
      show 2 * x + y - (x - 1) = x + y + 1 by omega,
      show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at hm
    have hineq : 2 * (y + 2) * (y + 1) ≤ (x + y + 1) * x := by nlinarith
    have hmul : (x + y + 1) * x * uCoeff (2 * x + y) x ≤
        (x + y + 1) * x * uCoeff (2 * x + y) (x - 1) := by
      rw [← hm]
      exact Nat.mul_le_mul_right _ hineq
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))
  | succ r ih =>
    have ihr := ih (by omega)
    rw [show (x : ℤ) + (r : ℤ) = ((x + r : ℕ) : ℤ) by omega,
      show (x : ℤ) - 1 - (r : ℤ) = ((x - 1 - r : ℕ) : ℤ) by omega] at ihr
    rw [show (x : ℤ) + ((r + 1 : ℕ) : ℤ) = ((x + (r + 1) : ℕ) : ℤ) by omega,
      show (x : ℤ) - 1 - ((r + 1 : ℕ) : ℤ) = ((x - 2 - r : ℕ) : ℤ) by omega]
    have hm1 := uCoeff_succ_mul (m := 2 * x + y) (k := x + r) (by omega)
    have hm2 := uCoeff_succ_mul (m := 2 * x + y) (k := x - 2 - r) (by omega)
    rw [show ((x + r : ℕ) : ℤ) + 1 = ((x + (r + 1) : ℕ) : ℤ) by omega,
      show x + r + 1 = x + (r + 1) by omega,
      show 2 * x + y - 2 * (x + r) = y - 2 * r by omega,
      show 2 * x + y - (x + r) = x + y - r by omega] at hm1
    rw [show ((x - 2 - r : ℕ) : ℤ) + 1 = ((x - 1 - r : ℕ) : ℤ) by omega,
      show x - 2 - r + 1 = x - 1 - r by omega,
      show 2 * x + y - 2 * (x - 2 - r) = y + 2 * r + 4 by omega,
      show y + 2 * r + 4 - 1 = y + 2 * r + 3 by omega,
      show 2 * x + y - (x - 2 - r) = x + y + r + 2 by omega] at hm2
    have hfac1 : ((y : ℤ) - 2 * r) * (y + 2 * r + 4) ≤ (x - 1 - r) * (x + r + 1) := by
      nlinarith
    have hfac2 : 4 * ((y : ℤ) - 2 * r - 1) * (y + 2 * r + 3) ≤
        (x + y - r) * (x + y + r + 2) := by
      nlinarith
    have hpolyZ : 4 * ((y : ℤ) - 2 * r) * (y - 2 * r - 1) * (y + 2 * r + 4) * (y + 2 * r + 3) ≤
        (x + y - r) * (x + r + 1) * (x + y + r + 2) * (x - 1 - r) := by
      have hmul := mul_le_mul hfac1 hfac2 (by nlinarith) (by nlinarith)
      calc
        4 * ((y : ℤ) - 2 * r) * (y - 2 * r - 1) * (y + 2 * r + 4) * (y + 2 * r + 3)
            = ((y : ℤ) - 2 * r) * (y + 2 * r + 4) *
                (4 * (y - 2 * r - 1) * (y + 2 * r + 3)) := by ring
        _ ≤ ((x : ℤ) - 1 - r) * (x + r + 1) * ((x + y - r) * (x + y + r + 2)) := hmul
        _ = ((x : ℤ) + y - r) * (x + r + 1) * (x + y + r + 2) * (x - 1 - r) := by ring
    have hpoly : 4 * (y - 2 * r) * (y - 2 * r - 1) * (y + 2 * r + 4) * (y + 2 * r + 3) ≤
        (x + y - r) * (x + (r + 1)) * (x + y + r + 2) * (x - 1 - r) := by
      zify [show 2 * r ≤ y by omega, show 1 ≤ y - 2 * r by omega,
        show r ≤ x + y by omega, show 1 ≤ x by omega, show r ≤ x - 1 by omega]
      linarith
    set A := (x + y - r) * (x + (r + 1))
    set B := 2 * (y + 2 * r + 4) * (y + 2 * r + 3)
    have hAB_pos : 0 < B * A := Nat.mul_pos (by positivity) (Nat.mul_pos (by omega) (by omega))
    have hstep : B * A * uCoeff (2 * x + y) ((x + (r + 1) : ℕ) : ℤ) ≤
        B * A * uCoeff (2 * x + y) ((x - 2 - r : ℕ) : ℤ) := by
      calc
        B * A * uCoeff (2 * x + y) ((x + (r + 1) : ℕ) : ℤ)
            = B * (A * uCoeff (2 * x + y) ((x + (r + 1) : ℕ) : ℤ)) := by ring
        _ = B * (2 * (y - 2 * r) * (y - 2 * r - 1) *
              uCoeff (2 * x + y) ((x + r : ℕ) : ℤ)) := by
            rw [hm1]
        _ = (4 * (y - 2 * r) * (y - 2 * r - 1) * (y + 2 * r + 4) * (y + 2 * r + 3)) *
              uCoeff (2 * x + y) ((x + r : ℕ) : ℤ) := by ring
        _ ≤ ((x + y - r) * (x + (r + 1)) * (x + y + r + 2) * (x - 1 - r)) *
              uCoeff (2 * x + y) ((x - 1 - r : ℕ) : ℤ) :=
            Nat.mul_le_mul hpoly ihr
        _ = A * ((x + y + r + 2) * (x - 1 - r) *
              uCoeff (2 * x + y) ((x - 1 - r : ℕ) : ℤ)) := by ring
        _ = A * (B * uCoeff (2 * x + y) ((x - 2 - r : ℕ) : ℤ)) := by rw [hm2]
        _ = B * A * uCoeff (2 * x + y) ((x - 2 - r : ℕ) : ℤ) := by ring
    exact Nat.le_of_mul_le_mul_left hstep hAB_pos

/-- Tail saturation inequality: for `y + 2 ≤ x`, the upper tail `∑ j ≥ x, U(2x + y, j)` is
bounded above by the lower tail `∑ j < x, U(2x + y, j)`. -/
theorem uCoeff_tail_ineq (x y : ℕ) (hxy : y + 2 ≤ x) :
    ∑ j ∈ Finset.Ico x (2 * x + y + 1), uCoeff (2 * x + y) j ≤
      ∑ j ∈ Finset.range x, uCoeff (2 * x + y) j := by
  have hsplit : ∑ j ∈ Finset.Ico x (2 * x + y + 1), uCoeff (2 * x + y) j =
      ∑ j ∈ Finset.Ico x (x + y / 2 + 1), uCoeff (2 * x + y) j +
        ∑ j ∈ Finset.Ico (x + y / 2 + 1) (2 * x + y + 1), uCoeff (2 * x + y) j :=
    (Finset.sum_Ico_consecutive (fun j => uCoeff (2 * x + y) j)
      (by omega) (by omega)).symm
  have hzero : ∑ j ∈ Finset.Ico (x + y / 2 + 1) (2 * x + y + 1), uCoeff (2 * x + y) j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact uCoeff_of_two_mul_gt (by omega)
  rw [hsplit, hzero, add_zero, Finset.sum_Ico_eq_sum_range,
    show x + y / 2 + 1 - x = y / 2 + 1 by omega]
  have hterm : ∑ r ∈ Finset.range (y / 2 + 1), uCoeff (2 * x + y) (x + r) ≤
      ∑ r ∈ Finset.range (y / 2 + 1), uCoeff (2 * x + y) ((x - 1 - r : ℕ) : ℤ) := by
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hle := uCoeff_tail_term_le hxy (by omega : 2 * r ≤ y)
    rw [show (x : ℤ) + (r : ℤ) = ((x + r : ℕ) : ℤ) by omega,
      show (x : ℤ) - 1 - (r : ℤ) = ((x - 1 - r : ℕ) : ℤ) by omega] at hle
    exact hle
  have himg : ∑ j ∈ (Finset.range (y / 2 + 1)).image (fun r : ℕ => x - 1 - r),
      uCoeff (2 * x + y) j =
      ∑ r ∈ Finset.range (y / 2 + 1), uCoeff (2 * x + y) ((x - 1 - r : ℕ) : ℤ) := by
    rw [Finset.sum_image]
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    dsimp only at heq
    omega
  have hsub : (Finset.range (y / 2 + 1)).image (fun r : ℕ => x - 1 - r) ⊆ Finset.range x := by
    intro j hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr ⊢
    omega
  exact hterm.trans (himg ▸ Finset.sum_le_sum_of_subset hsub)

/-! ### Central Sequences `centralC`, `centralD`, `centralB`, `centralA` -/

/-- Central weighted binomial sequence `C_t = U(3t, t)`. -/
def centralC (t : ℕ) : ℕ := uCoeff (3 * t) t

/-- Definitional expansion of `centralC`. -/
theorem centralC_def (t : ℕ) : centralC t = uCoeff (3 * t) t := rfl

/-- Closed form `C_t = Nat.centralBinom t * 2 ^ t`. -/
theorem centralC_eq (t : ℕ) : centralC t = Nat.centralBinom t * 2 ^ t := by
  rw [centralC_def, uCoeff_nat]
  split_ifs with h
  · rw [Nat.centralBinom_eq_two_mul_choose]
    congr 2
    omega
  · omega

/-- Base value `centralC 0 = 1`. -/
@[simp, grind =]
theorem centralC_zero : centralC 0 = 1 := by
  simp [centralC_def]

private lemma centralC_one : centralC 1 = 4 := by
  rw [centralC_def, uCoeff_nat]
  norm_num

/-- Positivity `0 < centralC t` for all `t : ℕ`. -/
theorem centralC_pos (t : ℕ) : 0 < centralC t := by
  rw [centralC_eq]
  exact mul_pos (Nat.centralBinom_pos t) (by positivity)

/-- Central imbalance sequence `D_t = ∑ j < t, U(3t, j) - ∑ j ≥ t + 1, U(3t, j)`. -/
def centralD (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, (uCoeff (3 * t) j : ℤ) -
    ∑ j ∈ Finset.Ico (t + 1) (3 * t + 1), (uCoeff (3 * t) j : ℤ)

/-- Definitional expansion of `centralD`. -/
theorem centralD_def (t : ℕ) :
    centralD t =
      ∑ j ∈ Finset.range t, (uCoeff (3 * t) j : ℤ) -
        ∑ j ∈ Finset.Ico (t + 1) (3 * t + 1), (uCoeff (3 * t) j : ℤ) :=
  rfl

/-- Base value `centralD 0 = 0`. -/
@[simp, grind =]
theorem centralD_zero : centralD 0 = 0 := by
  simp [centralD_def]

private lemma centralD_one : centralD 1 = 1 := by
  rw [centralD_def, Finset.sum_range_one]
  have h3 : 3 * 1 = 3 := rfl
  have hico : Finset.Ico (1 + 1) (3 * 1 + 1) = Finset.Ico 2 4 := rfl
  have h0 : ∑ j ∈ Finset.Ico (2 : ℕ) 4, (uCoeff 3 j : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [uCoeff_of_two_mul_gt (by omega : (3 : ℤ) < 2 * j), Nat.cast_zero]
  rw [hico, h3, h0, sub_zero, Nat.cast_zero, uCoeff_zero, Nat.cast_one]

/-- Auxiliary central sequence `B_t = ∑ j < t, U(3t - 1, j) - ∑ j ≥ t + 1, U(3t - 1, j)`. -/
def centralB (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, (uCoeff (3 * t - 1) j : ℤ) -
    ∑ j ∈ Finset.Ico (t + 1) (3 * t), (uCoeff (3 * t - 1) j : ℤ)

/-- Definitional expansion of `centralB`. -/
theorem centralB_def (t : ℕ) :
    centralB t =
      ∑ j ∈ Finset.range t, (uCoeff (3 * t - 1) j : ℤ) -
        ∑ j ∈ Finset.Ico (t + 1) (3 * t), (uCoeff (3 * t - 1) j : ℤ) :=
  rfl

/-- Base value `centralB 0 = 0`. -/
@[simp, grind =]
theorem centralB_zero : centralB 0 = 0 := by
  simp [centralB_def]

private lemma centralB_one : centralB 1 = 1 := by
  rw [centralB_def, Finset.sum_range_one]
  have h2 : 3 * 1 - 1 = 2 := rfl
  have hico : Finset.Ico (1 + 1) (3 * 1) = Finset.Ico 2 3 := rfl
  have h0 : ∑ j ∈ Finset.Ico (2 : ℕ) 3, (uCoeff 2 j : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [uCoeff_of_two_mul_gt (by omega : (2 : ℤ) < 2 * j), Nat.cast_zero]
  rw [hico, h2, h0, sub_zero, Nat.cast_zero, uCoeff_zero, Nat.cast_one]

/-- Auxiliary even-block central sequence
`A_t = ∑ j < t - 1, U(3t - 2, j) - ∑ j ≥ t, U(3t - 2, j)`. -/
def centralA (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t - 1), (uCoeff (3 * t - 2) j : ℤ) -
    ∑ j ∈ Finset.Ico t (3 * t - 1), (uCoeff (3 * t - 2) j : ℤ)

/-- Definitional expansion of `centralA`. -/
theorem centralA_def (t : ℕ) :
    centralA t =
      ∑ j ∈ Finset.range (t - 1), (uCoeff (3 * t - 2) j : ℤ) -
        ∑ j ∈ Finset.Ico t (3 * t - 1), (uCoeff (3 * t - 2) j : ℤ) :=
  rfl

/-- Base value `centralA 0 = 0`. -/
@[simp, grind =]
theorem centralA_zero : centralA 0 = 0 := by
  simp [centralA_def]

private def uBal (m s : ℕ) : ℤ :=
  ∑ j ∈ Finset.range s, (uCoeff m j : ℤ) -
    ∑ j ∈ Finset.Ico (s + 1) (m + 1), (uCoeff m j : ℤ)

private lemma centralD_eq_uBal (t : ℕ) : centralD t = uBal (3 * t) t := rfl

private lemma centralB_eq_uBal {t : ℕ} (ht : 1 ≤ t) : centralB t = uBal (3 * t - 1) t := by
  rw [centralB_def, uBal, show 3 * t - 1 + 1 = 3 * t by omega]

private lemma centralA_eq_uBal {t : ℕ} (ht : 1 ≤ t) :
    centralA t = uBal (3 * t - 2) (t - 1) := by
  rw [centralA_def, uBal, show t - 1 + 1 = t by omega, show 3 * t - 2 + 1 = 3 * t - 1 by omega]

private lemma uBal_succ_right {m s : ℕ} (hsm : s ≤ m) :
    uBal m (s + 1) = uBal m s + uCoeff m s + uCoeff m (s + 1) := by
  rw [uBal, uBal, Finset.sum_range_succ]
  rcases eq_or_lt_of_le hsm with rfl | hlt
  · rw [Finset.Ico_self, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty,
      uCoeff_of_two_mul_gt (by omega : (s : ℤ) < 2 * ((s : ℤ) + 1)), Nat.cast_zero, add_zero]
    ring
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : s + 1 < m + 1)]
    push_cast
    ring

private lemma uBal_succ_left {m s : ℕ} (hm : 1 ≤ m) (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    uBal (m + 1) s = uBal m s + 2 * uBal (m - 1) (s - 1) := by
  rw [uBal, uBal, uBal]
  have hsum1 : ∑ j ∈ Finset.range s, (uCoeff (m + 1) j : ℤ) =
      ∑ j ∈ Finset.range s, (uCoeff m j : ℤ) +
        2 * ∑ j ∈ Finset.range (s - 1), (uCoeff (m - 1) j : ℤ) := by
    have hrec : ∀ j : ℕ, (uCoeff (m + 1) j : ℤ) =
        (uCoeff m j : ℤ) + 2 * (uCoeff (m - 1) ((j : ℤ) - 1) : ℤ) := by
      intro j
      exact_mod_cast uCoeff_recurrence m hm j
    simp_rw [hrec]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [show s = (s - 1) + 1 by omega, Finset.sum_range_succ']
    have hneg : uCoeff (m - 1) (((0 : ℕ) : ℤ) - 1) = 0 := uCoeff_of_neg (by omega)
    rw [hneg, Nat.cast_zero, add_zero, Nat.add_sub_cancel]
    have hcongr : (∑ k ∈ Finset.range (s - 1),
        (uCoeff (m - 1) (((k + 1 : ℕ) : ℤ) - 1) : ℤ)) =
        ∑ k ∈ Finset.range (s - 1), (uCoeff (m - 1) (k : ℤ) : ℤ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      omega
    rw [hcongr]
  have hsum2 : ∑ j ∈ Finset.Ico (s + 1) (m + 2), (uCoeff (m + 1) j : ℤ) =
      ∑ j ∈ Finset.Ico (s + 1) (m + 1), (uCoeff m j : ℤ) +
        2 * ∑ j ∈ Finset.Ico s m, (uCoeff (m - 1) j : ℤ) := by
    have hrec : ∀ j : ℕ, (uCoeff (m + 1) j : ℤ) =
        (uCoeff m j : ℤ) + 2 * (uCoeff (m - 1) ((j : ℤ) - 1) : ℤ) := by
      intro j
      exact_mod_cast uCoeff_recurrence m hm j
    simp_rw [hrec]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htop1 : ∑ j ∈ Finset.Ico (s + 1) (m + 2), (uCoeff m j : ℤ) =
        ∑ j ∈ Finset.Ico (s + 1) (m + 1), (uCoeff m j : ℤ) := by
      rw [Finset.sum_Ico_succ_top (by omega : s + 1 ≤ m + 1),
        uCoeff_of_two_mul_gt (by omega), Nat.cast_zero, add_zero]
    have hshift : ∑ j ∈ Finset.Ico (s + 1) (m + 2), (uCoeff (m - 1) ((j : ℤ) - 1) : ℤ) =
        ∑ j ∈ Finset.Ico s (m + 1), (uCoeff (m - 1) (j : ℤ) : ℤ) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show m + 2 - (s + 1) = m + 1 - s by omega]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      omega
    have htop2 : ∑ j ∈ Finset.Ico s (m + 1), (uCoeff (m - 1) j : ℤ) =
        ∑ j ∈ Finset.Ico s m, (uCoeff (m - 1) j : ℤ) := by
      rw [Finset.sum_Ico_succ_top (by omega : s ≤ m),
        uCoeff_of_two_mul_gt (by omega), Nat.cast_zero, add_zero]
    rw [htop1, hshift, htop2]
  have hs_sub : s - 1 + 1 = s := Nat.sub_add_cancel hs1
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [hsum1, hsum2, hs_sub, hm_sub]
  ring

/-- Relation `D_t = 2 * A_t + B_t` for `1 ≤ t`. -/
theorem centralD_eq_two_mul_centralA_add_centralB (t : ℕ) (ht : 1 ≤ t) :
    centralD t = 2 * centralA t + centralB t := by
  rw [centralD_eq_uBal, centralB_eq_uBal ht, centralA_eq_uBal ht]
  have h := uBal_succ_left (m := 3 * t - 1) (s := t) (by omega) ht (by omega)
  rw [show 3 * t - 1 + 1 = 3 * t by omega, show 3 * t - 1 - 1 = 3 * t - 2 by omega] at h
  linarith

private lemma uCoeff_step_B {k : ℕ} (hk : 1 ≤ k) :
    4 * ((uCoeff (3 * k + 1) k : ℤ) + uCoeff (3 * k + 1) (k + 1)) =
      3 * (centralC (k + 1) : ℤ) - 8 * (centralC k : ℤ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have hnat : 4 * uCoeff (3 * (m + 1) + 1) (m + 1) + 4 * uCoeff (3 * (m + 1) + 1) (m + 2) +
      8 * centralC (m + 1) = 3 * centralC (m + 2) := by
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
      show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by omega,
      uCoeff_nat, uCoeff_nat, centralC_eq, centralC_eq,
      Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
    split_ifs with h1 h2
    · rw [show 3 * (m + 1) + 1 - (m + 1) = 2 * m + 3 by omega,
        show 3 * (m + 1) + 1 - (m + 2) = 2 * m + 2 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega,
        show 2 * (m + 2) = 2 * m + 4 by omega]
      have hsym1 : Nat.choose (2 * m + 2) (m + 2) = Nat.choose (2 * m + 2) m := by
        have := Nat.choose_symm (by omega : m + 2 ≤ 2 * m + 2)
        rw [show 2 * m + 2 - (m + 2) = m by omega] at this
        exact this.symm
      have hpas1 : Nat.choose (2 * m + 3) (m + 1) =
          Nat.choose (2 * m + 2) m + Nat.choose (2 * m + 2) (m + 1) :=
        Nat.choose_succ_succ (2 * m + 2) m
      have hsym2 : Nat.choose (2 * m + 3) (m + 2) = Nat.choose (2 * m + 3) (m + 1) := by
        have := Nat.choose_symm (by omega : m + 2 ≤ 2 * m + 3)
        rw [show 2 * m + 3 - (m + 2) = m + 1 by omega] at this
        exact this.symm
      have hpas2 : Nat.choose (2 * m + 4) (m + 2) =
          Nat.choose (2 * m + 3) (m + 1) + Nat.choose (2 * m + 3) (m + 2) :=
        Nat.choose_succ_succ (2 * m + 3) (m + 1)
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      rw [hsym1, hpas2, hsym2, hpas1, hpow]
      ring
    · omega
    · omega
    · omega
  have hnatZ : 4 * (uCoeff (3 * (m + 1) + 1) ((m + 1 : ℕ) : ℤ) : ℤ) +
      4 * (uCoeff (3 * (m + 1) + 1) ((m + 2 : ℕ) : ℤ) : ℤ) +
      8 * (centralC (m + 1) : ℤ) = 3 * (centralC (m + 2) : ℤ) := by
    exact_mod_cast hnat
  have heq1 : ((m.succ : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := rfl
  have heq2 : ((m.succ : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
  rw [heq1, heq2]
  linarith

private lemma uCoeff_step_A {k : ℕ} (hk : 1 ≤ k) :
    8 * ((uCoeff (3 * k - 1) (k - 1) : ℤ) + uCoeff (3 * k - 1) k) = (centralC (k + 1) : ℤ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have hnat : 8 * (uCoeff (3 * (m + 1) - 1) m + uCoeff (3 * (m + 1) - 1) (m + 1)) =
      centralC (m + 2) := by
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
      uCoeff_nat, uCoeff_nat, centralC_eq, Nat.centralBinom_eq_two_mul_choose]
    split_ifs with h1 h2
    · rw [show 3 * (m + 1) - 1 - m = 2 * m + 2 by omega,
        show 3 * (m + 1) - 1 - (m + 1) = 2 * m + 1 by omega,
        show 2 * (m + 2) = 2 * m + 4 by omega]
      have hsym1 : Nat.choose (2 * m + 2) m = Nat.choose (2 * m + 2) (m + 2) := by
        have := Nat.choose_symm (by omega : m ≤ 2 * m + 2)
        rw [show 2 * m + 2 - m = m + 2 by omega] at this
        exact this.symm
      have hsym2 : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
        have := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
        rw [show 2 * m + 1 - m = m + 1 by omega] at this
        exact this.symm
      have hpas0 : Nat.choose (2 * m + 2) (m + 1) =
          Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      have hpas1 : Nat.choose (2 * m + 3) (m + 2) =
          Nat.choose (2 * m + 2) (m + 1) + Nat.choose (2 * m + 2) (m + 2) :=
        Nat.choose_succ_succ (2 * m + 2) (m + 1)
      have hsym3 : Nat.choose (2 * m + 3) (m + 1) = Nat.choose (2 * m + 3) (m + 2) := by
        have := Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 3)
        rw [show 2 * m + 3 - (m + 1) = m + 2 by omega] at this
        exact this.symm
      have hpas2 : Nat.choose (2 * m + 4) (m + 2) =
          Nat.choose (2 * m + 3) (m + 1) + Nat.choose (2 * m + 3) (m + 2) :=
        Nat.choose_succ_succ (2 * m + 3) (m + 1)
      have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hpow2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
      rw [hpow1, hpow2, hpas2, hsym3, hpas1, ← hsym1, hpas0, hsym2]
      ring
    · omega
    · omega
    · omega
  have hnatZ : 8 * ((uCoeff (3 * (m + 1) - 1) (m : ℤ) : ℤ) +
      (uCoeff (3 * (m + 1) - 1) ((m + 1 : ℕ) : ℤ) : ℤ)) = (centralC (m + 2) : ℤ) := by
    exact_mod_cast hnat
  have heq1 : ((m.succ : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  have heq2 : ((m.succ : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := rfl
  rw [heq1, heq2]
  exact hnatZ

private lemma centralD_and_centralB_rel (t : ℕ) (ht : 1 ≤ t) :
    centralD t + centralD (t - 1) = centralC (t - 1) ∧
      2 * centralB t + 2 * centralD t = centralC t := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, centralD_zero, add_zero, centralC_zero, Nat.cast_one]
    rw [centralD_one, centralB_one, centralC_one]
    omega
  | succ k hk ih =>
    rcases ih with ⟨_, ihB⟩
    have hDAB := centralD_eq_two_mul_centralA_add_centralB (k + 1) (by omega)
    have hB_rec : centralB (k + 1) = centralA (k + 1) +
        uCoeff (3 * k + 1) k + uCoeff (3 * k + 1) (k + 1) + 2 * centralD k := by
      rw [centralB_eq_uBal (by omega), centralA_eq_uBal (by omega), centralD_eq_uBal]
      rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
        show 3 * (k + 1) - 2 = 3 * k + 1 by omega,
        show k + 1 - 1 = k by omega]
      have h1 := uBal_succ_left (m := 3 * k + 1) (s := k + 1) (by omega) (by omega) (by omega)
      have h2 := uBal_succ_right (m := 3 * k + 1) (s := k) (by omega)
      rw [show 3 * k + 1 - 1 = 3 * k by omega, show k + 1 - 1 = k by omega] at h1
      linarith
    have hA_rec : centralA (k + 1) = centralD k + 2 * centralB k -
        2 * uCoeff (3 * k - 1) (k - 1) - 2 * uCoeff (3 * k - 1) k := by
      rw [centralA_eq_uBal (by omega), centralD_eq_uBal, centralB_eq_uBal hk]
      rw [show 3 * (k + 1) - 2 = 3 * k + 1 by omega, show k + 1 - 1 = k by omega]
      have h1 := uBal_succ_left (m := 3 * k) (s := k) (by omega) hk (by omega)
      have h2 := uBal_succ_right (m := 3 * k - 1) (s := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega,
        sub_add_cancel] at h2
      linarith
    have hsB := uCoeff_step_B hk
    have hsA := uCoeff_step_A hk
    rw [Nat.add_sub_cancel]
    constructor <;> linarith

/-- Recurrence `centralD t + centralD (t - 1) = centralC (t - 1)` for `1 ≤ t`. -/
theorem centralD_add_prev (t : ℕ) (ht : 1 ≤ t) :
    centralD t + centralD (t - 1) = centralC (t - 1) :=
  (centralD_and_centralB_rel t ht).1

/-- Identity `2 * centralB t + 2 * centralD t = centralC t` for `1 ≤ t`. -/
theorem two_mul_centralB_add_centralD (t : ℕ) (ht : 1 ≤ t) :
    2 * centralB t + 2 * centralD t = centralC t :=
  (centralD_and_centralB_rel t ht).2

/-- Alternating sum representation `D_t = ∑ j < t, (-1) ^ (t - 1 - j) * C_j` for `1 ≤ t`. -/
theorem centralD_eq_alternating_sum (t : ℕ) (ht : 1 ≤ t) :
    centralD t = ∑ j ∈ Finset.range t, (-1 : ℤ) ^ (t - 1 - j) * centralC j := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp [centralD_one]
  | succ k hk ih =>
    have hprev := centralD_add_prev (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hprev ⊢
    have hD : centralD (k + 1) = (centralC k : ℤ) - centralD k := by linarith
    rw [hD, ih, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, sub_eq_add_neg,
      add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]
    ring

private lemma two_mul_centralC_lt_succ (k : ℕ) : 2 * centralC k < centralC (k + 1) := by
  rw [centralC_eq, centralC_eq]
  have hcb := Nat.succ_mul_centralBinom_succ k
  have hmul : (k + 1) * (Nat.centralBinom (k + 1) * 2 ^ (k + 1)) =
      4 * (2 * k + 1) * (Nat.centralBinom k * 2 ^ k) := by
    calc
      (k + 1) * (Nat.centralBinom (k + 1) * 2 ^ (k + 1))
          = ((k + 1) * Nat.centralBinom (k + 1)) * 2 ^ (k + 1) := by ring
      _ = (2 * (2 * k + 1) * Nat.centralBinom k) * 2 ^ (k + 1) := by rw [hcb]
      _ = 4 * (2 * k + 1) * (Nat.centralBinom k * 2 ^ k) := by
          rw [pow_succ]; ring
  have hlt : 2 * (k + 1) < 4 * (2 * k + 1) := by omega
  have hpos : 0 < Nat.centralBinom k * 2 ^ k := mul_pos (Nat.centralBinom_pos k) (by positivity)
  have hcmp : (k + 1) * (2 * (Nat.centralBinom k * 2 ^ k)) <
      (k + 1) * (Nat.centralBinom (k + 1) * 2 ^ (k + 1)) := by
    rw [hmul]
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hcmp

/-- Strict bounds `0 < centralD t` and `2 * centralD t < centralC t` for `1 ≤ t`. -/
theorem centralD_pos_and_lt (t : ℕ) (ht : 1 ≤ t) :
    0 < centralD t ∧ 2 * centralD t < centralC t := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [centralD_one, centralC_one]
    omega
  | succ k hk ih =>
    rcases ih with ⟨hpos, hlt⟩
    have hprev := centralD_add_prev (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hprev
    have hC_lt : 2 * (centralC k : ℤ) < centralC (k + 1) := by
      exact_mod_cast two_mul_centralC_lt_succ k
    omega

/-- Real-valued strict bounds `0 < (centralD t : ℝ) < (centralC t : ℝ) / 2` for `1 ≤ t`. -/
theorem centralD_real_bounds (t : ℕ) (ht : 1 ≤ t) :
    (0 : ℝ) < centralD t ∧ (centralD t : ℝ) < (centralC t : ℝ) / 2 := by
  have h := centralD_pos_and_lt t ht
  have h1 : (0 : ℝ) < centralD t := by exact_mod_cast h.1
  have h2 : 2 * (centralD t : ℝ) < centralC t := by exact_mod_cast h.2
  exact ⟨h1, by linarith⟩

/-- Relation `(centralB t : ℝ) = (centralC t : ℝ) / 2 - centralD t` for `1 ≤ t`. -/
theorem centralB_eq (t : ℕ) (ht : 1 ≤ t) :
    (centralB t : ℝ) = (centralC t : ℝ) / 2 - centralD t := by
  have h : 2 * (centralB t : ℝ) + 2 * (centralD t : ℝ) = centralC t := by
    exact_mod_cast two_mul_centralB_add_centralD t ht
  linarith

/-- Strict bounds `0 < centralB t` and `2 * centralB t < centralC t` for `1 ≤ t`. -/
theorem centralB_pos_and_lt (t : ℕ) (ht : 1 ≤ t) :
    0 < centralB t ∧ 2 * centralB t < centralC t := by
  have hD := centralD_pos_and_lt t ht
  have hsum := two_mul_centralB_add_centralD t ht
  omega

/-- Real-valued strict bounds `0 < (centralB t : ℝ) < (centralC t : ℝ) / 2` for `1 ≤ t`. -/
theorem centralB_real_bounds (t : ℕ) (ht : 1 ≤ t) :
    (0 : ℝ) < centralB t ∧ (centralB t : ℝ) < (centralC t : ℝ) / 2 := by
  have h := centralB_pos_and_lt t ht
  have h1 : (0 : ℝ) < centralB t := by exact_mod_cast h.1
  have h2 : 2 * (centralB t : ℝ) < centralC t := by exact_mod_cast h.2
  exact ⟨h1, by linarith⟩

/-! ### Generating Function `D(z) = z / ((1 + z) * sqrt (1 - 8 * z))` -/

/-- Formal power series `∑ t ≥ 1, centralD t * X ^ t` in `ℚ⟦X⟧`. -/
noncomputable def centralDSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun t => if t = 0 then 0 else (centralD t : ℚ))

/-- Definitional expansion of `centralDSeries`. -/
theorem centralDSeries_def :
    centralDSeries = PowerSeries.mk (fun t => if t = 0 then 0 else (centralD t : ℚ)) :=
  rfl

/-- Coefficient extraction for `centralDSeries`. -/
@[simp, grind =]
theorem coeff_centralDSeries (t : ℕ) :
    PowerSeries.coeff t centralDSeries = if t = 0 then 0 else (centralD t : ℚ) :=
  PowerSeries.coeff_mk t _

private lemma coeff_centralDSeries_eq (t : ℕ) :
    PowerSeries.coeff t centralDSeries = (centralD t : ℚ) := by
  rw [coeff_centralDSeries]
  split_ifs with h
  · subst h; simp
  · rfl

private noncomputable def centralCSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun t => (centralC t : ℚ))

private lemma coeff_succ_X_mul (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [PowerSeries.coeff_X]

private lemma coeff_C_mul' (a : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C a * f) = a * PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [PowerSeries.coeff_C]

private lemma centralDSeries_mul_one_add_X :
    centralDSeries * (1 + PowerSeries.X) = PowerSeries.X * centralCSeries := by
  ext t
  cases t with
  | zero =>
    simp [PowerSeries.coeff_mul]
  | succ k =>
    rw [mul_add, mul_one, map_add, mul_comm centralDSeries PowerSeries.X, coeff_succ_X_mul,
      coeff_centralDSeries_eq, coeff_centralDSeries_eq, coeff_succ_X_mul, centralCSeries,
      PowerSeries.coeff_mk]
    have hprev : (centralD (k + 1) : ℚ) + (centralD k : ℚ) = (centralC k : ℚ) := by
      exact_mod_cast centralD_add_prev (k + 1) (by omega)
    linarith

private lemma centralCSeries_mul_posSqrt :
    centralCSeries * PowerSeries.posSqrt (1 - 8 * PowerSeries.X) = 1 := by
  have h8 : (8 : PowerSeries ℚ) = PowerSeries.C 8 := (map_ofNat PowerSeries.C 8).symm
  have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := (map_ofNat PowerSeries.C 4).symm
  have hres : PowerSeries.rescale (2 : ℚ) (1 - 4 * PowerSeries.X) = 1 - 8 * PowerSeries.X := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp only [PowerSeries.coeff_rescale, map_sub, PowerSeries.coeff_one]
      rw [h4, h8, coeff_C_mul', coeff_C_mul', PowerSeries.coeff_X]
      norm_num
    · simp only [PowerSeries.coeff_rescale, map_sub, PowerSeries.coeff_one]
      rw [h4, h8, coeff_C_mul', coeff_C_mul', PowerSeries.coeff_X]
      simp
  have hsqrt : PowerSeries.posSqrt (1 - 8 * PowerSeries.X : PowerSeries ℚ) =
      PowerSeries.rescale (2 : ℚ) (PowerSeries.posSqrt (1 - 4 * PowerSeries.X)) := by
    rw [← hres, PowerSeries.rescale_posSqrt]
  have hmul_eq : (1 - 8 * PowerSeries.X) * centralCSeries =
      PowerSeries.posSqrt (1 - 8 * PowerSeries.X) := by
    rw [hsqrt]
    ext n
    cases n with
    | zero =>
      simp [centralCSeries, PowerSeries.coeff_rescale]
    | succ k =>
      rw [sub_mul, one_mul, map_sub, centralCSeries, PowerSeries.coeff_mk, h8, mul_assoc,
        coeff_C_mul', coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_rescale, PowerSeries.coeff_succ_posSqrt_one_sub_four_mul_X]
      have hcb1 : ((k + 1 : ℕ) : ℚ) * (centralC (k + 1) : ℚ) =
          4 * (2 * (k : ℚ) + 1) * (centralC k : ℚ) := by
        have hnat := Nat.succ_mul_centralBinom_succ k
        have hnat' : (k + 1) * centralC (k + 1) = 4 * (2 * k + 1) * centralC k := by
          rw [centralC_eq, centralC_eq]
          calc
            (k + 1) * (Nat.centralBinom (k + 1) * 2 ^ (k + 1))
                = ((k + 1) * Nat.centralBinom (k + 1)) * 2 ^ (k + 1) := by ring
            _ = (2 * (2 * k + 1) * Nat.centralBinom k) * 2 ^ (k + 1) := by rw [hnat]
            _ = 4 * (2 * k + 1) * (Nat.centralBinom k * 2 ^ k) := by rw [pow_succ]; ring
        exact_mod_cast hnat'
      have hcb2 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (Nat.centralBinom k : ℚ) := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom k
      have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      apply mul_left_cancel₀ hk_ne
      calc
        ((k + 1 : ℕ) : ℚ) * ((centralC (k + 1) : ℚ) - 8 * (centralC k : ℚ))
            = ((k + 1 : ℕ) : ℚ) * (centralC (k + 1) : ℚ) -
                8 * ((k + 1 : ℕ) : ℚ) * (centralC k : ℚ) := by ring
        _ = 4 * (2 * (k : ℚ) + 1) * (centralC k : ℚ) -
                8 * ((k : ℚ) + 1) * (centralC k : ℚ) := by rw [hcb1]; push_cast; ring
        _ = -4 * (centralC k : ℚ) := by ring
        _ = -4 * ((Nat.centralBinom k : ℚ) * 2 ^ k) := by
            rw [centralC_eq]; push_cast; ring
        _ = -4 * (((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) * 2 ^ k) := by rw [hcb2]
        _ = ((k + 1 : ℕ) : ℚ) * (2 ^ (k + 1) * (-2 * (catalan k : ℚ))) := by
            rw [pow_succ]; ring
  set S := PowerSeries.posSqrt (1 - 8 * PowerSeries.X : PowerSeries ℚ)
  have hS_sq : S ^ 2 = 1 - 8 * PowerSeries.X :=
    PowerSeries.posSqrt_sq (by simp)
  have hS_mul : S * (S * centralCSeries) = S * 1 := by
    calc
      S * (S * centralCSeries) = S ^ 2 * centralCSeries := by ring
      _ = (1 - 8 * PowerSeries.X) * centralCSeries := by rw [hS_sq]
      _ = S := hmul_eq
      _ = S * 1 := (mul_one S).symm
  have hunit : IsUnit S := PowerSeries.isUnit_posSqrt _
  rw [mul_comm]
  exact hunit.mul_left_cancel hS_mul

/-- Formal power series identity
`centralDSeries * (1 + X) * posSqrt (1 - 8 * X) = X` in `ℚ⟦X⟧`. -/
theorem centralDSeries_mul_eq :
    centralDSeries * (1 + PowerSeries.X) * PowerSeries.posSqrt (1 - 8 * PowerSeries.X) =
      PowerSeries.X := by
  rw [centralDSeries_mul_one_add_X, mul_assoc, centralCSeries_mul_posSqrt, mul_one]

/-- Explicit rational-square-root formula for `centralDSeries` in `ℚ⟦X⟧`. -/
theorem centralDSeries_eq :
    centralDSeries =
      PowerSeries.X *
        Ring.inverse ((1 + PowerSeries.X) * PowerSeries.posSqrt (1 - 8 * PowerSeries.X)) := by
  set U : PowerSeries ℚ := (1 + PowerSeries.X) * PowerSeries.posSqrt (1 - 8 * PowerSeries.X)
  have hU_unit : IsUnit U :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U])
  have hmul : centralDSeries * U = PowerSeries.X := by
    simpa [U, mul_assoc] using centralDSeries_mul_eq
  calc
    centralDSeries = centralDSeries * (U * Ring.inverse U) := by
        rw [Ring.mul_inverse_cancel U hU_unit, mul_one]
    _ = (centralDSeries * U) * Ring.inverse U := (mul_assoc _ _ _).symm
    _ = PowerSeries.X * Ring.inverse U := by rw [hmul]

private lemma ringChoose_half_sub_one (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + n - 1) n = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  rw [← Ring.multichoose_eq (1 / 2 : ℝ) n]
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have hpoch := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) (k + 1)
    have hpoch_k := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) k
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, ← hpoch_k] at hpoch
    have hlin : Polynomial.smeval (Polynomial.X + (k : Polynomial ℕ)) (1 / 2 : ℝ) =
        1 / 2 + k := by
      rw [Polynomial.smeval_add, Polynomial.smeval_X, ← Polynomial.C_eq_natCast,
        Polynomial.smeval_C, npow_one, npow_zero, nsmul_eq_mul, mul_one]
      norm_cast
    rw [hlin, Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul] at hpoch
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfact_ne : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hstep : ((k : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) (k + 1) =
        Ring.multichoose (1 / 2 : ℝ) k * (1 / 2 + k) := by
      apply mul_left_cancel₀ hfact_ne
      push_cast at hpoch
      calc
        ((Nat.factorial k : ℕ) : ℝ) * (((k : ℝ) + 1) * Ring.multichoose (1 / 2 : ℝ) (k + 1))
            = ((k : ℝ) + 1) * ((Nat.factorial k : ℕ) : ℝ) *
                Ring.multichoose (1 / 2 : ℝ) (k + 1) := by ring
        _ = ((Nat.factorial k : ℕ) : ℝ) * Ring.multichoose (1 / 2 : ℝ) k * (1 / 2 + k) := hpoch
        _ = ((Nat.factorial k : ℕ) : ℝ) * (Ring.multichoose (1 / 2 : ℝ) k * (1 / 2 + k)) := by ring
    have hcb : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    apply mul_left_cancel₀ hk_ne
    push_cast
    rw [hstep, ih, ← mul_div_assoc, hcb, pow_succ]
    ring

private lemma centralC_hasSum (z : ℝ) (hz : |z| < 1 / 8) :
    HasSum (fun t : ℕ => (centralC t : ℝ) * z ^ t) (1 / Real.sqrt (1 - 8 * z)) := by
  have hball : 8 * z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith)
  have hseries := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hball
  rw [zero_add, ← Real.sqrt_eq_rpow] at hseries
  refine hseries.congr_fun fun t => ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, ringChoose_half_sub_one, centralC_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [mul_pow, show (8 : ℝ) ^ t = 4 ^ t * 2 ^ t by rw [← mul_pow]; norm_num]
  field_simp

/-- Convergent generating function identity for `centralD` on `|z| < 1 / 8`. -/
theorem centralD_hasSum (z : ℝ) (hz : |z| < 1 / 8) :
    HasSum (fun t : ℕ => (centralD (t + 1) : ℝ) * z ^ (t + 1))
      (z / ((1 + z) * Real.sqrt (1 - 8 * z))) := by
  have hC_abs : Summable (fun t : ℕ => (centralC t : ℝ) * |z| ^ t) :=
    (centralC_hasSum |z| (by simpa [abs_abs] using hz)).summable
  have hD_sum : Summable (fun t : ℕ => (centralD t : ℝ) * z ^ t) := by
    refine Summable.of_norm_bounded hC_abs fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    rcases t with _ | k
    · simp
    · have hbd := centralD_real_bounds (k + 1) (by omega)
      have hle : |(centralD (k + 1) : ℝ)| ≤ (centralC (k + 1) : ℝ) := by
        rw [abs_of_pos hbd.1]
        linarith
      exact mul_le_mul_of_nonneg_right hle (by positivity)
  obtain ⟨S, hS⟩ := hD_sum
  have hS_succ : HasSum (fun t : ℕ => (centralD (t + 1) : ℝ) * z ^ (t + 1)) S := by
    have h := (hasSum_nat_add_iff' 1).mpr hS
    simpa using h
  have hS_mul : HasSum (fun t : ℕ => (centralD t : ℝ) * z ^ (t + 1)) (z * S) := by
    have hmul := hS.mul_left z
    refine hmul.congr_fun fun t => ?_
    ring
  have hadd : HasSum (fun t : ℕ => (centralC t : ℝ) * z ^ (t + 1)) (S + z * S) := by
    have h := hS_succ.add hS_mul
    refine h.congr_fun fun t => ?_
    have hprev : (centralD (t + 1) : ℝ) + (centralD t : ℝ) = (centralC t : ℝ) := by
      exact_mod_cast centralD_add_prev (t + 1) (by omega)
    calc
      (centralC t : ℝ) * z ^ (t + 1)
          = ((centralD (t + 1) : ℝ) + (centralD t : ℝ)) * z ^ (t + 1) := by rw [hprev]
      _ = (centralD (t + 1) : ℝ) * z ^ (t + 1) + (centralD t : ℝ) * z ^ (t + 1) := by ring
  have hC_mul : HasSum (fun t : ℕ => (centralC t : ℝ) * z ^ (t + 1))
      (z * (1 / Real.sqrt (1 - 8 * z))) := by
    have h := (centralC_hasSum z hz).mul_left z
    refine h.congr_fun fun t => ?_
    ring
  have huniq : S + z * S = z * (1 / Real.sqrt (1 - 8 * z)) :=
    hadd.unique hC_mul
  have h1z : 1 + z ≠ 0 := by
    linarith [(abs_lt.mp hz).1]
  have hS_eq : S = z / ((1 + z) * Real.sqrt (1 - 8 * z)) := by
    have h1 : (1 + z) * S = z / Real.sqrt (1 - 8 * z) := by
      linear_combination huniq
    rw [mul_comm (1 + z) (Real.sqrt (1 - 8 * z)), ← div_div, eq_div_iff h1z, mul_comm]
    exact h1
  rwa [hS_eq] at hS_succ

/-! ### Asymptotic Helpers for Corollary 2 -/

/-- Normalized central binomial probability `q_t = Nat.centralBinom t * 4 ^ (-t)`. -/
noncomputable def centralBinomProb (t : ℕ) : ℝ :=
  (Nat.centralBinom t : ℝ) * (4 : ℝ) ^ (-(t : ℤ))

/-- Definitional expansion of `centralBinomProb`. -/
theorem centralBinomProb_def (t : ℕ) :
    centralBinomProb t = (Nat.centralBinom t : ℝ) * (4 : ℝ) ^ (-(t : ℤ)) :=
  rfl

/-- Base value `centralBinomProb 0 = 1`. -/
@[simp, grind =]
theorem centralBinomProb_zero : centralBinomProb 0 = 1 := by
  simp [centralBinomProb_def]

private lemma centralBinomProb_eq_factorial_div (t : ℕ) :
    centralBinomProb t = (Nat.factorial (2 * t) : ℝ) / ((Nat.factorial t : ℝ) ^ 2 * 4 ^ t) := by
  rw [centralBinomProb_def, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have hdvd : Nat.factorial t * Nat.factorial t ∣ Nat.factorial (2 * t) := by
    simpa [two_mul] using Nat.factorial_mul_factorial_dvd_factorial_add t t
  have hcb : Nat.centralBinom t * (Nat.factorial t * Nat.factorial t) = Nat.factorial (2 * t) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega),
      show 2 * t - t = t by omega]
    exact Nat.div_mul_cancel hdvd
  have hcbR : (Nat.centralBinom t : ℝ) * (Nat.factorial t : ℝ) ^ 2 =
      (Nat.factorial (2 * t) : ℝ) := by
    have : (Nat.centralBinom t : ℝ) * ((Nat.factorial t : ℝ) * (Nat.factorial t : ℝ)) =
        (Nat.factorial (2 * t) : ℝ) := by
      exact_mod_cast hcb
    rwa [← sq] at this
  rw [← hcbR]
  field_simp

/-- Stirling asymptotic equivalence `centralBinomProb t ~ 1 / sqrt (pi * t)` as `t → ∞`. -/
theorem centralBinomProb_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop centralBinomProb
      (fun t : ℕ => 1 / Real.sqrt (Real.pi * t)) := by
  have hst := Stirling.factorial_isEquivalent_stirling
  have h2 : Asymptotics.IsEquivalent Filter.atTop
      (fun t : ℕ => (Nat.factorial (2 * t) : ℝ))
      (fun t : ℕ => Real.sqrt (2 * ((2 * t : ℕ) : ℝ) * Real.pi) *
        (((2 * t : ℕ) : ℝ) / Real.exp 1) ^ (2 * t)) :=
    hst.comp_tendsto (Filter.tendsto_id.const_mul_atTop' (by norm_num))
  have h1sq : Asymptotics.IsEquivalent Filter.atTop
      (fun t : ℕ => (Nat.factorial t : ℝ) ^ 2)
      (fun t : ℕ => (Real.sqrt (2 * (t : ℝ) * Real.pi) * ((t : ℝ) / Real.exp 1) ^ t) ^ 2) :=
    hst.pow 2
  have h4 : Asymptotics.IsEquivalent Filter.atTop
      (fun t : ℕ => (4 : ℝ) ^ t) (fun t : ℕ => (4 : ℝ) ^ t) :=
    Asymptotics.IsEquivalent.refl
  have hdiv := h2.div (h1sq.mul h4)
  refine (hdiv.congr_left ?_).congr_right ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    exact (centralBinomProb_eq_factorial_div t).symm
  · refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt2 : Real.sqrt (2 * ((2 * t : ℕ) : ℝ) * Real.pi) =
        2 * Real.sqrt (Real.pi * t) := by
      push_cast
      rw [show (2 : ℝ) * (2 * t) * Real.pi = 2 ^ 2 * (Real.pi * t) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsqrt1 : (Real.sqrt (2 * (t : ℝ) * Real.pi)) ^ 2 = 2 * (Real.pi * t) := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hpow2 : (((2 * t : ℕ) : ℝ) / Real.exp 1) ^ (2 * t) =
        4 ^ t * (((t : ℝ) / Real.exp 1) ^ t) ^ 2 := by
      push_cast
      rw [mul_div_assoc, mul_pow, show (2 : ℝ) ^ (2 * t) = (2 ^ 2) ^ t by rw [pow_mul],
        show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul, mul_comm 2 t, pow_mul]
    simp only [Pi.div_apply, Pi.mul_apply]
    rw [hsqrt2, mul_pow, hsqrt1, hpow2]
    have hne1 : Real.sqrt (Real.pi * t) ≠ 0 := by positivity
    have hne2 : ((t : ℝ) / Real.exp 1) ^ t ≠ 0 := by positivity
    have hne3 : (4 : ℝ) ^ t ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity)]

/-- Limit `sqrt (pi * t) * centralBinomProb t → 1` as `t → ∞`. -/
theorem tendsto_sqrt_pi_mul_centralBinomProb :
    Filter.Tendsto (fun t : ℕ => Real.sqrt (Real.pi * t) * centralBinomProb t)
      Filter.atTop (nhds 1) := by
  have heq := centralBinomProb_isEquivalent
  have hnz : ∀ᶠ t : ℕ in Filter.atTop, (1 / Real.sqrt (Real.pi * t) : ℝ) ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  have htend := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heq
  refine htend.congr fun t => ?_
  dsimp only [Pi.div_apply]
  rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]

private lemma centralC_div_succ (t : ℕ) :
    (centralC t : ℝ) / (centralC (t + 1) : ℝ) = ((t : ℝ) + 1) / (4 * (2 * (t : ℝ) + 1)) := by
  have hnat : (t + 1) * centralC (t + 1) = 4 * (2 * t + 1) * centralC t := by
    rw [centralC_eq, centralC_eq]
    have hcb := Nat.succ_mul_centralBinom_succ t
    calc
      (t + 1) * (Nat.centralBinom (t + 1) * 2 ^ (t + 1))
          = ((t + 1) * Nat.centralBinom (t + 1)) * 2 ^ (t + 1) := by ring
      _ = (2 * (2 * t + 1) * Nat.centralBinom t) * 2 ^ (t + 1) := by rw [hcb]
      _ = 4 * (2 * t + 1) * (Nat.centralBinom t * 2 ^ t) := by rw [pow_succ]; ring
  have hR : ((t : ℝ) + 1) * (centralC (t + 1) : ℝ) =
      4 * (2 * (t : ℝ) + 1) * (centralC t : ℝ) := by
    exact_mod_cast hnat
  have hC_pos : (0 : ℝ) < centralC (t + 1) := Nat.cast_pos.mpr (centralC_pos (t + 1))
  have hden_pos : (0 : ℝ) < 4 * (2 * (t : ℝ) + 1) := by positivity
  rw [div_eq_div_iff hC_pos.ne' hden_pos.ne']
  linarith

private lemma tendsto_centralC_div_succ :
    Filter.Tendsto (fun t : ℕ => (centralC t : ℝ) / (centralC (t + 1) : ℝ))
      Filter.atTop (nhds (1 / 8)) := by
  have hinv : Filter.Tendsto (fun t : ℕ => (1 : ℝ) / t) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hnum : Filter.Tendsto (fun t : ℕ => 1 + (1 : ℝ) / t) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hinv
  have hden : Filter.Tendsto (fun t : ℕ => 4 * (2 + (1 : ℝ) / t))
      Filter.atTop (nhds (4 * (2 + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)
  have hdiv : Filter.Tendsto (fun t : ℕ => (1 + (1 : ℝ) / t) / (4 * (2 + (1 : ℝ) / t)))
      Filter.atTop (nhds (1 / 8)) := by
    have h := hnum.div hden (by norm_num)
    have hlim : (1 + 0 : ℝ) / (4 * (2 + 0)) = 1 / 8 := by norm_num
    rwa [hlim] at h
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
  dsimp only
  rw [centralC_div_succ]
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Limit `centralD t / centralC t → 1 / 9` as `t → ∞`. -/
theorem tendsto_centralD_div_centralC :
    Filter.Tendsto (fun t : ℕ => (centralD t : ℝ) / (centralC t : ℝ))
      Filter.atTop (nhds (1 / 9)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim := Metric.tendsto_atTop.mp tendsto_centralC_div_succ (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := hlim
  set e : ℕ → ℝ := fun t => |(centralD t : ℝ) / (centralC t : ℝ) - 1 / 9|
  have hstep : ∀ t, N ≤ t → e (t + 1) ≤ (1 / 4 : ℝ) * e t + ε / 4 := by
    intro t ht
    have hprev : (centralD (t + 1) : ℝ) = (centralC t : ℝ) - (centralD t : ℝ) := by
      have h := centralD_add_prev (t + 1) (by omega)
      rw [Nat.add_sub_cancel] at h
      have hR : (centralD (t + 1) : ℝ) + (centralD t : ℝ) = (centralC t : ℝ) := by
        exact_mod_cast h
      linarith
    set r : ℝ := (centralC t : ℝ) / (centralC (t + 1) : ℝ)
    have hr_val : r = ((t : ℝ) + 1) / (4 * (2 * (t : ℝ) + 1)) := centralC_div_succ t
    have hr_nonneg : 0 ≤ r := by rw [hr_val]; positivity
    have hr_le : r ≤ 1 / 4 := by
      rw [hr_val, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hC1_pos : (0 : ℝ) < centralC (t + 1) := Nat.cast_pos.mpr (centralC_pos (t + 1))
    have hC0_pos : (0 : ℝ) < centralC t := Nat.cast_pos.mpr (centralC_pos t)
    have hrec : (centralD (t + 1) : ℝ) / (centralC (t + 1) : ℝ) - 1 / 9 =
        -r * ((centralD t : ℝ) / (centralC t : ℝ) - 1 / 9) + (8 / 9) * (r - 1 / 8) := by
      rw [hprev]
      simp only [r]
      field_simp
      ring
    have hr_dist : |r - 1 / 8| < ε / 4 := by
      simpa [Real.dist_eq, r] using hN t ht
    have hterm1 : r * e t ≤ (1 / 4 : ℝ) * e t :=
      mul_le_mul_of_nonneg_right hr_le (abs_nonneg _)
    have hterm2 : (8 / 9 : ℝ) * |r - 1 / 8| ≤ ε / 4 := by
      have h1 : (8 / 9 : ℝ) * |r - 1 / 8| ≤ 1 * |r - 1 / 8| :=
        mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      linarith
    calc
      e (t + 1) = |-r * ((centralD t : ℝ) / (centralC t : ℝ) - 1 / 9) + (8 / 9) * (r - 1 / 8)| :=
        by rw [← hrec]
      _ ≤ |-r * ((centralD t : ℝ) / (centralC t : ℝ) - 1 / 9)| + |(8 / 9 : ℝ) * (r - 1 / 8)| :=
        abs_add_le _ _
      _ = r * e t + (8 / 9 : ℝ) * |r - 1 / 8| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hr_nonneg, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 8 / 9)]
      _ ≤ (1 / 4 : ℝ) * e t + ε / 4 := add_le_add hterm1 hterm2
  have hind : ∀ k : ℕ, e (N + k) ≤ (1 / 2 : ℝ) ^ k * e N + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      rw [← add_assoc]
      have hs := hstep (N + k) (by omega)
      have he_nonneg : 0 ≤ e N := abs_nonneg _
      have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      calc
        e (N + k + 1) ≤ (1 / 4 : ℝ) * e (N + k) + ε / 4 := hs
        _ ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k * e N + ε / 2) + ε / 4 := by gcongr
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * e N + (3 / 8 : ℝ) * ε := by ring
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) * e N + ε / 2 := by
          rw [pow_succ']
          nlinarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 2 : ℝ) ^ K * e N < ε / 2 := by
    have htend : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * e N)
        Filter.atTop (nhds (0 * e N)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (e N)
    rw [zero_mul] at htend
    exact (htend.eventually (gt_mem_nhds (by positivity))).exists
  refine ⟨N + K, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = N + k := ⟨t - N, by omega⟩
  have hkK : K ≤ k := by omega
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK
  have heN_nonneg : 0 ≤ e N := abs_nonneg _
  rw [Real.dist_eq]
  calc
    e (N + k) ≤ (1 / 2 : ℝ) ^ k * e N + ε / 2 := hind k
    _ ≤ (1 / 2 : ℝ) ^ K * e N + ε / 2 := by gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end Papers.arxiv_2605_03552
