module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. E. Farrell, "Wallis-type products
   with polynomial exponents and the Dirichlet beta function at negative integers",
   arXiv:2608.29741, https://arxiv.org/abs/2608.29741. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29741.Defs
public import PaperLib.NumberTheory.LSeries.BetaNegativeValues
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Eulerian Weight Toolkit, Dirichlet Beta Values, and Quarter-Integer Expansions

This module establishes the combinatorial and analytic preliminaries for Part II of Farrell's
paper:

* `sum_eulerianT`: row total $\sum_{k=0}^n T(n, k) = 4^n n!$.
* `eulerianT_moment_eq_zero`, `eulerianT_poly_moment_eq_zero`, `eulerianT_low_power_sum`:
  vanishing of $T$-weighted slot moments through order $n$ and equality of low power sums.
* `beta_neg_nat`, `beta_neg_nat_hurwitz`, `eulerNumber_two_mul_ne_zero`: special values of the
  Dirichlet beta function at negative integers and nonvanishing of even Euler numbers.
* `eulerianT_top_power_defect`: the full $(n + 1)$-st slot moment defect identity
  $\sum_{k=0}^n T(n, k)\bigl((4k + 3)^{n+1} - (4(n - k) + 1)^{n+1}\bigr) = 4^{n+1}(n + 1)!
  \beta(-n)$, proved via a bivariate formal power series identity in $(\mathbb{Q}\llbracket T
  \rrbracket)\llbracket U \rrbracket$.
* `eulerianT_top_power_odd`, `eulerianT_top_power_shift`: odd-$n$ top power vanishing and
  level-$(n + 1)$ shifted power-sum matching.
* `multGamma_quarter_expansion`, `feRem_closed_form`, `rational_tail_cancellation`,
  `feCoeff_closed_form`, `finiteTemplate_eq_expansionCoeff`, `expansionCoeff_one_eq_binomial`,
  `expansionCoeff_three_eq_binomial`: quarter-integer multiple-gamma expansion, rational tail
  cancellation, closed forms for the functional-equation coefficients, and binomial forms of
  $E_{\ell, b}(n)$.
-/

public section

namespace Papers.arxiv_2608_29741

open scoped BigOperators

/-! ### Row total and moment vanishing -/

private lemma sum_eulerianT_succ_mul {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.range (n + 2), (eulerianT (n + 1) k : R) * f k =
      ∑ j ∈ Finset.range (n + 1), (eulerianT n j : R) *
        ((4 * ((n : R) - (j : R)) + 1) * f (j + 1) + (4 * (j : R) + 3) * f j) := by
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), (eulerianT (n + 1) (k + 1) : R) * f (k + 1) =
        (∑ j ∈ Finset.range (n + 1),
          (eulerianT n j : R) * ((4 * ((n : R) - (j : R)) + 1) * f (j + 1))) +
        ∑ j ∈ Finset.range (n + 1),
          (eulerianT n (j + 1) : R) * ((4 * (j : R) + 7) * f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrec := congrArg (Int.cast (R := R)) (eulerianT_succ_succ_intCast n j)
    push_cast at hrec; rw [hrec]; ring
  have hshift :
      (eulerianT (n + 1) 0 : R) * f 0 + ∑ j ∈ Finset.range (n + 1),
          (eulerianT n (j + 1) : R) * ((4 * (j : R) + 7) * f (j + 1)) =
        ∑ j ∈ Finset.range (n + 1), (eulerianT n j : R) * ((4 * (j : R) + 3) * f j) := by
    rw [eulerianT_succ_zero, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_range_succ,
      eulerianT_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, add_zero,
      show ∑ j ∈ Finset.range (n + 1), (eulerianT n j : R) * ((4 * (j : R) + 3) * f j) =
        (eulerianT n 0 : R) * (3 * f 0) + ∑ j ∈ Finset.range n,
          (eulerianT n (j + 1) : R) * ((4 * ((j + 1 : ℕ) : R) + 3) * f (j + 1)) by
        rw [Finset.sum_range_succ']; simp [add_comm]]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [hsplit, show ∀ a b c : R, (a + b) + c = a + (c + b) by intros; ring, hshift,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Row total identity: $\sum_{k=0}^n T(n, k) = 4^n n!$. -/
theorem sum_eulerianT (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), eulerianT n k = 4 ^ n * n.factorial := by
  rw [← Nat.cast_inj (R := ℤ)]; push_cast
  induction n with
  | zero => simp
  | succ n ih =>
    have h := sum_eulerianT_succ_mul (R := ℤ) n (fun _ ↦ 1)
    simp only [mul_one] at h
    have hrow :
        ∑ j ∈ Finset.range (n + 1),
          (eulerianT n j : ℤ) * (4 * ((n : ℤ) - (j : ℤ)) + 1 + (4 * (j : ℤ) + 3)) =
        (4 * ((n : ℤ) + 1)) * ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℤ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h, hrow, ih, Nat.factorial_succ]; push_cast; ring

private lemma moment_step_identity (a b : ℤ) (m : ℕ) :
    (b * (a + 4) ^ m + a * a ^ m) - (b * b ^ m + a * (b + 4) ^ m) =
      (a + b) * ∑ q ∈ Finset.range (m + 1), (Nat.choose m q : ℤ) * 4 ^ (m - q) * (a ^ q - b ^ q) -
        ∑ q ∈ Finset.range m,
          (Nat.choose m q : ℤ) * 4 ^ (m - q) * (a ^ (q + 1) - b ^ (q + 1)) := by
  have hpa : (a + 4) ^ m =
      ∑ q ∈ Finset.range (m + 1), (Nat.choose m q : ℤ) * a ^ q * 4 ^ (m - q) := by
    rw [add_pow]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hpb : (b + 4) ^ m =
      ∑ q ∈ Finset.range (m + 1), (Nat.choose m q : ℤ) * b ^ q * 4 ^ (m - q) := by
    rw [add_pow]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpa, hpb, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have htop :
      ∑ q ∈ Finset.range (m + 1),
          (Nat.choose m q : ℤ) * 4 ^ (m - q) * (a ^ (q + 1) - b ^ (q + 1)) =
        (∑ q ∈ Finset.range m, (Nat.choose m q : ℤ) * 4 ^ (m - q) * (a ^ (q + 1) - b ^ (q + 1))) +
          (a ^ (m + 1) - b ^ (m + 1)) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero]; simp
  have hdiff :
      ∑ q ∈ Finset.range (m + 1), (b * ((Nat.choose m q : ℤ) * a ^ q * 4 ^ (m - q)) -
          a * ((Nat.choose m q : ℤ) * b ^ q * 4 ^ (m - q))) =
      (∑ q ∈ Finset.range (m + 1),
          (a + b) * ((Nat.choose m q : ℤ) * 4 ^ (m - q) * (a ^ q - b ^ q))) -
        ∑ q ∈ Finset.range (m + 1),
          (Nat.choose m q : ℤ) * 4 ^ (m - q) * (a ^ (q + 1) - b ^ (q + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_succ, pow_succ]; ring
  rw [show (∑ i ∈ Finset.range (m + 1), b * (↑(m.choose i) * a ^ i * 4 ^ (m - i)) + a * a ^ m) -
      (b * b ^ m + ∑ i ∈ Finset.range (m + 1), a * (↑(m.choose i) * b ^ i * 4 ^ (m - i))) =
      (∑ q ∈ Finset.range (m + 1), (b * ((Nat.choose m q : ℤ) * a ^ q * 4 ^ (m - q)) -
        a * ((Nat.choose m q : ℤ) * b ^ q * 4 ^ (m - q)))) + (a * a ^ m - b * b ^ m) by
    rw [Finset.sum_sub_distrib]; ring, hdiff, htop, ← pow_succ' a m, ← pow_succ' b m]
  ring

/-- Integer-slot moment vanishing through order `n`: for `m ≤ n`,
$\sum_{k=0}^n T(n, k)\bigl((4k + 3)^m - (4(n - k) + 1)^m\bigr) = 0$. -/
theorem eulerianT_int_moment_eq_zero :
    ∀ {n m : ℕ}, m ≤ n →
      ∑ k ∈ Finset.range (n + 1),
        (eulerianT n k : ℤ) * ((4 * (k : ℤ) + 3) ^ m - (4 * ((n - k : ℕ) : ℤ) + 1) ^ m) = 0
  | 0, 0, _ => by simp
  | n + 1, m, hm => by
    let D (N r : ℕ) : ℤ := ∑ k ∈ Finset.range (N + 1),
      (eulerianT N k : ℤ) * ((4 * (k : ℤ) + 3) ^ r - (4 * ((N : ℤ) - (k : ℤ)) + 1) ^ r)
    have hD_eq (N r : ℕ) :
        ∑ k ∈ Finset.range (N + 1),
          (eulerianT N k : ℤ) * ((4 * (k : ℤ) + 3) ^ r - (4 * ((N - k : ℕ) : ℤ) + 1) ^ r) =
          D N r :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hD_eq]
    have hDsplit :
        D (n + 1) m =
          (∑ k ∈ Finset.range (n + 2), (eulerianT (n + 1) k : ℤ) * (4 * (k : ℤ) + 3) ^ m) -
            ∑ k ∈ Finset.range (n + 2),
              (eulerianT (n + 1) k : ℤ) * (4 * (((n + 1 : ℕ) : ℤ) - (k : ℤ)) + 1) ^ m := by
      dsimp only [D]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ mul_sub ..
    rw [hDsplit, sum_eulerianT_succ_mul (R := ℤ) n (fun k ↦ (4 * (k : ℤ) + 3) ^ m),
      sum_eulerianT_succ_mul (R := ℤ) n (fun k ↦ (4 * (((n + 1 : ℕ) : ℤ) - (k : ℤ)) + 1) ^ m),
      ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((eulerianT n j : ℤ) *
            ((4 * ((n : ℤ) - (j : ℤ)) + 1) * (4 * ((j + 1 : ℕ) : ℤ) + 3) ^ m +
              (4 * (j : ℤ) + 3) * (4 * (j : ℤ) + 3) ^ m) -
          (eulerianT n j : ℤ) *
            ((4 * ((n : ℤ) - (j : ℤ)) + 1) *
                (4 * (((n + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) + 1) ^ m +
              (4 * (j : ℤ) + 3) * (4 * (((n + 1 : ℕ) : ℤ) - (j : ℤ)) + 1) ^ m)) =
        ∑ q ∈ Finset.range (m + 1), (4 * (n : ℤ) + 4) * ((Nat.choose m q : ℤ) * 4 ^ (m - q) *
            ((eulerianT n j : ℤ) *
              ((4 * (j : ℤ) + 3) ^ q - (4 * ((n : ℤ) - (j : ℤ)) + 1) ^ q))) -
        ∑ q ∈ Finset.range m, (Nat.choose m q : ℤ) * 4 ^ (m - q) *
            ((eulerianT n j : ℤ) *
              ((4 * (j : ℤ) + 3) ^ (q + 1) - (4 * ((n : ℤ) - (j : ℤ)) + 1) ^ (q + 1))) := by
      intro j _
      have hm_id := moment_step_identity (4 * (j : ℤ) + 3) (4 * ((n : ℤ) - (j : ℤ)) + 1) m
      rw [show (4 * (j : ℤ) + 3) + (4 * ((n : ℤ) - (j : ℤ)) + 1) = 4 * (n : ℤ) + 4 by ring]
        at hm_id
      rw [show 4 * ((j + 1 : ℕ) : ℤ) + 3 = (4 * (j : ℤ) + 3) + 4 by push_cast; ring,
        show 4 * (((n + 1 : ℕ) : ℤ) - (j : ℤ)) + 1 = (4 * ((n : ℤ) - (j : ℤ)) + 1) + 4 by
          push_cast; ring,
        show 4 * (((n + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) + 1 =
          4 * ((n : ℤ) - (j : ℤ)) + 1 by push_cast; ring,
        ← mul_sub, hm_id, mul_sub]
      simp_rw [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hsplit :
        ∑ j ∈ Finset.range (n + 1),
          ((eulerianT n j : ℤ) *
              ((4 * ((n : ℤ) - (j : ℤ)) + 1) * (4 * ((j + 1 : ℕ) : ℤ) + 3) ^ m +
                (4 * (j : ℤ) + 3) * (4 * (j : ℤ) + 3) ^ m) -
            (eulerianT n j : ℤ) *
              ((4 * ((n : ℤ) - (j : ℤ)) + 1) *
                  (4 * (((n + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) + 1) ^ m +
                (4 * (j : ℤ) + 3) * (4 * (((n + 1 : ℕ) : ℤ) - (j : ℤ)) + 1) ^ m)) =
        (4 * (n : ℤ) + 4) * ∑ q ∈ Finset.range (m + 1),
          (Nat.choose m q : ℤ) * 4 ^ (m - q) * D n q -
        ∑ q ∈ Finset.range m, (Nat.choose m q : ℤ) * 4 ^ (m - q) * D n (q + 1) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.mul_sum]
    have hIH : ∀ q ≤ n, D n q = 0 := fun q hq ↦ by
      rw [← hD_eq n q]; exact eulerianT_int_moment_eq_zero hq
    rw [hsplit]
    rcases lt_or_eq_of_le hm with hlt | rfl
    · rw [Finset.sum_eq_zero fun q hq ↦ by
          rw [hIH q (by have := Finset.mem_range.mp hq; omega), mul_zero],
        Finset.sum_eq_zero fun q hq ↦ by
          rw [hIH (q + 1) (by have := Finset.mem_range.mp hq; omega), mul_zero],
        mul_zero, sub_zero]
    · have hs1 := Finset.sum_range_succ
        (fun q ↦ (Nat.choose (n + 1) q : ℤ) * 4 ^ (n + 1 - q) * D n q) (n + 1)
      have hs2 := Finset.sum_range_succ
        (fun q ↦ (Nat.choose (n + 1) q : ℤ) * 4 ^ (n + 1 - q) * D n (q + 1)) n
      rw [hs1, hs2,
        Finset.sum_eq_zero fun q hq ↦ by
          rw [hIH q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), mul_zero],
        Finset.sum_eq_zero fun q hq ↦ by rw [hIH (q + 1) (Finset.mem_range.mp hq), mul_zero],
        zero_add, zero_add, Nat.choose_self, Nat.sub_self, pow_zero, Nat.choose_succ_self_right,
        show n + 1 - n = 1 by omega, pow_one]
      push_cast; ring

/-- Slot moment vanishing on `ℝ` for `m ≤ n`:
$\sum_{k=0}^n T(n, k) (v_k^m - u_k^m) = 0$. -/
theorem eulerianT_moment_eq_zero {n m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) * (vSlot n k ^ m - uSlot k ^ m) = 0 := by
  have hint := congrArg (Int.cast (R := ℝ)) (eulerianT_int_moment_eq_zero hm)
  rw [Int.cast_zero] at hint
  have hpow : (4 : ℝ) ^ m ≠ 0 := by positivity
  rw [← mul_eq_zero_iff_left hpow, Finset.mul_sum]
  rw [show ∑ k ∈ Finset.range (n + 1),
        (4 : ℝ) ^ m * ((eulerianT n k : ℝ) * (vSlot n k ^ m - uSlot k ^ m)) =
      -((∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℤ) *
          ((4 * (k : ℤ) + 3) ^ m - (4 * ((n - k : ℕ) : ℤ) + 1) ^ m) : ℤ) : ℝ) by
    push_cast; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [vSlot_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), uSlot_apply, div_pow,
      div_pow, ← sub_div]
    field_simp [hpow]; ring, hint, neg_zero]

/-- Polynomial moment vanishing: for any `R : Polynomial ℝ` with `R.natDegree ≤ n`,
$\sum_{k=0}^n T(n, k)\bigl(R(v_k) - R(u_k)\bigr) = 0$. -/
theorem eulerianT_poly_moment_eq_zero {n : ℕ} (R : Polynomial ℝ) (hdeg : R.natDegree ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (eulerianT n k : ℝ) * (R.eval (vSlot n k) - R.eval (uSlot k)) = 0 := by
  have heval : ∀ x : ℝ, R.eval x = ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * x ^ i := by
    intro x
    conv_lhs => rw [Polynomial.as_sum_range' R (R.natDegree + 1) (Nat.lt_succ_self _)]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  simp_rw [heval, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hin : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hdeg
  rw [show ∑ k ∈ Finset.range (n + 1),
        (eulerianT n k : ℝ) * (R.coeff i * vSlot n k ^ i - R.coeff i * uSlot k ^ i) =
      R.coeff i * ∑ k ∈ Finset.range (n + 1),
        (eulerianT n k : ℝ) * (vSlot n k ^ i - uSlot k ^ i) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    eulerianT_moment_eq_zero hin, mul_zero]

/-- Low power-sum matching on `ℤ`: for `m ≤ n`,
$\sum_{k=0}^n (4k + 3)^m T(n, k) = \sum_{k=0}^n (4(n - k) + 1)^m T(n, k)$. -/
theorem eulerianT_low_power_sum_int {n m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (4 * (k : ℤ) + 3) ^ m * (eulerianT n k : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (4 * ((n - k : ℕ) : ℤ) + 1) ^ m * (eulerianT n k : ℤ) := by
  have h := eulerianT_int_moment_eq_zero hm
  rw [show ∑ k ∈ Finset.range (n + 1),
      (eulerianT n k : ℤ) * ((4 * (k : ℤ) + 3) ^ m - (4 * ((n - k : ℕ) : ℤ) + 1) ^ m) =
      (∑ k ∈ Finset.range (n + 1), (4 * (k : ℤ) + 3) ^ m * (eulerianT n k : ℤ)) -
        ∑ k ∈ Finset.range (n + 1), (4 * ((n - k : ℕ) : ℤ) + 1) ^ m * (eulerianT n k : ℤ) by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring] at h
  exact sub_eq_zero.mp h

/-- Low power-sum matching on `ℕ` for `m ≤ n`. -/
theorem eulerianT_low_power_sum_nat {n m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (4 * k + 3) ^ m * eulerianT n k =
      ∑ k ∈ Finset.range (n + 1), (4 * (n - k) + 1) ^ m * eulerianT n k := by
  rw [← Nat.cast_inj (R := ℤ)]; simpa using eulerianT_low_power_sum_int hm

/-- Low power-sum matching on `ℝ`: for `j ≤ n`,
$\sum_{k=0}^n (4k + 3)^j T(n, k) = \sum_{k=0}^n (4(n - k) + 1)^j T(n, k)$. -/
theorem eulerianT_low_power_sum {n j : ℕ} (hjn : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (4 * (k : ℝ) + 3) ^ j * (eulerianT n k : ℝ) =
      ∑ k ∈ Finset.range (n + 1), (4 * ((n - k : ℕ) : ℝ) + 1) ^ j * (eulerianT n k : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (eulerianT_low_power_sum_nat hjn)
  push_cast at h; exact h

/-- Low power-sum matching on `ℂ` for `j ≤ n`. -/
theorem eulerianT_low_power_sum_complex {n j : ℕ} (hjn : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (4 * (k : ℂ) + 3) ^ j * (eulerianT n k : ℂ) =
      ∑ k ∈ Finset.range (n + 1), (4 * ((n - k : ℕ) : ℂ) + 1) ^ j * (eulerianT n k : ℂ) := by
  have h := congrArg (Nat.cast (R := ℂ)) (eulerianT_low_power_sum_nat hjn)
  push_cast at h; exact h

/-! ### Dirichlet beta at negative integers and nonvanishing of even Euler numbers -/

private lemma chi4_odd_local :
    DirichletCharacter.Odd (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 4) = 3 by decide]
  change ((ZMod.χ₄ 3 : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ 3 = -1 by decide]; simp

private lemma hasSum_chi4_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / ((2 * m + 1 : ℝ) : ℂ) ^ s)
      (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hL := (ZMod.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
  refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr hL).congr_fun fun m ↦ ?_
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact LSeries.term_zero _ _
    · have hev : n % 2 = 0 := by by_contra h1; exact hn ⟨n / 2, by dsimp; omega⟩
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hev
      have h0 : χ (2 * k : ℕ) = 0 := by
        change ((ZMod.χ₄ (2 * k : ℕ) : ℤ) : ℂ) = 0; rw [ZMod.χ₄_nat_eq_if_mod_four]; simp
      rw [LSeries.term_of_ne_zero hn0, h0, zero_div]
  · change (-1 : ℂ) ^ m / ((2 * m + 1 : ℝ) : ℂ) ^ s =
        LSeries.term (fun k : ℕ ↦ χ k) s (2 * m + 1)
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero (2 * m)), show χ (2 * m + 1 : ℕ) = (-1 : ℂ) ^ m by
      change ((ZMod.χ₄ (2 * m + 1 : ℕ) : ℤ) : ℂ) = (-1 : ℂ) ^ m
      rw [ZMod.χ₄_eq_neg_one_pow (by omega), show (2 * m + 1) / 2 = m by omega]; push_cast; rfl]
    push_cast; rfl

/-- Exact evaluation of $\beta(-n)$ in terms of Euler numbers. -/
theorem beta_neg_nat (n : ℕ) :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n) =
      if Odd n then 0 else ((eulerNumber n : ℚ) : ℂ) / 2 :=
  DirichletCharacter.LFunction_chi4_neg_nat n

/-- Hurwitz/Bernoulli representation of $\beta(-n)$. -/
theorem beta_neg_nat_hurwitz (n : ℕ) :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n) =
      (4 : ℂ) ^ n / ((n : ℂ) + 1) *
        ((bernoulliFun (n + 1) (3 / 4) : ℂ) - (bernoulliFun (n + 1) (1 / 4) : ℂ)) :=
  DirichletCharacter.LFunction_chi4_neg_nat_hurwitz n

/-- Strict positivity of $\mathrm{Re}\,\beta(2m + 1)$ for `1 ≤ m`. -/
theorem betaLFunction_odd_nat_re_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
      ((2 * m + 1 : ℕ) : ℂ)).re := by
  have hsum := hasSum_chi4_of_one_lt_re
    (by norm_cast; omega : 1 < ((2 * m + 1 : ℕ) : ℂ).re)
  have hreal : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (2 * m + 1))
      (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
        ((2 * m + 1 : ℕ) : ℂ)).re := by
    refine (Complex.reCLM.hasSum hsum).congr_fun fun k ↦ ?_
    have hpow : ((2 * (k : ℝ) + 1 : ℝ) : ℂ) ^ ((2 * m + 1 : ℕ) : ℂ) =
        (((2 * (k : ℝ) + 1) ^ (2 * m + 1) : ℝ) : ℂ) := by
      rw [Complex.cpow_natCast, Complex.ofReal_pow]
    have hterm : ((-1 : ℂ) ^ k / ((2 * (k : ℕ) + 1 : ℝ) : ℂ) ^ ((2 * m + 1 : ℕ) : ℂ)) =
        (((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (2 * m + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, ← hpow]
    rw [Complex.reCLM_apply]
    change (((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (2 * m + 1) : ℝ)) =
      ((-1 : ℂ) ^ k / ((2 * (k : ℕ) + 1 : ℝ) : ℂ) ^ ((2 * m + 1 : ℕ) : ℂ)).re
    rw [hterm, Complex.ofReal_re]
  have hanti : Antitone (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ (2 * m + 1)) :=
    fun _ _ hab ↦ one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hsumm : Summable (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ (2 * m + 1)) := by
    have hbase : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (2 * m + 1)) := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * m + 1))
    exact hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by gcongr; linarith
  have hle := hanti.alternating_series_le_tendsto hsumm.tendsto_alternating_series_tsum 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hle
  rw [show ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / (2 * (k : ℝ) + 1) ^ (2 * m + 1)) =
      (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
        ((2 * m + 1 : ℕ) : ℂ)).re by
    rw [← hreal.tsum_eq]; exact tsum_congr fun k ↦ by ring] at hle
  have hterm01 : (0 : ℝ) < (-1 : ℝ) ^ 0 * (1 / (2 * ((0 : ℕ) : ℝ) + 1) ^ (2 * m + 1)) +
      (-1 : ℝ) ^ 1 * (1 / (2 * ((1 : ℕ) : ℝ) + 1) ^ (2 * m + 1)) := by
    norm_num; exact inv_lt_one_iff₀.mpr (Or.inr (one_lt_pow₀ (by norm_num) (by omega)))
  exact lt_of_lt_of_le hterm01 hle

/-- Nonvanishing of every even-indexed Euler number: $E_{2m} \ne 0$. -/
theorem eulerNumber_two_mul_ne_zero (m : ℕ) : eulerNumber (2 * m) ≠ 0 := by
  cases m with
  | zero => rw [mul_zero, eulerNumber_zero]; exact one_ne_zero
  | succ m =>
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    have hpos := betaLFunction_odd_nat_re_pos (m := m + 1) (Nat.succ_pos m)
    have hbeta_ne : DirichletCharacter.LFunction χ ((2 * (m + 1) + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
      lt_irrefl (0 : ℝ) (by rwa [h0, Complex.zero_re] at hpos)
    have hcomp_pos :
        DirichletCharacter.completedLFunction χ ((2 * (m + 1) + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
      apply hbeta_ne
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inr (by decide)),
        h0, zero_div]
    have hinv : χ⁻¹ = χ := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv
    have hfe := DirichletCharacter.isPrimitive_chi4.completedLFunction_one_sub
      ((2 * (m + 1) + 1 : ℕ) : ℂ)
    change DirichletCharacter.completedLFunction χ (1 - ((2 * (m + 1) + 1 : ℕ) : ℂ)) =
      ((4 : ℕ) : ℂ) ^ (((2 * (m + 1) + 1 : ℕ) : ℂ) - 1 / 2) *
        DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ ((2 * (m + 1) + 1 : ℕ) : ℂ) at hfe
    rw [hinv, show DirichletCharacter.rootNumber χ = 1 from DirichletCharacter.rootNumber_chi4,
      mul_one,
      show 1 - ((2 * (m + 1) + 1 : ℕ) : ℂ) = -((2 * (m + 1) : ℕ) : ℂ) by push_cast; ring] at hfe
    have hcomp_neg :
        DirichletCharacter.completedLFunction χ (-((2 * (m + 1) : ℕ) : ℂ)) ≠ 0 := by
      rw [hfe]; exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))) hcomp_pos
    have hgam_ne : χ.gammaFactor (-((2 * (m + 1) : ℕ) : ℂ)) ≠ 0 := by
      rw [chi4_odd_local.gammaFactor_def, Complex.Gammaℝ_def]
      refine mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
        (Complex.Gamma_ne_zero fun k hk ↦ ?_)
      have hre := congrArg Complex.re hk
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.natCast_re,
        Complex.one_re] at hre
      have hint : -((2 * (m + 1) : ℤ)) + 1 = -(2 * (k : ℤ)) := by
        exact_mod_cast (by linarith : -((2 * (m + 1) : ℕ) : ℝ) + 1 = -(2 * (k : ℝ)))
      omega
    have hbeta_neg : DirichletCharacter.LFunction χ (-((2 * (m + 1) : ℕ) : ℂ)) ≠ 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inr (by decide))]
      exact div_ne_zero hcomp_neg hgam_ne
    rw [show DirichletCharacter.LFunction χ (-((2 * (m + 1) : ℕ) : ℂ)) =
        ((eulerNumber (2 * (m + 1)) : ℚ) : ℂ) / 2 from
      DirichletCharacter.LFunction_chi4_neg_nat_eq_eulerNumber (2 * (m + 1))] at hbeta_neg
    intro h0; apply hbeta_neg; rw [h0, Rat.cast_zero, zero_div]

/-! ### Top power defect via bivariate formal power series -/

private abbrev QSeries := PowerSeries ℚ
private abbrev BivSeries := PowerSeries QSeries
private noncomputable def expT (c : ℚ) : QSeries := PowerSeries.rescale c (PowerSeries.exp ℚ)
private noncomputable def expU (a : QSeries) : BivSeries :=
  PowerSeries.rescale a (PowerSeries.exp QSeries)
private lemma coeff_expT (c : ℚ) (m : ℕ) :
    PowerSeries.coeff m (expT c) = c ^ m / (m.factorial : ℚ) := by
  rw [expT, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, mul_one_div]
private lemma expT_add (a b : ℚ) : expT a * expT b = expT (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b
private lemma expU_add (a b : QSeries) : expU a * expU b = expU (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b
private lemma expU_zero : expU 0 = 1 := by
  rw [expU, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one]
private lemma evalNegHom_expT (c : ℚ) : PowerSeries.evalNegHom (expT c) = expT (-c) := by
  ext m; rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, coeff_expT, coeff_expT, neg_pow,
    mul_div_assoc']; ring
private lemma rescale_C_apply {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n; cases n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]

private lemma derivative_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) :
    PowerSeries.derivative (PowerSeries.rescale a (PowerSeries.exp R)) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.exp R) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by
    rw [map_add, map_natCast, map_one]
  have hrat : (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) = 1 / (n.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [show (n.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero n]
  rw [pow_succ', hcast, mul_assoc (a * a ^ n), ← map_mul, hrat, mul_assoc]

private lemma derivative_expT (c : ℚ) :
    PowerSeries.derivative (expT c) = PowerSeries.C c * expT c := derivative_rescale_exp c
private lemma derivU_expU (a : QSeries) :
    PowerSeries.derivative (expU a) = PowerSeries.C a * expU a := derivative_rescale_exp a

private lemma derivU_mul (F G : BivSeries) :
    PowerSeries.derivative (F * G) =
      F * PowerSeries.derivative G + PowerSeries.derivative F * G := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_add, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  have h1 : ∑ j ∈ Finset.range (k + 1),
      PowerSeries.coeff j F * PowerSeries.coeff (k - j) (PowerSeries.derivative G) =
      ∑ j ∈ Finset.range (k + 2),
        PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G * ((k + 1 - j : ℕ) : QSeries) := by
    rw [Finset.sum_range_succ _ (k + 1), Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [PowerSeries.coeff_derivative, show k + 1 - j = k - j + 1 by omega]; push_cast; ring
  have h2 : ∑ j ∈ Finset.range (k + 1),
      PowerSeries.coeff j (PowerSeries.derivative F) * PowerSeries.coeff (k - j) G =
      ∑ j ∈ Finset.range (k + 2),
        PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G * (j : QSeries) := by
    rw [Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_derivative, Nat.succ_sub_succ]; push_cast; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show (k : QSeries) + 1 = ((k + 1 - j : ℕ) : QSeries) + (j : QSeries) by
    rw [← Nat.cast_add, Nat.sub_add_cancel hjk]; push_cast; ring]; ring

private lemma derivU_C_mul (a : QSeries) (F : BivSeries) :
    PowerSeries.derivative (PowerSeries.C a * F) = PowerSeries.C a * PowerSeries.derivative F := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative]; ring

private noncomputable def seriesA (n : ℕ) : QSeries :=
  ∑ k ∈ Finset.range (n + 1), PowerSeries.C (eulerianT n k : ℚ) * expT (4 * (k : ℚ) + 3)
private noncomputable def seriesB (n : ℕ) : QSeries :=
  ∑ k ∈ Finset.range (n + 1),
    PowerSeries.C (eulerianT n k : ℚ) * expT (4 * ((n - k : ℕ) : ℚ) + 1)

private lemma seriesB_eq (n : ℕ) :
    seriesB n = expT (4 * ((n : ℚ) + 1)) * PowerSeries.evalNegHom (seriesA n) := by
  rw [seriesB, seriesA, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_mul, evalNegHom_expT, PowerSeries.evalNegHom, rescale_C_apply,
    mul_comm (expT (4 * ((n : ℚ) + 1))), mul_assoc, expT_add]
  congr 1; rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; congr 1; ring

private lemma seriesA_succ (n : ℕ) :
    seriesA (n + 1) = PowerSeries.C (4 * ((n : ℚ) + 1)) * expT 4 * seriesA n -
      (expT 4 - 1) * PowerSeries.derivative (seriesA n) := by
  have hsum := sum_eulerianT_succ_mul (R := QSeries) n (fun k ↦ expT (4 * (k : ℚ) + 3))
  rw [show seriesA (n + 1) =
      ∑ k ∈ Finset.range (n + 2), (eulerianT (n + 1) k : QSeries) * expT (4 * (k : ℚ) + 3) from
      Finset.sum_congr rfl fun k _ ↦ by simp [map_natCast],
    hsum, seriesA, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : expT (4 * ((j + 1 : ℕ) : ℚ) + 3) = expT 4 * expT (4 * (j : ℚ) + 3) := by
    rw [expT_add]; congr 1; push_cast; ring
  have hderiv :
      PowerSeries.derivative (PowerSeries.C (eulerianT n j : ℚ) * expT (4 * (j : ℚ) + 3)) =
        PowerSeries.C (eulerianT n j : ℚ) *
          (PowerSeries.C (4 * (j : ℚ) + 3) * expT (4 * (j : ℚ) + 3)) := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      derivative_expT]
  have hCnat : (eulerianT n j : QSeries) = PowerSeries.C (eulerianT n j : ℚ) := by
    simp [map_natCast]
  have hC4 : (4 * ((n : QSeries) - (j : QSeries)) + 1) =
      PowerSeries.C (4 * ((n : ℚ) + 1)) - PowerSeries.C (4 * (j : ℚ) + 3) := by
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one]; ring
  have hC3 : (4 * (j : QSeries) + 3) = PowerSeries.C (4 * (j : ℚ) + 3) := by
    simp only [map_add, map_mul, map_natCast, map_ofNat]
  rw [hderiv, hCnat, hexp, hC4, hC3]; ring

private noncomputable def derivT (F : BivSeries) : BivSeries :=
  PowerSeries.mk fun k ↦ PowerSeries.derivative (PowerSeries.coeff k F)
private lemma coeff_derivT (F : BivSeries) (k : ℕ) :
    PowerSeries.coeff k (derivT F) = PowerSeries.derivative (PowerSeries.coeff k F) :=
  PowerSeries.coeff_mk _ _
private lemma derivT_sub (F G : BivSeries) : derivT (F - G) = derivT F - derivT G := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_derivT, map_sub, map_sub, map_sub, coeff_derivT, coeff_derivT]
private lemma derivT_C (a : QSeries) :
    derivT (PowerSeries.C a) = PowerSeries.C (PowerSeries.derivative a) := by
  refine PowerSeries.ext fun k ↦ ?_; cases k <;> simp [coeff_derivT, PowerSeries.coeff_C]

private lemma derivT_mul (F G : BivSeries) : derivT (F * G) = F * derivT G + derivT F * G := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_derivT, PowerSeries.coeff_mul, map_sum, map_add, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_derivT, coeff_derivT,
    mul_comm (PowerSeries.coeff p.2 G)]

private lemma derivT_expU (a : QSeries) :
    derivT (expU a) = PowerSeries.C (PowerSeries.derivative a) * PowerSeries.X * expU a := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [coeff_derivT, expU, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_assoc,
    PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, map_one,
      PowerSeries.derivative_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      ← PowerSeries.C_eq_algebraMap, Derivation.leibniz, PowerSeries.derivative_C, smul_zero,
      zero_add, smul_eq_mul, PowerSeries.derivative_pow]
    have hcast : ((k + 1 : ℕ) : QSeries) = PowerSeries.C ((k : ℚ) + 1) := by
      rw [← map_natCast (algebraMap ℚ QSeries), PowerSeries.C_eq_algebraMap]; push_cast; rfl
    have hrat : (1 / ((k + 1).factorial : ℚ)) * ((k : ℚ) + 1) = 1 / (k.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp [show (k.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero k]
    rw [Nat.add_sub_cancel, hcast, ← PowerSeries.C_eq_algebraMap]
    calc PowerSeries.C (1 / ((k + 1).factorial : ℚ)) *
          (PowerSeries.C (k + 1 : ℚ) * a ^ k * PowerSeries.derivative a)
        = PowerSeries.derivative a * (a ^ k *
            (PowerSeries.C (1 / ((k + 1).factorial : ℚ)) * PowerSeries.C (k + 1 : ℚ))) := by ring
      _ = PowerSeries.derivative a * (a ^ k * PowerSeries.C (1 / (k.factorial : ℚ))) := by
        rw [← map_mul, hrat]

private lemma pde_unique {e4 c D : QSeries} {F : BivSeries}
    (hpde : (1 - PowerSeries.C (4 * e4) * PowerSeries.X) * PowerSeries.derivative F +
      PowerSeries.C c * derivT F = PowerSeries.C D * F)
    (hc : PowerSeries.constantCoeff F = 0) : F = 0 := by
  refine PowerSeries.ext fun n ↦ ?_; rw [map_zero]
  induction n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, hc]
  | succ n ih =>
    rw [sub_mul, one_mul, mul_assoc] at hpde
    have hD : PowerSeries.derivative F =
        PowerSeries.C (4 * e4) * (PowerSeries.X * PowerSeries.derivative F) +
          PowerSeries.C D * F - PowerSeries.C c * derivT F := by linear_combination hpde
    have heq : PowerSeries.coeff n (PowerSeries.derivative F) = 0 := by
      rw [hD, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, ih, mul_zero, add_zero, coeff_derivT, ih,
        map_zero PowerSeries.derivative, mul_zero, sub_zero]
      cases n with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ih, zero_mul, mul_zero]
    rw [PowerSeries.coeff_derivative] at heq
    have hu : IsUnit ((n : QSeries) + 1) := by
      rw [show ((n : QSeries) + 1) = PowerSeries.C ((n : ℚ) + 1) by
        simp [map_add, map_natCast, map_one]]
      exact (IsUnit.mk0 ((n : ℚ) + 1) (by positivity)).map PowerSeries.C
    exact hu.mul_left_eq_zero.mp heq

private lemma coeff_pow_eq_zero_of_lt {c : QSeries} (hc0 : PowerSeries.coeff 0 c = 0) :
    ∀ {r m : ℕ}, m < r → PowerSeries.coeff m (c ^ r) = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | r + 1, m, hm => by
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [hc0]
    · simp [coeff_pow_eq_zero_of_lt hc0 (by omega : m - j < r)]

private lemma coeff_self_pow {c : QSeries} (hc0 : PowerSeries.coeff 0 c = 0) :
    ∀ r : ℕ, PowerSeries.coeff r (c ^ r) = PowerSeries.coeff 1 c ^ r
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    have h0 : PowerSeries.coeff (0, r + 1 - 0).1 c *
        PowerSeries.coeff (0, r + 1 - 0).2 (c ^ r) = 0 := by
      change PowerSeries.coeff 0 c * PowerSeries.coeff (r + 1) (c ^ r) = 0; rw [hc0, zero_mul]
    have hrest : ∑ k ∈ Finset.range (r + 1), PowerSeries.coeff (k + 1, r + 1 - (k + 1)).1 c *
          PowerSeries.coeff (k + 1, r + 1 - (k + 1)).2 (c ^ r) =
        PowerSeries.coeff 1 c * PowerSeries.coeff r (c ^ r) := by
      rw [Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range r, PowerSeries.coeff (k + 1 + 1, r + 1 - (k + 1 + 1)).1 c *
            PowerSeries.coeff (k + 1 + 1, r + 1 - (k + 1 + 1)).2 (c ^ r) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkmem : k < r := Finset.mem_range.mp hk
          change PowerSeries.coeff (k + 1 + 1) c *
            PowerSeries.coeff (r + 1 - (k + 1 + 1)) (c ^ r) = 0
          rw [coeff_pow_eq_zero_of_lt hc0 (by omega), mul_zero]
      rw [htail, zero_add]; rfl
    rw [h0, add_zero, hrest, coeff_self_pow hc0 r, pow_succ']

private noncomputable def diagSlice (d : ℕ) (F : BivSeries) : QSeries :=
  PowerSeries.mk fun k ↦ PowerSeries.coeff (k + d) (PowerSeries.coeff k F)
private lemma coeff_diagSlice (d : ℕ) (F : BivSeries) (k : ℕ) :
    PowerSeries.coeff k (diagSlice d F) = PowerSeries.coeff (k + d) (PowerSeries.coeff k F) :=
  PowerSeries.coeff_mk _ _

private lemma diagSlice_one_mul (F G : BivSeries)
    (hF : ∀ i m, m ≤ i → PowerSeries.coeff m (PowerSeries.coeff i F) = 0)
    (hG : ∀ j m, m < j → PowerSeries.coeff m (PowerSeries.coeff j G) = 0) :
    diagSlice 1 (F * G) = diagSlice 1 F * diagSlice 0 G := by
  ext n
  rw [coeff_diagSlice, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_diagSlice,
    coeff_diagSlice, add_zero]
  dsimp only
  refine (Finset.sum_eq_single (j + 1) ?_ ?_).trans ?_
  · intro i hi hne
    have hin : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i ≤ j
    · rw [hF j i h1, zero_mul]
    · rw [hG (n - j) (n + 1 - i) (by omega), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [Nat.succ_sub_succ]

private noncomputable def e4T : QSeries := expT 4
private noncomputable def cT : QSeries := e4T - 1
private noncomputable def genA : BivSeries :=
  PowerSeries.mk fun m ↦ PowerSeries.C ((m.factorial : ℚ)⁻¹) * seriesA m
private noncomputable def genB : BivSeries :=
  PowerSeries.mk fun m ↦ PowerSeries.C ((m.factorial : ℚ)⁻¹) * seriesB m
private noncomputable def kernH : BivSeries :=
  PowerSeries.mk fun k ↦
    if k = 0 then 1 else PowerSeries.C (-((4 : ℚ) ^ k / (k.factorial : ℚ))) * cT ^ (k - 1)
private lemma coeff_genA (m : ℕ) :
    PowerSeries.coeff m genA = PowerSeries.C ((m.factorial : ℚ)⁻¹) * seriesA m :=
  PowerSeries.coeff_mk _ _
private lemma coeff_genB (m : ℕ) :
    PowerSeries.coeff m genB = PowerSeries.C ((m.factorial : ℚ)⁻¹) * seriesB m :=
  PowerSeries.coeff_mk _ _
private lemma coeff_kernH (k : ℕ) :
    PowerSeries.coeff k kernH =
      if k = 0 then 1 else PowerSeries.C (-((4 : ℚ) ^ k / (k.factorial : ℚ))) * cT ^ (k - 1) :=
  PowerSeries.coeff_mk _ _
private lemma cT_coeff_zero : PowerSeries.coeff 0 cT = 0 := by
  rw [cT, map_sub, e4T, coeff_expT, PowerSeries.coeff_one]; norm_num
private lemma cT_coeff_one : PowerSeries.coeff 1 cT = 4 := by
  rw [cT, map_sub, e4T, coeff_expT, PowerSeries.coeff_one]; norm_num
private lemma e4T_deriv : PowerSeries.derivative e4T = 4 * e4T := by
  rw [e4T, derivative_expT, map_ofNat]
private lemma cT_deriv : PowerSeries.derivative cT = 4 * e4T := by
  rw [cT, map_sub, PowerSeries.derivative_one, sub_zero, e4T_deriv]

private lemma genA_pde :
    (1 - PowerSeries.C (4 * e4T) * PowerSeries.X) * PowerSeries.derivative genA +
      PowerSeries.C cT * derivT genA = PowerSeries.C (4 * e4T) * genA := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [map_add, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
    coeff_derivT, coeff_genA, coeff_genA]
  have hfac :
      PowerSeries.C (((m + 1).factorial : ℚ)⁻¹) * seriesA (m + 1) * ((m : QSeries) + 1) =
        PowerSeries.C ((m.factorial : ℚ)⁻¹) * seriesA (m + 1) := by
    have hcast : ((m : QSeries) + 1) = PowerSeries.C ((m : ℚ) + 1) := by
      simp [map_add, map_natCast, map_one]
    have hrat : (((m + 1).factorial : ℚ)⁻¹) * ((m : ℚ) + 1) = (m.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp [show (m.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero m]
    rw [hcast, mul_right_comm, ← map_mul, hrat]
  have hderiv_A :
      PowerSeries.derivative (PowerSeries.C ((m.factorial : ℚ)⁻¹) * seriesA m) =
        PowerSeries.C ((m.factorial : ℚ)⁻¹) * PowerSeries.derivative (seriesA m) := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
  rw [hfac, hderiv_A, seriesA_succ]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul PowerSeries.constantCoeff,
      PowerSeries.constantCoeff_X, zero_mul, mul_zero, sub_zero]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
      one_mul, map_mul, map_ofNat, cT, e4T]; ring
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_genA]
    have hcast_m : ((m : QSeries) + 1) = PowerSeries.C ((m : ℚ) + 1) := by
      simp [map_add, map_natCast, map_one]
    have hC4 : PowerSeries.C (4 * (((m + 1 : ℕ) : ℚ) + 1)) =
        4 * PowerSeries.C ((m : ℚ) + 1) + 4 := by
      simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]; push_cast; ring
    rw [hcast_m, hC4]; simp only [cT, e4T]; ring

private lemma kernH_mul : PowerSeries.C cT * kernH = PowerSeries.C e4T - expU (4 * cT) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_C_mul, map_sub, expU, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    coeff_kernH]
  cases k with
  | zero => simp [cT, PowerSeries.coeff_C]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      PowerSeries.coeff_C, zero_sub, ← PowerSeries.C_eq_algebraMap]
    rw [mul_pow, show (4 : QSeries) ^ (k + 1) = PowerSeries.C ((4 : ℚ) ^ (k + 1)) by
        simp [map_pow, map_ofNat],
      show PowerSeries.C (-((4 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ))) =
        -(PowerSeries.C ((4 : ℚ) ^ (k + 1)) * PowerSeries.C (1 / ((k + 1).factorial : ℚ))) by
        rw [← map_mul, ← map_neg]; congr 1; ring,
      pow_succ' cT k]
    ring

private lemma kernH_deriv :
    PowerSeries.derivative kernH = PowerSeries.C (4 * cT) * kernH - PowerSeries.C (4 * e4T) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_C_mul, coeff_kernH, coeff_kernH]
  cases k with
  | zero =>
    simp only [zero_add, one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one, mul_one, Nat.cast_zero, PowerSeries.coeff_C, ↓reduceIte, cT, map_neg, map_ofNat]
    ring
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      PowerSeries.coeff_C, sub_zero]
    have hcast : ((k + 1 : ℕ) : QSeries) + 1 = PowerSeries.C ((k : ℚ) + 2) := by
      simp only [map_add, map_natCast, map_ofNat]; push_cast; ring
    have hrat : -((4 : ℚ) ^ (k + 2) / ((k + 2).factorial : ℚ)) * ((k : ℚ) + 2) =
        4 * -((4 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ)) := by
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul, pow_succ]
      have hk1 : ((k + 1).factorial : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero (k + 1)
      have hk2 : ((k + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hk1, hk2]; push_cast; ring
    rw [hcast, mul_right_comm _ (cT ^ (k + 1)), ← map_mul, hrat, map_mul, map_ofNat,
      pow_succ' cT k]
    ring

private lemma kernH_pde :
    (1 - PowerSeries.C (4 * e4T) * PowerSeries.X) * PowerSeries.derivative kernH +
      PowerSeries.C cT * derivT kernH = -4 * kernH := by
  have hdt := congrArg derivT kernH_mul
  have h4cT_deriv : PowerSeries.derivative (4 * cT) = 4 * 4 * e4T := by
    rw [show (4 : QSeries) * cT = PowerSeries.C 4 * cT by simp [map_ofNat], Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, cT_deriv, map_ofNat]; ring
  rw [derivT_mul, derivT_C, cT_deriv, derivT_sub, derivT_C, e4T_deriv, derivT_expU,
    h4cT_deriv] at hdt
  have hexp_eq : expU (4 * cT) = PowerSeries.C e4T - PowerSeries.C cT * kernH := by
    linear_combination kernH_mul
  rw [show PowerSeries.C (4 * 4 * e4T) * PowerSeries.X * expU (4 * cT) =
      -PowerSeries.C (4 * e4T) * PowerSeries.X * PowerSeries.derivative kernH by
    rw [show PowerSeries.C (4 * 4 * e4T) = 4 * PowerSeries.C (4 * e4T) by
        simp only [map_mul, map_ofNat]; ring,
      hexp_eq, kernH_deriv,
      show PowerSeries.C (4 * cT) = 4 * PowerSeries.C cT by simp [map_mul, map_ofNat],
      show PowerSeries.C (4 * e4T) = 4 * PowerSeries.C e4T by simp [map_mul, map_ofNat]]; ring]
    at hdt
  have hk := kernH_deriv
  rw [show PowerSeries.C (4 * cT) = PowerSeries.C (4 * e4T) - 4 by
    simp only [cT, map_mul, map_sub, map_one, map_ofNat]; ring] at hk
  rw [sub_mul, one_mul, mul_assoc]; linear_combination hdt + hk

private lemma genA_eq_kernel :
    genA * (PowerSeries.C e4T - expU (4 * cT)) =
      PowerSeries.C cT * PowerSeries.C (expT 3) * expU cT := by
  have hMN : genA * kernH = PowerSeries.C (expT 3) * expU cT := by
    let M := genA * kernH; let N := PowerSeries.C (expT 3) * expU cT
    suffices hdiff : M - N = 0 from sub_eq_zero.mp hdiff
    refine pde_unique (e4 := e4T) (c := cT) (D := 4 * cT) ?_ ?_
    · have hM_pde :
          (1 - PowerSeries.C (4 * e4T) * PowerSeries.X) * PowerSeries.derivative M +
            PowerSeries.C cT * derivT M = PowerSeries.C (4 * cT) * M := by
        dsimp only [M]; rw [derivU_mul, derivT_mul]
        rw [show PowerSeries.C (4 * cT) = PowerSeries.C (4 * e4T) - 4 by
          simp only [cT, map_mul, map_sub, map_one, map_ofNat]; ring]
        linear_combination kernH * genA_pde + genA * kernH_pde
      have hN_pde :
          (1 - PowerSeries.C (4 * e4T) * PowerSeries.X) * PowerSeries.derivative N +
            PowerSeries.C cT * derivT N = PowerSeries.C (4 * cT) * N := by
        have hdU : PowerSeries.derivative N = PowerSeries.C cT * N := by
          dsimp only [N]; rw [derivU_C_mul, derivU_expU]; ring
        have hdT : derivT N = (3 + PowerSeries.C (4 * e4T) * PowerSeries.X) * N := by
          dsimp only [N]
          rw [derivT_mul, derivT_C, derivative_expT, derivT_expU, cT_deriv,
            show PowerSeries.C (PowerSeries.C (3 : ℚ) * expT 3) =
              3 * PowerSeries.C (expT 3) by simp [map_mul, map_ofNat]]; ring
        rw [hdU, hdT, show PowerSeries.C (4 * cT) = 4 * PowerSeries.C cT by
          simp [map_mul, map_ofNat]]; ring
      rw [map_sub, derivT_sub, mul_sub]; linear_combination hM_pde - hN_pde
    · dsimp only [M, N]
      have hU0 : PowerSeries.constantCoeff (expU cT) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, expU, PowerSeries.coeff_rescale,
          PowerSeries.coeff_exp]; simp
      have hA0 : PowerSeries.constantCoeff genA = expT 3 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_genA]; simp [seriesA]
      have hH0 : PowerSeries.constantCoeff kernH = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_kernH]; simp
      rw [map_sub, map_mul, map_mul, PowerSeries.constantCoeff_C, hU0, hA0, hH0, mul_one,
        sub_self]
  calc genA * (PowerSeries.C e4T - expU (4 * cT))
      = genA * (PowerSeries.C cT * kernH) := by rw [← kernH_mul]
    _ = PowerSeries.C cT * (genA * kernH) := by ring
    _ = PowerSeries.C cT * PowerSeries.C (expT 3) * expU cT := by rw [hMN]; ring

private lemma genB_eq_kernel :
    genB * (PowerSeries.C e4T - expU (4 * cT)) =
      PowerSeries.C cT * PowerSeries.C (expT 1) * expU (3 * cT) := by
  let phi : BivSeries →+* BivSeries :=
    (PowerSeries.rescale e4T).comp (PowerSeries.map PowerSeries.evalNegHom)
  have hphi_C (a : QSeries) :
      phi (PowerSeries.C a) = PowerSeries.C (PowerSeries.evalNegHom a) := by
    dsimp only [phi]; rw [RingHom.comp_apply, PowerSeries.map_C, rescale_C_apply]
  have hphi_expU (a : QSeries) : phi (expU a) = expU (PowerSeries.evalNegHom a * e4T) := by
    refine PowerSeries.ext fun k ↦ ?_; dsimp only [phi, expU]
    rw [RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      map_mul, map_pow, RingHom.map_rat_algebraMap, mul_pow]; ring
  have hgenB_eq : genB = PowerSeries.C e4T * phi genA := by
    refine PowerSeries.ext fun m ↦ ?_; dsimp only [phi]
    have hc (r : ℚ) : PowerSeries.evalNegHom (PowerSeries.C r) = PowerSeries.C r :=
      rescale_C_apply (-1) r
    rw [PowerSeries.coeff_C_mul, RingHom.comp_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, coeff_genB, coeff_genA, map_mul, hc, seriesB_eq,
      show e4T = expT 4 from rfl]
    have hpow : expT 4 ^ m = expT (4 * (m : ℚ)) := by
      induction m with
      | zero => simp [expT]
      | succ m ihm => rw [pow_succ, ihm, expT_add]; congr 1; push_cast; ring
    rw [hpow, show expT (4 * ((m : ℚ) + 1)) = expT 4 * expT (4 * (m : ℚ)) by
      rw [expT_add]; congr 1; ring]
    ring
  have he4T_neg : PowerSeries.evalNegHom e4T = expT (-4) := evalNegHom_expT 4
  have he4T_inv : expT (-4) * e4T = 1 := by rw [e4T, expT_add]; simp [expT]
  have hcT_neg : PowerSeries.evalNegHom cT = -(expT (-4) * cT) := by
    rw [cT, map_sub, map_one, he4T_neg]; linear_combination he4T_inv
  have hphi_4cT : PowerSeries.evalNegHom (4 * cT) * e4T = -4 * cT := by
    rw [map_mul, map_ofNat, hcT_neg]
    calc 4 * -(expT (-4) * cT) * e4T = -4 * (expT (-4) * e4T) * cT := by ring
      _ = -4 * cT := by rw [he4T_inv, mul_one]
  have hphi_cT : PowerSeries.evalNegHom cT * e4T = -cT := by
    rw [hcT_neg]; calc -(expT (-4) * cT) * e4T = -(expT (-4) * e4T) * cT := by ring
      _ = -cT := by rw [he4T_inv]; ring
  have hphiA := congrArg phi genA_eq_kernel
  rw [map_mul, map_sub, hphi_C, hphi_expU, hphi_4cT, he4T_neg, map_mul, map_mul, hphi_C, hphi_C,
    hphi_expU, hphi_cT, hcT_neg, evalNegHom_expT] at hphiA
  have hscaled := congrArg (PowerSeries.C e4T * PowerSeries.C e4T * expU (4 * cT) * ·) hphiA
  have hL :
      PowerSeries.C e4T * PowerSeries.C e4T * expU (4 * cT) *
          (phi genA * (PowerSeries.C (expT (-4)) - expU (-4 * cT))) =
        -(genB * (PowerSeries.C e4T - expU (4 * cT))) := by
    have h1 : PowerSeries.C e4T * PowerSeries.C (expT (-4)) = 1 := by
      rw [← map_mul, e4T, expT_add]; simp [expT]
    have h2 : expU (4 * cT) * expU (-4 * cT) = 1 := by
      rw [expU_add, show 4 * cT + -4 * cT = 0 by ring, expU_zero]
    calc _ = (PowerSeries.C e4T * phi genA) *
          (expU (4 * cT) * (PowerSeries.C e4T * PowerSeries.C (expT (-4))) -
            PowerSeries.C e4T * (expU (4 * cT) * expU (-4 * cT))) := by ring
      _ = -(genB * (PowerSeries.C e4T - expU (4 * cT))) := by rw [← hgenB_eq, h1, h2]; ring
  have hR :
      PowerSeries.C e4T * PowerSeries.C e4T * expU (4 * cT) *
          (PowerSeries.C (-(expT (-4) * cT)) * PowerSeries.C (expT (-3)) * expU (-cT)) =
        -(PowerSeries.C cT * PowerSeries.C (expT 1) * expU (3 * cT)) := by
    have h1 : e4T * -(expT (-4) * cT) = -cT := by
      calc e4T * -(expT (-4) * cT) = -(expT (-4) * e4T) * cT := by ring
        _ = -cT := by rw [he4T_inv]; ring
    have h2 : e4T * expT (-3) = expT 1 := by rw [e4T, expT_add]; norm_num
    have h3 : expU (4 * cT) * expU (-cT) = expU (3 * cT) := by
      rw [expU_add]; congr 1; ring
    calc _ = PowerSeries.C (e4T * -(expT (-4) * cT)) * PowerSeries.C (e4T * expT (-3)) *
          (expU (4 * cT) * expU (-cT)) := by simp only [map_mul]; ring
      _ = _ := by rw [h1, h2, h3, map_neg]; ring
  rw [hL, hR] at hscaled; exact neg_inj.mp hscaled

/-- Top-power defect identity on `ℂ`:
$\sum_{k=0}^n T(n, k)\bigl((4k + 3)^{n+1} - (4(n - k) + 1)^{n+1}\bigr) =
4^{n+1}(n + 1)!\,\beta(-n)$. -/
theorem eulerianT_top_power_defect (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (eulerianT n k : ℂ) *
        ((4 * (k : ℂ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℂ) + 1) ^ (n + 1)) =
    (4 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) *
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n) := by
  have hdiff_eq : (genA - genB) * (PowerSeries.C e4T - expU (4 * cT)) =
      PowerSeries.C cT *
        (PowerSeries.C (expT 3) * expU cT - PowerSeries.C (expT 1) * expU (3 * cT)) := by
    linear_combination genA_eq_kernel - genB_eq_kernel
  have hF_van : ∀ i m, m ≤ i → PowerSeries.coeff m (PowerSeries.coeff i (genA - genB)) = 0 := by
    intro i m hm
    rw [map_sub, coeff_genA, coeff_genB, ← mul_sub, PowerSeries.coeff_C_mul]
    have hcoeff :
        PowerSeries.coeff m (seriesA i - seriesB i) =
          (∑ k ∈ Finset.range (i + 1), (eulerianT i k : ℚ) *
            ((4 * (k : ℚ) + 3) ^ m - (4 * ((i - k : ℕ) : ℚ) + 1) ^ m)) / (m.factorial : ℚ) := by
      rw [seriesA, seriesB, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_expT, coeff_expT]; ring
    have hint := congrArg (Int.cast (R := ℚ)) (eulerianT_int_moment_eq_zero hm)
    push_cast at hint; rw [hcoeff, hint, zero_div, mul_zero]
  have hG_van : ∀ j m, m < j →
      PowerSeries.coeff m (PowerSeries.coeff j (PowerSeries.C e4T - expU (4 * cT))) = 0 := by
    intro j m hm
    rw [map_sub, expU, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    cases j with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ j =>
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j)),
        zero_sub, map_neg, ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_mul_C, mul_pow,
        show (4 : QSeries) ^ (j + 1) = PowerSeries.C ((4 : ℚ) ^ (j + 1)) by
          simp [map_pow, map_ofNat],
        PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt cT_coeff_zero hm, mul_zero, zero_mul,
        neg_zero]
  have hslice_eq := congrArg (diagSlice 1) hdiff_eq
  rw [diagSlice_one_mul _ _ hF_van hG_van] at hslice_eq
  have hslice_G : diagSlice 0 (PowerSeries.C e4T - expU (4 * cT)) = 1 - expT 16 := by
    ext k
    rw [coeff_diagSlice, add_zero, map_sub, expU, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, map_sub, ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_mul_C]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), e4T, coeff_expT,
        pow_zero, map_sub, PowerSeries.coeff_one, coeff_expT]; norm_num
    | succ k =>
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        map_zero, zero_sub, mul_pow, show (4 : QSeries) ^ (k + 1) =
          PowerSeries.C ((4 : ℚ) ^ (k + 1)) by simp [map_pow, map_ofNat],
        PowerSeries.coeff_C_mul, coeff_self_pow cT_coeff_zero (k + 1), cT_coeff_one, map_sub,
        coeff_expT, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_sub,
        show (16 : ℚ) = 4 ^ 2 by norm_num, ← pow_mul]
      ring
  have hslice_RHS :
      diagSlice 1 (PowerSeries.C cT *
        (PowerSeries.C (expT 3) * expU cT - PowerSeries.C (expT 1) * expU (3 * cT))) =
      4 * (expT 4 - expT 12) := by
    ext k
    rw [coeff_diagSlice, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, expU, expU, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, ← PowerSeries.C_eq_algebraMap, mul_sub, map_sub,
      show cT * (expT 3 * (cT ^ k * PowerSeries.C (1 / (k.factorial : ℚ)))) =
        expT 3 * ((PowerSeries.C 1 * cT) ^ k * cT) * PowerSeries.C (1 / (k.factorial : ℚ)) by
        simp; ring,
      show cT * (expT 1 * ((3 * cT) ^ k * PowerSeries.C (1 / (k.factorial : ℚ)))) =
        expT 1 * ((PowerSeries.C 3 * cT) ^ k * cT) * PowerSeries.C (1 / (k.factorial : ℚ)) by
        simp [map_ofNat]; ring]
    have hterm (a α : ℚ) :
        PowerSeries.coeff (k + 1) (expT a * ((PowerSeries.C α * cT) ^ k * cT) *
          PowerSeries.C (1 / (k.factorial : ℚ))) = 4 * ((4 * α) ^ k / (k.factorial : ℚ)) := by
      have hmul : expT a * ((PowerSeries.C α * cT) ^ k * cT) =
          PowerSeries.C (α ^ k) * (expT a * cT ^ (k + 1)) := by
        rw [mul_pow, pow_succ, ← map_pow]; ring
      rw [hmul, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum :
          ∑ j ∈ Finset.range (k + 2),
            PowerSeries.coeff j (expT a) * PowerSeries.coeff (k + 1 - j) (cT ^ (k + 1)) =
          PowerSeries.coeff 0 (expT a) * PowerSeries.coeff (k + 1) (cT ^ (k + 1)) := by
        rw [Finset.sum_range_succ', Nat.sub_zero]
        rw [Finset.sum_eq_zero fun j _ ↦ ?_, zero_add]
        rw [coeff_pow_eq_zero_of_lt cT_coeff_zero (by omega), mul_zero]
      dsimp only
      rw [hsum, coeff_expT, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        coeff_self_pow cT_coeff_zero (k + 1), cT_coeff_one, mul_pow, pow_succ]
      ring
    rw [PowerSeries.coeff_ofNat_mul, map_sub, coeff_expT, coeff_expT, hterm 3 1, hterm 1 3]
    ring
  have hcosh_id :
      4 * (expT 4 - expT 12) =
        2 * (1 - expT 16) * PowerSeries.rescale 4 (PowerSeries.euler ℚ) := by
    have hce := congrArg (PowerSeries.rescale (4 : ℚ)) (PowerSeries.cosh_mul_euler ℚ)
    rw [map_mul, map_one, PowerSeries.cosh_def, map_mul, rescale_C_apply,
      Algebra.algebraMap_self, RingHom.id_apply, map_add, PowerSeries.evalNegHom,
      show PowerSeries.rescale (4 : ℚ) (PowerSeries.exp ℚ) = expT 4 from rfl,
      show PowerSeries.rescale (4 : ℚ) ((PowerSeries.rescale (-1 : ℚ)) (PowerSeries.exp ℚ)) =
          expT (-4) by
        ext m
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
          coeff_expT, Algebra.algebraMap_self, RingHom.id_apply, mul_one_div, mul_div_assoc',
          ← mul_pow]; norm_num] at hce
    have hscaled := congrArg (fun f ↦ 4 * expT 8 * (expT (-4) - expT 4) * f) hce
    have h48 : 4 * expT 8 * (expT (-4) - expT 4) *
        (PowerSeries.C (1 / 2 : ℚ) * (expT 4 + expT (-4))) = 2 * (1 - expT 16) := by
      have hC2 : PowerSeries.C (1 / 2 : ℚ) * (4 : QSeries) = 2 := by
        rw [← map_ofNat PowerSeries.C 4, ← map_mul]; norm_num [map_ofNat]
      calc _ = (PowerSeries.C (1 / 2 : ℚ) * 4) * expT 8 *
            (expT (-4) * expT (-4) - expT 4 * expT 4) := by ring
        _ = 2 * (expT 8 * expT (-8) - expT 8 * expT 8) := by
            rw [hC2, expT_add, expT_add]; norm_num; ring
        _ = 2 * (1 - expT 16) := by
            rw [expT_add, expT_add, show (8 + -8 : ℚ) = 0 by norm_num,
              show expT 0 = 1 by simp [expT]]; norm_num
    have hR2 : 4 * expT 8 * (expT (-4) - expT 4) * 1 = 4 * (expT 4 - expT 12) := by
      rw [mul_one, mul_sub, mul_assoc (4 : QSeries) (expT 8),
        mul_assoc (4 : QSeries) (expT 8), expT_add, expT_add]; norm_num; ring
    rw [← mul_assoc, h48, hR2] at hscaled; exact hscaled.symm
  rw [hslice_G, hslice_RHS, hcosh_id, mul_right_comm] at hslice_eq
  have h16_ne : (1 - expT 16 : QSeries) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0; simp [coeff_expT] at h1
  have hcoeff_n := congrArg (PowerSeries.coeff n) (mul_right_cancel₀ h16_ne hslice_eq)
  rw [coeff_diagSlice, map_sub, coeff_genA, coeff_genB, ← mul_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_euler,
    Algebra.algebraMap_self, RingHom.id_apply] at hcoeff_n
  have hAB :
      PowerSeries.coeff (n + 1) (seriesA n - seriesB n) =
        (∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℚ) *
          ((4 * (k : ℚ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℚ) + 1) ^ (n + 1))) /
          ((n + 1).factorial : ℚ) := by
    rw [seriesA, seriesB, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_expT, coeff_expT]; ring
  rw [hAB] at hcoeff_n
  have hfn : (n.factorial : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero n
  have hfn1 : ((n + 1).factorial : ℚ) ≠ 0 := mod_cast Nat.factorial_ne_zero (n + 1)
  have hQ :
      ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℚ) *
          ((4 * (k : ℚ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℚ) + 1) ^ (n + 1)) =
        (4 : ℚ) ^ (n + 1) * ((n + 1).factorial : ℚ) * (eulerNumber n / 2) := by
    field_simp [hfn, hfn1] at hcoeff_n; rw [hcoeff_n, pow_succ]; ring
  have hC := congrArg (Rat.cast (K := ℂ)) hQ
  push_cast at hC
  rw [DirichletCharacter.LFunction_chi4_neg_nat_eq_eulerNumber]; exact hC

/-- Real-valued top-power defect identity:
$\sum_{k=0}^n T(n, k)\bigl((4k + 3)^{n+1} - (4(n - k) + 1)^{n+1}\bigr) =
4^{n+1}(n + 1)!\,\frac{E_n}{2}$. -/
theorem eulerianT_top_power_defect_real (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (eulerianT n k : ℝ) *
        ((4 * (k : ℝ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1)) =
    (4 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) * ((eulerNumber n : ℝ) / 2) := by
  have hC := eulerianT_top_power_defect n
  rw [DirichletCharacter.LFunction_chi4_neg_nat_eq_eulerNumber] at hC
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, Finset.sum_congr rfl fun k _ ↦ by
      rw [show ((eulerianT n k : ℂ) *
          ((4 * (k : ℂ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℂ) + 1) ^ (n + 1))) =
          (((eulerianT n k : ℝ) * ((4 * (k : ℝ) + 3) ^ (n + 1) -
            (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1)) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re],
    show (4 : ℂ) ^ (n + 1) * ((n + 1).factorial : ℂ) * (((eulerNumber n : ℚ) : ℂ) / 2) =
      (((4 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) * ((eulerNumber n : ℝ) / 2) : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re] at hre
  exact hre

/-! ### Odd-n top power matching and level-(n + 1) shift -/

/-- Odd-$n$ top-power matching: for odd $n$,
$\sum_{k=0}^n (4k + 3)^{n+1} T(n, k) = \sum_{k=0}^n (4(n - k) + 1)^{n+1} T(n, k)$. -/
theorem eulerianT_top_power_odd {n : ℕ} (hn : Odd n) :
    ∑ k ∈ Finset.range (n + 1), (4 * (k : ℝ) + 3) ^ (n + 1) * (eulerianT n k : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1) * (eulerianT n k : ℝ) := by
  let S' : ℝ := 4 * ((n : ℝ) + 1)
  let c (r : ℕ) : ℝ := (Nat.choose (n + 1) r : ℝ) * S' ^ (n + 1 - r) * (-1 : ℝ) ^ r
  have heven : Even (n + 1) := hn.add_one
  have hexp_diff : ∀ x y : ℝ, x + y = S' →
      x ^ (n + 1) - y ^ (n + 1) = ∑ r ∈ Finset.range (n + 1), c r * y ^ r := by
    intro x y hxy
    have hx : x = S' - y := by linarith
    rw [hx, sub_eq_add_neg S' y, add_comm S' (-y), add_pow, Finset.sum_range_succ,
      Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one, neg_pow,
      heven.neg_one_pow, one_mul, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [neg_pow]; dsimp only [c]; ring
  let D : ℝ := ∑ k ∈ Finset.range (n + 1),
    (eulerianT n k : ℝ) * ((4 * (k : ℝ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1))
  have hD_pos : D = ∑ r ∈ Finset.range (n + 1), c r * ∑ k ∈ Finset.range (n + 1),
      (4 * ((n - k : ℕ) : ℝ) + 1) ^ r * (eulerianT n k : ℝ) := by
    dsimp only [D]
    rw [show ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) *
          ((4 * (k : ℝ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1)) =
        ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          (eulerianT n k : ℝ) * (c r * (4 * ((n - k : ℕ) : ℝ) + 1) ^ r) by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hexp_diff _ _ (by rw [Nat.cast_sub hkn]; dsimp only [S']; ring), Finset.mul_sum],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hD_neg : -D = ∑ r ∈ Finset.range (n + 1),
      c r * ∑ k ∈ Finset.range (n + 1), (4 * (k : ℝ) + 3) ^ r * (eulerianT n k : ℝ) := by
    dsimp only [D]; rw [← Finset.sum_neg_distrib]
    rw [show ∑ k ∈ Finset.range (n + 1), -((eulerianT n k : ℝ) *
          ((4 * (k : ℝ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1))) =
        ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          (eulerianT n k : ℝ) * (c r * (4 * (k : ℝ) + 3) ^ r) by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show -((eulerianT n k : ℝ) *
          ((4 * (k : ℝ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1))) =
          (eulerianT n k : ℝ) *
            ((4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1) - (4 * (k : ℝ) + 3) ^ (n + 1)) by ring,
        hexp_diff _ _ (by rw [Nat.cast_sub hkn]; dsimp only [S']; ring), Finset.mul_sum],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hD_opp : -D = ∑ r ∈ Finset.range (n + 1), c r * ∑ k ∈ Finset.range (n + 1),
      (4 * ((n - k : ℕ) : ℝ) + 1) ^ r * (eulerianT n k : ℝ) := by
    rw [hD_neg]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlow := congrArg (Nat.cast (R := ℝ))
      (eulerianT_low_power_sum_nat (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
    push_cast at hlow; rw [hlow]
  have hD0 : D = 0 := by linarith [hD_pos, hD_opp]
  rw [show D = (∑ k ∈ Finset.range (n + 1), (4 * (k : ℝ) + 3) ^ (n + 1) * (eulerianT n k : ℝ)) -
        ∑ k ∈ Finset.range (n + 1),
          (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1) * (eulerianT n k : ℝ) by
    dsimp only [D]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    at hD0
  exact sub_eq_zero.mp hD0

/-- Level-$(n + 1)$ shifted power-sum matching for all `m ≤ n + 1`:
$\sum_{k=0}^{n+1} (4k + 3)^m T(n + 1, k) = \sum_{k=0}^{n+1} (4(n - k) + 5)^m T(n + 1, k)$. -/
theorem eulerianT_top_power_shift {n m : ℕ} (hm : m ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 2), (4 * (k : ℝ) + 3) ^ m * (eulerianT (n + 1) k : ℝ) =
      ∑ k ∈ Finset.range (n + 2), (4 * ((n : ℝ) - k) + 5) ^ m * (eulerianT (n + 1) k : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (eulerianT_low_power_sum_int (n := n + 1) hm)
  push_cast at h
  refine h.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; push_cast; ring_nf

/-! ### Multiple-gamma quarter-integer expansion and rational tail cancellation -/

/-- Quarter-integer functional-equation expansion of $\log \Gamma_m(r / 4)$ for `1 ≤ m` and odd
`r`. -/
theorem multGamma_quarter_expansion :
    ∀ {r m : ℕ}, 1 ≤ m → Odd r →
      Real.log (Real.multGamma m ((r : ℝ) / 4)) =
        (∑ l ∈ Finset.Icc 1 m, ∑ b ∈ ({1, 3} : Finset ℕ),
          (feCoeff m r l b : ℝ) * Real.log (Real.multGamma l ((b : ℝ) / 4))) + feRem m r
  | r, m, hm, hr => by
    let S (N q : ℕ) : ℝ := ∑ l ∈ Finset.Icc 1 N, ∑ b ∈ ({1, 3} : Finset ℕ),
      (feCoeff N q l b : ℝ) * Real.log (Real.multGamma l ((b : ℝ) / 4))
    change Real.log (Real.multGamma m ((r : ℝ) / 4)) = S m r + feRem m r
    by_cases hr3 : r ≤ 3
    · have h13 : r = 1 ∨ r = 3 := by rcases hr with ⟨t, rfl⟩; omega
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [feRem_pivot _ hr3, add_zero]
      have hsplit : S (m' + 1) r = ∑ b ∈ ({1, 3} : Finset ℕ),
          (feCoeff (m' + 1) r (m' + 1) b : ℝ) *
            Real.log (Real.multGamma (m' + 1) ((b : ℝ) / 4)) := by
        dsimp only [S]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m' + 1), add_eq_right]
        refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have hlt : l < m' + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2
        rw [feCoeff_pivot m' hr3, ite_eq_right_iff.mpr (by omega), Int.cast_zero, zero_mul]
      rw [hsplit, Finset.sum_pair (by decide)]
      rcases h13 with rfl | rfl <;> simp [feCoeff_pivot]
    · have hr4 : 4 ≤ r := by omega
      have hodd' : Odd (r - 4) := by rcases hr with ⟨k, rfl⟩; exact ⟨k - 2, by omega⟩
      have hr'_pos : 0 < ((r - 4 : ℕ) : ℝ) / 4 := by
        have : 1 ≤ r - 4 := by rcases hr with ⟨k, rfl⟩; omega
        positivity
      have hr_eq : (r : ℝ) / 4 = ((r - 4 : ℕ) : ℝ) / 4 + 1 := by rw [Nat.cast_sub hr4]; ring
      rcases m with _ | m'
      · exact absurd hm (by decide)
      · cases m' with
        | zero =>
          rw [show Real.multGamma 1 ((r : ℝ) / 4) =
              (((r - 4 : ℕ) : ℝ) / 4) * Real.multGamma 1 (((r - 4 : ℕ) : ℝ) / 4) by
              rw [hr_eq, Real.multGamma_one, Real.multGamma_one, Real.Gamma_add_one hr'_pos.ne'],
            Real.log_mul hr'_pos.ne' (Real.multGamma_pos hr'_pos).ne',
            multGamma_quarter_expansion (r := r - 4) (m := 1) le_rfl hodd', feRem_one_step hr4,
            show S 1 r = S 1 (r - 4) from Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun b _ ↦ by rw [feCoeff_step 0 hr4, feCoeff_zero, sub_zero]]
          ring
        | succ m'' =>
          rw [show Real.multGamma (m'' + 2) ((r : ℝ) / 4) =
              Real.multGamma (m'' + 2) (((r - 4 : ℕ) : ℝ) / 4) /
                Real.multGamma (m'' + 1) (((r - 4 : ℕ) : ℝ) / 4) by
              rw [hr_eq]; exact Real.multGamma_succ_add_one (by omega : 1 ≤ m'' + 1) hr'_pos,
            Real.log_div (Real.multGamma_pos hr'_pos).ne' (Real.multGamma_pos hr'_pos).ne',
            multGamma_quarter_expansion (r := r - 4) (m := m'' + 2) (by omega) hodd',
            multGamma_quarter_expansion (r := r - 4) (m := m'' + 1) (by omega) hodd',
            feRem_step m'' hr4]
          have htop : S (m'' + 2) r = S (m'' + 2) (r - 4) - S (m'' + 1) (r - 4) := by
            dsimp only [S]
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m'' + 2),
              Finset.sum_Icc_succ_top (by omega : 1 ≤ m'' + 2)]
            have hleft :
                ∑ l ∈ Finset.Icc 1 (m'' + 1), ∑ b ∈ ({1, 3} : Finset ℕ),
                  (feCoeff (m'' + 2) r l b : ℝ) * Real.log (Real.multGamma l ((b : ℝ) / 4)) =
                (∑ l ∈ Finset.Icc 1 (m'' + 1), ∑ b ∈ ({1, 3} : Finset ℕ),
                    (feCoeff (m'' + 2) (r - 4) l b : ℝ) *
                      Real.log (Real.multGamma l ((b : ℝ) / 4))) -
                  ∑ l ∈ Finset.Icc 1 (m'' + 1), ∑ b ∈ ({1, 3} : Finset ℕ),
                    (feCoeff (m'' + 1) (r - 4) l b : ℝ) *
                      Real.log (Real.multGamma l ((b : ℝ) / 4)) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun b _ ↦ by
                rw [feCoeff_step (m'' + 1) hr4, Int.cast_sub, sub_mul]
            rw [hleft, show ∑ b ∈ ({1, 3} : Finset ℕ),
                  (feCoeff (m'' + 2) r (m'' + 2) b : ℝ) *
                    Real.log (Real.multGamma (m'' + 2) ((b : ℝ) / 4)) =
                ∑ b ∈ ({1, 3} : Finset ℕ),
                  (feCoeff (m'' + 2) (r - 4) (m'' + 2) b : ℝ) *
                    Real.log (Real.multGamma (m'' + 2) ((b : ℝ) / 4)) from
              Finset.sum_congr rfl fun b _ ↦ by
                rw [feCoeff_step (m'' + 1) hr4,
                  feCoeff_eq_zero_of_lt (Nat.lt_succ_self (m'' + 1)), sub_zero]]
            ring
          rw [htop]; ring
termination_by r => r
decreasing_by all_goals omega

private lemma sum_range_choose_reflect (t m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range t, Nat.choose (t - j - 1) (m - 1) = Nat.choose t m := by
  induction t with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.choose_eq_zero_of_lt hm]
  | succ t ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_cancel,
      show ∑ j ∈ Finset.range t, Nat.choose (t + 1 - (j + 1) - 1) (m - 1) =
        ∑ j ∈ Finset.range t, Nat.choose (t - j - 1) (m - 1) from
        Finset.sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ], ih]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_sub_one, Nat.choose_succ_succ, add_comm]

private lemma feRem_eq_sum_log_div :
    ∀ {m b : ℕ}, 1 ≤ m → (b = 1 ∨ b = 3) → ∀ t : ℕ,
      feRem m (b + 4 * t) =
        (-1 : ℝ) ^ (m - 1) *
          ∑ j ∈ Finset.range t,
            (Nat.choose (t - j - 1) (m - 1) : ℝ) * Real.log (((b : ℝ) + 4 * (j : ℝ)) / 4)
  | 1, b, _, hb, 0 => by rw [mul_zero, feRem_pivot 1 (by omega)]; simp
  | 1, b, _, hb, t + 1 => by
    rw [show b + 4 * (t + 1) = b + 4 * t + 4 by ring, feRem_one_step (by omega),
      Nat.add_sub_cancel, feRem_eq_sum_log_div le_rfl hb t, Nat.sub_self, pow_zero, one_mul,
      Finset.sum_range_succ, show t + 1 - t - 1 = 0 by omega, Nat.choose_zero_right, Nat.cast_one,
      one_mul, show ∑ j ∈ Finset.range t, (Nat.choose (t + 1 - j - 1) 0 : ℝ) *
        Real.log (((b : ℝ) + 4 * (j : ℝ)) / 4) =
        ∑ j ∈ Finset.range t, (Nat.choose (t - j - 1) 0 : ℝ) *
          Real.log (((b : ℝ) + 4 * (j : ℝ)) / 4) from Finset.sum_congr rfl fun j _ ↦ by simp]
    push_cast; ring_nf
  | m + 2, b, _, hb, 0 => by rw [mul_zero, feRem_pivot (m + 2) (by omega)]; simp
  | m + 2, b, _, hb, t + 1 => by
    rw [show b + 4 * (t + 1) = b + 4 * t + 4 by ring, feRem_step m (by omega),
      Nat.add_sub_cancel, feRem_eq_sum_log_div (by omega) hb t,
      feRem_eq_sum_log_div (by omega) hb t, show m + 2 - 1 = m + 1 by omega,
      show m + 1 - 1 = m by omega, pow_succ (-1 : ℝ) m, Finset.sum_range_succ,
      show t + 1 - t - 1 = 0 by omega, Nat.choose_eq_zero_of_lt (Nat.succ_pos m), Nat.cast_zero,
      zero_mul, add_zero]
    have hpas :
        (∑ j ∈ Finset.range t, (Nat.choose (t - j - 1) (m + 1) : ℝ) *
            Real.log (((b : ℝ) + 4 * (j : ℝ)) / 4)) +
          (∑ j ∈ Finset.range t, (Nat.choose (t - j - 1) m : ℝ) *
            Real.log (((b : ℝ) + 4 * (j : ℝ)) / 4)) =
        ∑ j ∈ Finset.range t, (Nat.choose (t + 1 - j - 1) (m + 1) : ℝ) *
          Real.log (((b : ℝ) + 4 * (j : ℝ)) / 4) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j < t := Finset.mem_range.mp hj
      rw [show t + 1 - j - 1 = (t - j - 1) + 1 by omega, Nat.choose_succ_succ (t - j - 1) m]
      push_cast; ring
    linear_combination (-1 : ℝ) ^ m * -1 * hpas

/-- Closed form for the elementary logarithmic remainder $R_{m, b + 4t}$ in terms of $\log 2$ and
$\log(b + 4j)$. -/
theorem feRem_closed_form {m b : ℕ} (hm : 1 ≤ m) (hb : b = 1 ∨ b = 3) (t : ℕ) :
    feRem m (b + 4 * t) =
      (-1 : ℝ) ^ m * (2 * (Nat.choose t m : ℝ) * Real.log 2) +
        (-1 : ℝ) ^ (m + 1) *
          ∑ j ∈ Finset.range t,
            (Nat.choose (t - j - 1) (m - 1) : ℝ) * Real.log ((b : ℝ) + 4 * (j : ℝ)) := by
  rw [feRem_eq_sum_log_div hm hb t]
  have hbpos : (0 : ℝ) < (b : ℝ) := by rcases hb with rfl | rfl <;> norm_num
  have hlog : ∀ j ∈ Finset.range t,
      Real.log (((b : ℝ) + 4 * (j : ℝ)) / 4) =
        Real.log ((b : ℝ) + 4 * (j : ℝ)) - 2 * Real.log 2 := fun j _ ↦ by
    rw [Real.log_div (by positivity) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow]; norm_num
  have hsum :
      ∑ j ∈ Finset.range t,
        (Nat.choose (t - j - 1) (m - 1) : ℝ) * Real.log (((b : ℝ) + 4 * (j : ℝ)) / 4) =
      (∑ j ∈ Finset.range t,
          (Nat.choose (t - j - 1) (m - 1) : ℝ) * Real.log ((b : ℝ) + 4 * (j : ℝ))) -
        2 * Real.log 2 * (Nat.choose t m : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hlog j hj, mul_sub], Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have hch := congrArg (Nat.cast (R := ℝ)) (sum_range_choose_reflect t m hm)
    push_cast at hch; rw [hch]; ring
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [hsum, Nat.succ_sub_one, pow_succ (-1 : ℝ) m', pow_succ (-1 : ℝ) (m' + 1)]; ring

/-- Vanishing of `feRem m r` whenever `r < 4 * m`. -/
theorem feRem_eq_zero_of_le : ∀ {m r : ℕ}, r < 4 * m → feRem m r = 0
  | 0, _, hr => absurd hr (by omega)
  | 1, r, hr => feRem_pivot 1 (by omega)
  | m + 2, r, hr => by
    by_cases hr3 : r ≤ 3
    · exact feRem_pivot (m + 2) hr3
    · rw [feRem_step m (by omega), feRem_eq_zero_of_le (m := m + 2) (by omega),
        feRem_eq_zero_of_le (m := m + 1) (by omega), sub_zero]
termination_by _ r => r

/-- Rational tail cancellation in the template expansion:
$\sum_{k=0}^n T(n, k)\bigl(R_{n+1, 4(n-k)+1} - R_{n+1, 4k+3}\bigr) = 0$. -/
theorem rational_tail_cancellation (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (eulerianT n k : ℝ) *
        (feRem (n + 1) (4 * (n - k) + 1) - feRem (n + 1) (4 * k + 3)) = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [feRem_eq_zero_of_le (m := n + 1) (by omega),
    feRem_eq_zero_of_le (m := n + 1) (by omega), sub_zero, mul_zero]

/-! ### Closed forms for functional-equation and expansion coefficients -/

/-- Vanishing of `feCoeff m r l b` when `r % 4 ≠ b` for `b ∈ {1, 3}`. -/
theorem feCoeff_eq_zero_of_not_modEq :
    ∀ (m r l b : ℕ), (b = 1 ∨ b = 3) → r % 4 ≠ b → feCoeff m r l b = 0
  | 0, _, _, _, _, _ => feCoeff_zero _ _ _
  | m + 1, r, l, b, hb, hmod => by
    by_cases hr3 : r ≤ 3
    · have hrb : r ≠ b := by have : r % 4 = r := Nat.mod_eq_of_lt (by omega); omega
      rw [feCoeff_pivot m hr3, ite_eq_right_iff.mpr (by tauto)]
    · have hmod' : (r - 4) % 4 ≠ b := by omega
      rw [feCoeff_step m (by omega), feCoeff_eq_zero_of_not_modEq (m + 1) (r - 4) l b hb hmod',
        feCoeff_eq_zero_of_not_modEq m (r - 4) l b hb hmod', sub_zero]
termination_by _ r _ _ => r

/-- Closed form for `feCoeff m (b + 4 * t) l b`:
$A_{m, b + 4t}(\ell, b) = (-1)^{m - \ell} \binom{t}{m - \ell}$. -/
theorem feCoeff_closed_form :
    ∀ {m b l : ℕ}, 1 ≤ m → (b = 1 ∨ b = 3) → 1 ≤ l → l ≤ m → ∀ t : ℕ,
      feCoeff m (b + 4 * t) l b = (-1 : ℤ) ^ (m - l) * ((Nat.choose t (m - l) : ℕ) : ℤ)
  | m + 1, b, l, _, hb, hl1, hlm, 0 => by
    rw [mul_zero, add_zero, feCoeff_pivot m (by rcases hb with rfl | rfl <;> omega)]
    by_cases hlm_eq : l = m + 1
    · subst hlm_eq; simp [hb]
    · have hgt : 0 < m + 1 - l := by omega
      rw [ite_eq_right_iff.mpr (by omega), Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  | m + 1, b, l, _, hb, hl1, hlm, t + 1 => by
    rw [feCoeff_step m (by omega), show b + 4 * (t + 1) - 4 = b + 4 * t by omega]
    cases m with
    | zero =>
      obtain rfl : l = 1 := by omega
      rw [feCoeff_zero, sub_zero, feCoeff_closed_form (m := 1) le_rfl hb le_rfl le_rfl t]; simp
    | succ m' =>
      by_cases htop : l = m' + 2
      · subst htop
        rw [feCoeff_eq_zero_of_lt (Nat.lt_succ_self _), sub_zero,
          feCoeff_closed_form (m := m' + 2) (by omega) hb hl1 le_rfl t]; simp
      · rw [feCoeff_closed_form (m := m' + 2) (by omega) hb hl1 hlm t,
          feCoeff_closed_form (m := m' + 1) (by omega) hb hl1 (by omega) t,
          show m' + 2 - l = (m' + 1 - l) + 1 by omega, pow_succ (-1 : ℤ) (m' + 1 - l),
          Nat.choose_succ_succ t (m' + 1 - l)]
        push_cast; ring

/-- Quarter-integer basis expansion of the finite gamma template $\mathcal{S}_n$:
$\mathcal{S}_n = \sum_{\ell=1}^{n+1} \sum_{b \in \{1, 3\}}
E_{\ell, b}(n) \log\Gamma_\ell(b/4)$. -/
theorem finiteTemplate_eq_expansionCoeff (n : ℕ) :
    finiteTemplate n =
      ∑ l ∈ Finset.Icc 1 (n + 1), ∑ b ∈ ({1, 3} : Finset ℕ),
        (expansionCoeff l b n : ℝ) * Real.log (Real.multGamma l ((b : ℝ) / 4)) := by
  rw [finiteTemplate_apply]
  let Tsum (q : ℕ) : ℝ := ∑ l ∈ Finset.Icc 1 (n + 1), ∑ b ∈ ({1, 3} : Finset ℕ),
    (feCoeff (n + 1) q l b : ℝ) * Real.log (Real.multGamma l ((b : ℝ) / 4))
  have hexpand :
      ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) *
          (Real.log (Real.multGamma (n + 1) (vSlot n k)) -
            Real.log (Real.multGamma (n + 1) (uSlot k))) =
        (∑ k ∈ Finset.range (n + 1),
          (eulerianT n k : ℝ) * (Tsum (4 * (n - k) + 1) - Tsum (4 * k + 3))) +
        ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) *
          (feRem (n + 1) (4 * (n - k) + 1) - feRem (n + 1) (4 * k + 3)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show vSlot n k = (((4 * (n - k) + 1 : ℕ) : ℝ) / 4) by
        rw [vSlot_eq_of_le hkn]; push_cast; rfl,
      show uSlot k = (((4 * k + 3 : ℕ) : ℝ) / 4) by rw [uSlot_apply]; push_cast; rfl,
      multGamma_quarter_expansion (m := n + 1) (r := 4 * (n - k) + 1)
        (Nat.succ_pos n) ⟨2 * (n - k), by omega⟩,
      multGamma_quarter_expansion (m := n + 1) (r := 4 * k + 3)
        (Nat.succ_pos n) ⟨2 * k + 1, by omega⟩]
    dsimp only [Tsum]; ring
  rw [hexpand, rational_tail_cancellation, add_zero]
  have hswap :
      ∑ k ∈ Finset.range (n + 1),
          (eulerianT n k : ℝ) * (Tsum (4 * (n - k) + 1) - Tsum (4 * k + 3)) =
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.Icc 1 (n + 1), ∑ b ∈ ({1, 3} : Finset ℕ),
          ((eulerianT n k : ℝ) *
            ((feCoeff (n + 1) (4 * (n - k) + 1) l b : ℝ) -
              (feCoeff (n + 1) (4 * k + 3) l b : ℝ))) *
            Real.log (Real.multGamma l ((b : ℝ) / 4)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Tsum]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [expansionCoeff_apply, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl

/-- Binomial form of $E_{\ell, 1}(n)$ for `1 ≤ l ≤ n + 1`:
$E_{\ell, 1}(n) = (-1)^{n + 1 - \ell} \sum_{k=0}^n T(n, k) \binom{n - k}{n + 1 - \ell}$. -/
theorem expansionCoeff_one_eq_binomial {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1) :
    expansionCoeff l 1 n =
      (-1 : ℤ) ^ (n + 1 - l) *
        ∑ k ∈ Finset.range (n + 1),
          (eulerianT n k : ℤ) * (Nat.choose (n - k) (n + 1 - l) : ℤ) := by
  rw [expansionCoeff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [feCoeff_eq_zero_of_not_modEq (n + 1) (4 * k + 3) l 1 (Or.inl rfl) (by omega), sub_zero,
    show 4 * (n - k) + 1 = 1 + 4 * (n - k) by ring,
    feCoeff_closed_form (Nat.succ_pos n) (Or.inl rfl) hl1 hln (n - k)]
  ring

/-- Binomial form of $E_{\ell, 3}(n)$ for `1 ≤ l ≤ n + 1`:
$E_{\ell, 3}(n) = (-1)^{n + 2 - \ell} \sum_{k=0}^n T(n, k) \binom{k}{n + 1 - \ell}$. -/
theorem expansionCoeff_three_eq_binomial {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1) :
    expansionCoeff l 3 n =
      (-1 : ℤ) ^ (n + 2 - l) *
        ∑ k ∈ Finset.range (n + 1),
          (eulerianT n k : ℤ) * (Nat.choose k (n + 1 - l) : ℤ) := by
  rw [expansionCoeff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [feCoeff_eq_zero_of_not_modEq (n + 1) (4 * (n - k) + 1) l 3 (Or.inr rfl) (by omega),
    zero_sub, show 4 * k + 3 = 3 + 4 * k by ring,
    feCoeff_closed_form (Nat.succ_pos n) (Or.inr rfl) hl1 hln k,
    show n + 2 - l = (n + 1 - l) + 1 by omega, pow_succ]
  ring

end Papers.arxiv_2608_29741
