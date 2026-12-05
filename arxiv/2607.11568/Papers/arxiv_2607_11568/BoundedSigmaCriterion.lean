module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, Błażej Żmija, "Submultiplicative Polynomials in Combinatorics", arXiv:2607.11568,
   https://arxiv.org/abs/2607.11568. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import Papers.arxiv_2607_11568.GeneralCriterion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Bounded-Sigma Submultiplicativity Criterion and k-Regular Colored Partitions

This module formalizes Section 1 (`thm:main 2`, the sufficient small-index criterion, and
$k$-regular $r$-colored partitions) and Section 5 (the $A$-partition motivation and proof of the
bounded-sigma submultiplicativity theorem) of Krystian Gajdzica, Bernhard Heim, Markus Neuhauser,
and Błażej Żmija, *Submultiplicative Polynomials in Combinatorics* (`arXiv:2607.11568`).

## Main declarations

* **Logarithmic divisor bound**:
  `Combinatorics.sigma_one_le_mul_one_add_log`: classical bound
  $\sigma(n) \le n (1 + \log n)$ for $1 \le n$.
* **Subset-restricted divisor sums and $A$-partitions**:
  `Combinatorics.subsetDivisorSum`, `Combinatorics.subsetDivisorSum_def`,
  `Combinatorics.subsetDivisorSum_zero`, `Combinatorics.subsetDivisorSum_one`,
  `Combinatorics.subsetDivisorSum_univ`, `Combinatorics.subsetDivisorSum_empty`,
  `Combinatorics.subsetDivisorSum_eq_sum_filter`,
  `Combinatorics.subsetDivisorSum_one_of_mem`, `Combinatorics.one_le_subsetDivisorSum`,
  `Combinatorics.subsetDivisorSum_le_sigma`,
  `Combinatorics.mul_weightedPartitionCountOn_const_one_eq_sum_Icc`,
  `Combinatorics.eval_one_darcaisPoly_weightedDivisorSum`,
  `Combinatorics.eval_one_darcaisPoly_subsetDivisorSum`.
* **Binomial-vs-logarithmic bounds and small-index criterion**:
  `Combinatorics.SatisfiesSmallSigmaConditions`,
  `Combinatorics.satisfiesSmallSigmaConditions_def`,
  `Combinatorics.satisfiesSmallSigmaConditions_iff`,
  `Combinatorics.choose_add_two_ge_max_sigma`,
  `Combinatorics.two_mul_one_add_log_le_choose_add_two`,
  `Combinatorics.two_mul_one_add_log_le_choose_add_three`,
  `Combinatorics.satisfiesSmallSigmaConditions_of_two_ge_two_or`.
* **Bounded-sigma submultiplicativity theorems**:
  `Combinatorics.darcaisPoly_submultiplicative_of_le_sigma_ge_three`,
  `Combinatorics.darcaisPoly_submultiplicative_of_le_sigma_ge_four`,
  `Combinatorics.darcaisPoly_subsetDivisorSum_submultiplicative_ge_four`.
* **$k$-regular $r$-colored partitions**:
  `Combinatorics.kRegularWeight`, `Combinatorics.kRegularWeight_def`,
  `Combinatorics.kRegularWeight_zero`, `Combinatorics.kRegularWeight_eq_subsetDivisorSum`,
  `Combinatorics.kRegularWeight_one`, `Combinatorics.one_le_kRegularWeight`,
  `Combinatorics.kRegularWeight_le_sigma`,
  `Combinatorics.satisfiesSmallSigmaConditions_kRegularWeight`,
  `Combinatorics.eval_natCast_darcaisPoly_kRegularWeight`,
  `Combinatorics.eval_natCast_darcaisPoly_kRegularWeight_eq_card`,
  `Combinatorics.eval_natCast_darcaisPoly_kRegularWeight_eq_weightedPartitionCountOn`,
  `Combinatorics.darcaisPoly_kRegularWeight_submultiplicative`,
  `Combinatorics.kRegularColoredPartition_submultiplicative`,
  `Combinatorics.kRegularColoredPartition_card_mul_le`,
  `Combinatorics.kRegularWeightedPartitionCount_mul_le`,
  `Combinatorics.kRegularWeightedPartitionCountOn_mul_le`.

## Source correspondence

`GHNZ_09072026.tex`:

* Section 1, Theorem 1.2 (`\label{thm:main 2}`, Eq. `\eqref{condition3}`,
  `\eqref{submultiplicative}`, lines 207–227) and Section 5 (lines 736–788):
  `Combinatorics.sigma_one_le_mul_one_add_log`, `Combinatorics.SatisfiesSmallSigmaConditions`,
  `Combinatorics.choose_add_two_ge_max_sigma`,
  `Combinatorics.two_mul_one_add_log_le_choose_add_two`,
  `Combinatorics.two_mul_one_add_log_le_choose_add_three`,
  `Combinatorics.darcaisPoly_submultiplicative_of_le_sigma_ge_three`,
  `Combinatorics.darcaisPoly_submultiplicative_of_le_sigma_ge_four`.
* Section 1, Remark 1.3 (lines 229–238):
  `Combinatorics.satisfiesSmallSigmaConditions_of_two_ge_two_or`.
* Section 1, $k$-regular $r$-colored partitions (lines 240–241):
  `Combinatorics.kRegularWeight`, `Combinatorics.kRegularWeight_eq_subsetDivisorSum`,
  `Combinatorics.satisfiesSmallSigmaConditions_kRegularWeight`,
  `Combinatorics.eval_natCast_darcaisPoly_kRegularWeight`,
  `Combinatorics.eval_natCast_darcaisPoly_kRegularWeight_eq_card`,
  `Combinatorics.darcaisPoly_kRegularWeight_submultiplicative`,
  `Combinatorics.kRegularColoredPartition_submultiplicative`,
  `Combinatorics.kRegularWeightedPartitionCount_mul_le`.
* Section 5, Remark 5.1 ($A$-partitions, lines 724–734):
  `Combinatorics.subsetDivisorSum`,
  `Combinatorics.mul_weightedPartitionCountOn_const_one_eq_sum_Icc`,
  `Combinatorics.eval_one_darcaisPoly_subsetDivisorSum`,
  `Combinatorics.one_le_subsetDivisorSum`, `Combinatorics.subsetDivisorSum_le_sigma`.

-/

@[expose] public section

open Finset Polynomial
open scoped Nat

namespace Papers.«arxiv_2607_11568»

open Combinatorics

/-! ### Classic Logarithmic Divisor Bound -/

section SigmaLogBound

/-- Classical logarithmic upper bound on the sum-of-divisors function: for every `1 ≤ n`,
`σ₁(n) ≤ n * (1 + log n)`. -/
theorem sigma_one_le_mul_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have hsum_eq : (ArithmeticFunction.sigma 1 n : ℝ) =
      (n : ℝ) * ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
    rw [ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    rw [pow_one, Nat.cast_div hd_dvd hd_ne, div_eq_mul_inv]
  have hsum_le : ∑ d ∈ n.divisors, (d : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
    have hsub_le : ∑ d ∈ n.divisors, (d : ℝ)⁻¹ ≤ ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hharm : (∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹) = (harmonic n : ℝ) := by
      simp [harmonic_eq_sum_Icc]
    exact hsub_le.trans (hharm ▸ harmonic_le_one_add_log n)
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left hsum_le hn_pos.le

private lemma sigma_one_add_le_two_mul_one_add_log {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 n) :
    (ArithmeticFunction.sigma 1 (n + k) : ℝ) ≤ 2 * (n : ℝ) * (1 + Real.log (2 * (n : ℝ))) := by
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hsig := sigma_one_le_mul_one_add_log (by omega : 1 ≤ n + k)
  have hcast_le : ((n + k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (by omega : n + k ≤ 2 * n)
  have hlog_nn : 0 ≤ 1 + Real.log ((n + k : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + k)
    linarith [Real.log_nonneg h1]
  have hlog_le : Real.log ((n + k : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    refine Real.log_le_log (by positivity) hcast_le
  exact hsig.trans (mul_le_mul hcast_le (by linarith) hlog_nn (by positivity))

end SigmaLogBound

/-! ### Subset-Restricted Divisor Sums and `A`-Partitions -/

section SubsetDivisorSum

/-- The `A`-restricted divisor sum `σ_A(k) = ∑_{d ∣ k, d ∈ A} d`, defined via
`weightedDivisorSum (A.indicator (fun _ ↦ 1)) k` without requiring `[DecidablePred (· ∈ A)]`. -/
noncomputable def subsetDivisorSum (A : Set ℕ) (k : ℕ) : ℕ :=
  weightedDivisorSum (A.indicator (fun _ ↦ 1)) k

/-- Definitional expansion of `subsetDivisorSum`. -/
theorem subsetDivisorSum_def (A : Set ℕ) (k : ℕ) :
    subsetDivisorSum A k = weightedDivisorSum (A.indicator (fun _ ↦ 1)) k :=
  rfl

/-- At `k = 0`, `subsetDivisorSum A 0 = 0`. -/
@[simp, grind =]
theorem subsetDivisorSum_zero (A : Set ℕ) : subsetDivisorSum A 0 = 0 :=
  weightedDivisorSum_zero _

/-- At `k = 1`, `subsetDivisorSum A 1 = A.indicator (fun _ ↦ 1) 1`. -/
@[simp, grind =]
theorem subsetDivisorSum_one (A : Set ℕ) : subsetDivisorSum A 1 = A.indicator (fun _ ↦ 1) 1 :=
  weightedDivisorSum_one _

/-- Over `Set.univ`, `subsetDivisorSum Set.univ k` agrees with `ArithmeticFunction.sigma 1 k`. -/
@[simp]
theorem subsetDivisorSum_univ (k : ℕ) :
    subsetDivisorSum Set.univ k = ArithmeticFunction.sigma 1 k := by
  rw [subsetDivisorSum_def, Set.indicator_univ]
  simpa using weightedDivisorSum_pow_pred le_rfl k

/-- Over `∅`, `subsetDivisorSum ∅ k = 0`. -/
@[simp]
theorem subsetDivisorSum_empty (k : ℕ) : subsetDivisorSum ∅ k = 0 := by
  rw [subsetDivisorSum_def, Set.indicator_empty, weightedDivisorSum_zero_fun]

/-- Explicit filtered divisor-sum expression for `subsetDivisorSum` given a decidable membership
instance. -/
theorem subsetDivisorSum_eq_sum_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (k : ℕ) :
    subsetDivisorSum A k = ∑ d ∈ k.divisors.filter (· ∈ A), d := by
  rw [subsetDivisorSum_def, weightedDivisorSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : d ∈ A
  · simp [hd]
  · simp [hd]

/-- When `1 ∈ A`, `subsetDivisorSum A 1 = 1`. -/
theorem subsetDivisorSum_one_of_mem {A : Set ℕ} (h1 : 1 ∈ A) : subsetDivisorSum A 1 = 1 := by
  rw [subsetDivisorSum_one, Set.indicator_of_mem h1]

/-- When `1 ∈ A` and `1 ≤ n`, `1 ≤ subsetDivisorSum A n`. -/
theorem one_le_subsetDivisorSum {A : Set ℕ} (h1 : 1 ∈ A) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ subsetDivisorSum A n := by
  classical
  rw [subsetDivisorSum_eq_sum_filter]
  have hmem : 1 ∈ n.divisors.filter (· ∈ A) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), h1⟩
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hmem

/-- Every subset-restricted divisor sum is bounded above by `ArithmeticFunction.sigma 1 n`. -/
theorem subsetDivisorSum_le_sigma (A : Set ℕ) (n : ℕ) :
    subsetDivisorSum A n ≤ ArithmeticFunction.sigma 1 n := by
  rw [subsetDivisorSum_def, ← weightedDivisorSum_pow_pred le_rfl n]
  refine weightedDivisorSum_mono fun d _ ↦ ?_
  classical
  by_cases hd : d ∈ A
  · simp [Set.indicator_of_mem hd]
  · simp [Set.indicator_of_notMem hd]

/-- Euler-type recurrence for `A`-partitions:
`n * p_A(n) = ∑ j ∈ Finset.Icc 1 n, σ_A(j) * p_A(n - j)`. -/
theorem mul_weightedPartitionCountOn_const_one_eq_sum_Icc (A : Set ℕ) (n : ℕ) :
    n * weightedPartitionCountOn A (fun _ ↦ 1) n =
      ∑ j ∈ Finset.Icc 1 n,
        subsetDivisorSum A j * weightedPartitionCountOn A (fun _ ↦ 1) (n - j) := by
  rw [weightedPartitionCountOn_def, mul_weightedPartitionCount_eq_sum_Icc]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [subsetDivisorSum_def, weightedPartitionCountOn_def]

/-- Evaluating the generalized D'Arcais polynomial associated with `weightedDivisorSum α` at `1`
recovers `weightedPartitionCount α n`. -/
theorem eval_one_darcaisPoly_weightedDivisorSum (α : ℕ → ℕ) (n : ℕ) :
    (darcaisPoly (fun k ↦ (weightedDivisorSum α k : ℝ)) n).eval 1 =
      (weightedPartitionCount α n : ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [darcaisPoly_succ, eval_mul, eval_mul, eval_C, eval_X, eval_finsetSum, mul_one,
        eq_ratCast]
      push_cast
      have hsum : ∑ k ∈ Finset.Icc 1 (m + 1),
          (C (weightedDivisorSum α k : ℝ) *
            darcaisPoly (fun j ↦ (weightedDivisorSum α j : ℝ)) (m + 1 - k)).eval 1 =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (weightedDivisorSum α k : ℝ) * (weightedPartitionCount α (m + 1 - k) : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [eval_mul, eval_C, ih (m + 1 - k) (by omega)]
      have hrec : ((m : ℝ) + 1) * (weightedPartitionCount α (m + 1) : ℝ) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (weightedDivisorSum α k : ℝ) * (weightedPartitionCount α (m + 1 - k) : ℝ) := by
        have hnat := congrArg (Nat.cast (R := ℝ)) (mul_weightedPartitionCount_eq_sum_Icc α (m + 1))
        push_cast at hnat
        exact hnat
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [hsum, ← hrec, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]

private lemma eval_natCast_darcaisPoly_weightedDivisorSum_real (α : ℕ → ℕ) (r n : ℕ) :
    (darcaisPoly (fun k ↦ (weightedDivisorSum α k : ℝ)) n).eval (r : ℝ) =
      (weightedPartitionCount (fun m ↦ r * α m) n : ℝ) := by
  rw [← mul_one (r : ℝ), ← eval_darcaisPoly_smul]
  have hcongr : darcaisPoly (fun k ↦ (r : ℝ) * (weightedDivisorSum α k : ℝ)) n =
      darcaisPoly (fun k ↦ (weightedDivisorSum (fun m ↦ r * α m) k : ℝ)) n := by
    refine darcaisPoly_congr fun k _ ↦ ?_
    rw [weightedDivisorSum_def, weightedDivisorSum_def, Nat.cast_sum, Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by push_cast; ring
  rw [hcongr, eval_one_darcaisPoly_weightedDivisorSum]

/-- Evaluating the generalized D'Arcais polynomial associated with `subsetDivisorSum A` at `1`
recovers the `A`-partition count `weightedPartitionCountOn A (fun _ ↦ 1) n`. -/
theorem eval_one_darcaisPoly_subsetDivisorSum (A : Set ℕ) (n : ℕ) :
    (darcaisPoly (fun k ↦ (subsetDivisorSum A k : ℝ)) n).eval 1 =
      (weightedPartitionCountOn A (fun _ ↦ 1) n : ℝ) := by
  rw [weightedPartitionCountOn_def, ← eval_one_darcaisPoly_weightedDivisorSum]
  exact congrArg (fun p : ℝ[X] ↦ p.eval 1)
    (darcaisPoly_congr fun k _ ↦ by rw [subsetDivisorSum_def])

end SubsetDivisorSum

/-! ### Small-Index Conditions, Binomial-Logarithmic Bounds, and Main Criterion -/

section BoundedSigmaTheorem

/-- Small-index conditions `2 * g 4 ≤ 3 * g 2 * (g 2 + 3)` and
`2 * g 6 ≤ g 3 * (2 * g 3 + 9 * g 2 + 9)` ensuring submultiplicativity of `P_n^g(x)` down to
`x ≥ 3` when `1 ≤ g n ≤ σ(n)`. -/
def SatisfiesSmallSigmaConditions (g : ℕ → ℝ) : Prop :=
  2 * g 4 ≤ 3 * g 2 * (g 2 + 3) ∧ 2 * g 6 ≤ g 3 * (2 * g 3 + 9 * g 2 + 9)

/-- Definitional expansion of `SatisfiesSmallSigmaConditions`. -/
theorem satisfiesSmallSigmaConditions_def (g : ℕ → ℝ) :
    SatisfiesSmallSigmaConditions g =
      (2 * g 4 ≤ 3 * g 2 * (g 2 + 3) ∧ 2 * g 6 ≤ g 3 * (2 * g 3 + 9 * g 2 + 9)) :=
  rfl

/-- Logical unfolding of `SatisfiesSmallSigmaConditions`. -/
@[simp, grind =]
theorem satisfiesSmallSigmaConditions_iff (g : ℕ → ℝ) :
    SatisfiesSmallSigmaConditions g ↔
      2 * g 4 ≤ 3 * g 2 * (g 2 + 3) ∧ 2 * g 6 ≤ g 3 * (2 * g 3 + 9 * g 2 + 9) :=
  Iff.rfl

/-- Finite verification for `1 ≤ n ≤ 14` excluding `n = 2, 3`: for every `1 ≤ k ≤ n`,
`σ₁(n + k) ≤ (n + 2).choose 2`. -/
theorem choose_add_two_ge_max_sigma {n k : ℕ} (hn : n ∈ Finset.Icc 1 14)
    (hn2 : n ≠ 2) (hn3 : n ≠ 3) (hk : k ∈ Finset.Icc 1 n) :
    ArithmeticFunction.sigma 1 (n + k) ≤ (n + 2).choose 2 := by
  have hfin : ∀ m ∈ Finset.Icc 1 14, m ≠ 2 → m ≠ 3 → ∀ j ∈ Finset.Icc 1 m,
      ArithmeticFunction.sigma 1 (m + j) ≤ (m + 2).choose 2 := by
    decide
  exact hfin n hn hn2 hn3 k hk

/-- Elementary inequality `2 * n * (1 + log (2 * n)) ≤ (n + 2).choose 2` for all `15 ≤ n`. -/
theorem two_mul_one_add_log_le_choose_add_two {n : ℕ} (hn : 15 ≤ n) :
    2 * (n : ℝ) * (1 + Real.log (2 * (n : ℝ))) ≤ ((n + 2).choose 2 : ℝ) := by
  have hexp_half : (1.5 : ℝ) ≤ Real.exp 0.5 := by
    linarith [Real.add_one_le_exp (0.5 : ℝ)]
  have hexp_one : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_35 : (30 : ℝ) < Real.exp 3.5 := by
    have hpow : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ hexp_one (by norm_num) (by decide)
    have hmul : (30 : ℝ) < (Real.exp 1) ^ 3 * Real.exp 0.5 := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2.718) 3]
    have hid : Real.exp 3.5 = (Real.exp 1) ^ 3 * Real.exp 0.5 := by
      have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
        simp [(Real.exp_nat_mul 1 3).symm]
      rw [show (3.5 : ℝ) = 3 + 0.5 by norm_num, Real.exp_add, h3]
    linarith
  have hlog30 : Real.log 30 < 3.5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_35
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsplit : Real.log (2 * (n : ℝ)) = Real.log 30 + Real.log ((n : ℝ) / 15) := by
    rw [← Real.log_mul (by norm_num) (div_pos hn_pos (by norm_num)).ne']
    congr 1
    ring
  have hlog_div : Real.log ((n : ℝ) / 15) ≤ (n : ℝ) / 15 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num))
  have hupper : 2 * (n : ℝ) * (1 + Real.log (2 * (n : ℝ))) ≤
      2 * (n : ℝ) * (3.5 + (n : ℝ) / 15) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hchoose_eq : ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
    have hnat : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
      have h := (Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2).symm
      simp [Nat.descFactorial_succ, Nat.factorial] at h
      linarith
    have hreal : (2 : ℝ) * ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpoly : 2 * ((m : ℝ) + 15) * (3.5 + ((m : ℝ) + 15) / 15) ≤
      (((m : ℝ) + 15) + 2) * (((m : ℝ) + 15) + 1) / 2 := by
    have hdiff : (((m : ℝ) + 15) + 2) * (((m : ℝ) + 15) + 1) / 2 -
        2 * ((m : ℝ) + 15) * (3.5 + ((m : ℝ) + 15) / 15) =
        (11 / 30 : ℝ) * (m : ℝ) ^ 2 + (11 / 2 : ℝ) * (m : ℝ) + 1 := by ring
    have hnonneg : 0 ≤ (11 / 30 : ℝ) * (m : ℝ) ^ 2 + (11 / 2 : ℝ) * (m : ℝ) + 1 := by
      positivity
    linarith
  push_cast at hupper hchoose_eq ⊢
  linarith

/-- Elementary inequality `2 * n * (1 + log (2 * n)) ≤ (n + 3).choose 3` for all `1 ≤ n`. -/
theorem two_mul_one_add_log_le_choose_add_three {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) * (1 + Real.log (2 * (n : ℝ))) ≤ ((n + 3).choose 3 : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hch : ((1 + 3).choose 3 : ℝ) = 4 := by norm_num
    simp only [Nat.cast_one, mul_one]
    linarith [Real.log_two_lt_d9]
  rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
  · have hch : ((2 + 3).choose 3 : ℝ) = 10 := by exact_mod_cast (by decide : (2 + 3).choose 3 = 10)
    have hlog4 : Real.log (2 * ((2 : ℕ) : ℝ)) = 2 * Real.log 2 := by
      rw [show 2 * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    simp only [Nat.cast_ofNat] at hlog4 ⊢
    linarith [Real.log_two_lt_d9]
  have hexp_one : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_85 : (2.21125 : ℝ) ≤ Real.exp 0.85 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.85) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  have hexp_185 : (6 : ℝ) < Real.exp 1.85 := by
    have hmul : (6 : ℝ) < Real.exp 1 * Real.exp 0.85 := by nlinarith
    rw [show (1.85 : ℝ) = 1 + 0.85 by norm_num, Real.exp_add]
    exact hmul
  have hlog6 : Real.log 6 < 1.85 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_185
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsplit : Real.log (2 * (n : ℝ)) = Real.log 6 + Real.log ((n : ℝ) / 3) := by
    rw [← Real.log_mul (by norm_num) (div_pos hn_pos (by norm_num)).ne']
    congr 1
    ring
  have hlog_div : Real.log ((n : ℝ) / 3) ≤ (n : ℝ) / 3 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num))
  have hupper : 2 * (n : ℝ) * (1 + Real.log (2 * (n : ℝ))) ≤
      2 * (n : ℝ) * (1.85 + (n : ℝ) / 3) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hchoose_eq : ((n + 3).choose 3 : ℝ) =
      ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) / 6 := by
    have hnat : 6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1) := by
      have h := (Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3).symm
      simp [Nat.descFactorial_succ, Nat.factorial] at h
      linarith
    have hreal : (6 : ℝ) * ((n + 3).choose 3 : ℝ) =
        ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpoly : 2 * ((m : ℝ) + 3) * (1.85 + ((m : ℝ) + 3) / 3) ≤
      (((m : ℝ) + 3) + 3) * (((m : ℝ) + 3) + 2) * (((m : ℝ) + 3) + 1) / 6 := by
    have hdiff : (((m : ℝ) + 3) + 3) * (((m : ℝ) + 3) + 2) * (((m : ℝ) + 3) + 1) / 6 -
        2 * ((m : ℝ) + 3) * (1.85 + ((m : ℝ) + 3) / 3) =
        ((m : ℝ) ^ 3 + 11 * (m : ℝ) ^ 2 + (139 / 5 : ℝ) * (m : ℝ) + 87 / 5) / 6 := by ring
    have hnonneg : 0 ≤ ((m : ℝ) ^ 3 + 11 * (m : ℝ) ^ 2 + (139 / 5 : ℝ) * (m : ℝ) + 87 / 5) / 6 := by
      positivity
    linarith
  push_cast at hupper hchoose_eq ⊢
  linarith

private lemma choose_add_le_eval_darcaisPoly {g : ℕ → ℝ}
    (hg_lo : ∀ m : ℕ, 1 ≤ m → 1 ≤ g m) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((n + (m - 1)).choose (m - 1) : ℝ) ≤ (darcaisPoly g n).eval (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := darcaisPoly_psiSeq_zero_le (A := ℝ) (fun k hk ↦ hg_lo k (Finset.mem_Icc.mp hk).1)
    hm_pos (n := n)
  rw [eval_darcaisPoly_psiSeq_zero_natCast] at h1
  have hch : (m + n - 1).choose n = (n + (m - 1)).choose (m - 1) := by
    rw [show m + n - 1 = n + (m - 1) by omega,
      ← Nat.choose_symm (by omega : n ≤ n + (m - 1)), Nat.add_sub_cancel_left]
  rwa [hch] at h1

/-- Sufficient condition for `SatisfiesSmallSigmaConditions g` whenever `1 ≤ g n ≤ σ₁(n)` for
all `1 ≤ n`: either `2 ≤ g 2` or `(g 4 ≤ 6 ∧ g 6 ≤ 10)`. -/
theorem satisfiesSmallSigmaConditions_of_two_ge_two_or {g : ℕ → ℝ}
    (hg_bounds : ∀ n : ℕ, 1 ≤ n → 1 ≤ g n ∧ g n ≤ (ArithmeticFunction.sigma 1 n : ℝ))
    (h : 2 ≤ g 2 ∨ (g 4 ≤ 6 ∧ g 6 ≤ 10)) :
    SatisfiesSmallSigmaConditions g := by
  rw [satisfiesSmallSigmaConditions_iff]
  have hg2_lo : 1 ≤ g 2 := (hg_bounds 2 (by omega)).1
  have hg3_lo : 1 ≤ g 3 := (hg_bounds 3 (by omega)).1
  have hg4_hi : g 4 ≤ 7 := by
    simpa [show ArithmeticFunction.sigma 1 4 = 7 by decide] using (hg_bounds 4 (by omega)).2
  have hg6_hi : g 6 ≤ 12 := by
    simpa [show ArithmeticFunction.sigma 1 6 = 12 by decide] using (hg_bounds 6 (by omega)).2
  rcases h with hg2 | ⟨hg4, hg6⟩
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- If `g 1 = 1`, `1 ≤ g n ≤ σ₁(n)` for all `1 ≤ n`, and `SatisfiesSmallSigmaConditions g`, then
`n ↦ P_n^g(x)` is submultiplicative for every `x ≥ 3`. -/
theorem darcaisPoly_submultiplicative_of_le_sigma_ge_three {g : ℕ → ℝ} (hg1 : g 1 = 1)
    (hg_bounds : ∀ n : ℕ, 1 ≤ n → 1 ≤ g n ∧ g n ≤ (ArithmeticFunction.sigma 1 n : ℝ))
    (hcond : SatisfiesSmallSigmaConditions g) {x : ℝ} (hx : 3 ≤ x) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly g n).eval x) := by
  have hgpos : ∀ k : ℕ, 1 ≤ k → 0 < g k := fun k hk ↦
    lt_of_lt_of_le zero_lt_one (hg_bounds k hk).1
  have hg_lo : ∀ m : ℕ, 1 ≤ m → 1 ≤ g m := fun m hm ↦ (hg_bounds m hm).1
  have hstar : ∀ n : ℕ, 1 ≤ n → SatisfiesMaxQuotientBound g 3 n := by
    intro n hn
    rw [satisfiesMaxQuotientBound_iff, maxQuotientRatio_le_iff hn]
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hgk_ge1 : 1 ≤ g k := (hg_bounds k hk1).1
    have hquo_le_sig : g (n + k) / g k ≤ (ArithmeticFunction.sigma 1 (n + k) : ℝ) :=
      (div_le_self (hgpos (n + k) (by omega)).le hgk_ge1).trans (hg_bounds (n + k) (by omega)).2
    have hlow : ((n + 2).choose 2 : ℝ) ≤ (darcaisPoly g n).eval 3 := by
      simpa using choose_add_le_eval_darcaisPoly hg_lo n (m := 3) (by decide)
    by_cases hn15 : 15 ≤ n
    · exact hquo_le_sig.trans
        ((sigma_one_add_le_two_mul_one_add_log hn hk).trans
          ((two_mul_one_add_log_le_choose_add_two hn15).trans hlow))
    · by_cases hn2 : n = 2
      · subst hn2
        have hp2 : (darcaisPoly g 2).eval 3 = (3 / 2 : ℝ) * (g 2 + 3) := by
          rw [darcaisPoly_two]
          simp [hg1]
          ring
        have hg2_ge1 : 1 ≤ g 2 := (hg_bounds 2 (by omega)).1
        rw [hp2]
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
        · have hsig3 : (ArithmeticFunction.sigma 1 (2 + 1) : ℝ) = 4 := by
            norm_num [show ArithmeticFunction.sigma 1 3 = 4 by decide]
          linarith [hquo_le_sig]
        · rw [div_le_iff₀ (hgpos 2 (by omega))]
          have h1 := (satisfiesSmallSigmaConditions_iff g).mp hcond |>.1
          linarith
      · by_cases hn3 : n = 3
        · subst hn3
          have hp3 : (darcaisPoly g 3).eval 3 = g 3 + (9 / 2 : ℝ) * g 2 + 9 / 2 := by
            rw [darcaisPoly_three]
            simp [hg1]
            ring
          have hg2_ge1 : 1 ≤ g 2 := (hg_bounds 2 (by omega)).1
          have hg3_ge1 : 1 ≤ g 3 := (hg_bounds 3 (by omega)).1
          rw [hp3]
          rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
          · have hsig4 : (ArithmeticFunction.sigma 1 (3 + 1) : ℝ) = 7 := by
              norm_num [show ArithmeticFunction.sigma 1 4 = 7 by decide]
            linarith [hquo_le_sig]
          · have hsig5 : (ArithmeticFunction.sigma 1 (3 + 2) : ℝ) = 6 := by
              norm_num [show ArithmeticFunction.sigma 1 5 = 6 by decide]
            linarith [hquo_le_sig]
          · rw [div_le_iff₀ (hgpos 3 (by omega))]
            have h2 := (satisfiesSmallSigmaConditions_iff g).mp hcond |>.2
            linarith
        · have hmem : n ∈ Finset.Icc 1 14 := Finset.mem_Icc.mpr ⟨hn, by omega⟩
          have hsig_le : (ArithmeticFunction.sigma 1 (n + k) : ℝ) ≤ ((n + 2).choose 2 : ℝ) := by
            exact_mod_cast choose_add_two_ge_max_sigma hmem hn2 hn3 hk
          exact hquo_le_sig.trans (hsig_le.trans hlow)
  exact darcaisPoly_submultiplicative_of_ge hg1 hgpos hstar hx

/-- If `g 1 = 1` and `1 ≤ g n ≤ σ₁(n)` for all `1 ≤ n`, then `n ↦ P_n^g(x)` is submultiplicative
for every `x ≥ 4` without further small-index conditions. -/
theorem darcaisPoly_submultiplicative_of_le_sigma_ge_four {g : ℕ → ℝ} (hg1 : g 1 = 1)
    (hg_bounds : ∀ n : ℕ, 1 ≤ n → 1 ≤ g n ∧ g n ≤ (ArithmeticFunction.sigma 1 n : ℝ))
    {x : ℝ} (hx : 4 ≤ x) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly g n).eval x) := by
  have hgpos : ∀ k : ℕ, 1 ≤ k → 0 < g k := fun k hk ↦
    lt_of_lt_of_le zero_lt_one (hg_bounds k hk).1
  have hg_lo : ∀ m : ℕ, 1 ≤ m → 1 ≤ g m := fun m hm ↦ (hg_bounds m hm).1
  have hstar : ∀ n : ℕ, 1 ≤ n → SatisfiesMaxQuotientBound g 4 n := by
    intro n hn
    rw [satisfiesMaxQuotientBound_iff, maxQuotientRatio_le_iff hn]
    intro k hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    have hgk_ge1 : 1 ≤ g k := (hg_bounds k hk1).1
    have hquo_le_sig : g (n + k) / g k ≤ (ArithmeticFunction.sigma 1 (n + k) : ℝ) :=
      (div_le_self (hgpos (n + k) (by omega)).le hgk_ge1).trans (hg_bounds (n + k) (by omega)).2
    have hlow : ((n + 3).choose 3 : ℝ) ≤ (darcaisPoly g n).eval 4 := by
      simpa using choose_add_le_eval_darcaisPoly hg_lo n (m := 4) (by decide)
    exact hquo_le_sig.trans
      ((sigma_one_add_le_two_mul_one_add_log hn hk).trans
        ((two_mul_one_add_log_le_choose_add_three hn).trans hlow))
  exact darcaisPoly_submultiplicative_of_ge hg1 hgpos hstar hx

/-- Submultiplicativity of `P_n^{σ_A}(x)` for every `x ≥ 4` whenever `1 ∈ A`. -/
theorem darcaisPoly_subsetDivisorSum_submultiplicative_ge_four {A : Set ℕ} (h1 : 1 ∈ A)
    {x : ℝ} (hx : 4 ≤ x) :
    IsSubmultiplicativeSeq
      (fun n ↦ (darcaisPoly (fun k ↦ (subsetDivisorSum A k : ℝ)) n).eval x) := by
  refine darcaisPoly_submultiplicative_of_le_sigma_ge_four ?_ (fun n hn ↦ ⟨?_, ?_⟩) hx
  · exact_mod_cast subsetDivisorSum_one_of_mem h1
  · exact_mod_cast one_le_subsetDivisorSum h1 hn
  · exact_mod_cast subsetDivisorSum_le_sigma A n

end BoundedSigmaTheorem

/-! ### `k`-Regular `r`-Colored Partitions -/

section KRegularPartitions

/-- The `k`-regular divisor weight `g^{(k)}(n) = σ₁(n) - k * σ₁(n / k)` if `k ∣ n` and `σ₁(n)`
otherwise. -/
def kRegularWeight (k n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 n - if k ∣ n then k * ArithmeticFunction.sigma 1 (n / k) else 0

/-- Definitional expansion of `kRegularWeight`. -/
theorem kRegularWeight_def (k n : ℕ) :
    kRegularWeight k n =
      ArithmeticFunction.sigma 1 n - if k ∣ n then k * ArithmeticFunction.sigma 1 (n / k) else 0 :=
  rfl

/-- At `n = 0`, `kRegularWeight k 0 = 0`. -/
@[simp, grind =]
theorem kRegularWeight_zero (k : ℕ) : kRegularWeight k 0 = 0 := by
  simp [kRegularWeight]

/-- Identification of `kRegularWeight k n` with the subset divisor sum over `{m : ℕ | ¬ k ∣ m}`,
i.e., the sum of divisors of `n` not divisible by `k`. -/
theorem kRegularWeight_eq_subsetDivisorSum (k n : ℕ) :
    kRegularWeight k n = subsetDivisorSum {m : ℕ | ¬ k ∣ m} n := by
  classical
  rw [kRegularWeight_def, subsetDivisorSum_eq_sum_filter]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne k 0 with rfl | hk0
  · have hnot : ¬ (0 ∣ n) := fun h ↦ hn0 (zero_dvd_iff.mp h)
    rw [ite_eq_right hnot, Nat.sub_zero, ArithmeticFunction.sigma_one_apply]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Nat.mem_divisors, zero_dvd_iff]
    exact ⟨fun h ↦ ⟨h, Nat.ne_of_gt (Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hn0))⟩,
      fun h ↦ h.1⟩
  by_cases hkn : k ∣ n
  · rw [ite_eq_left hkn]
    have hsplit : (∑ d ∈ n.divisors.filter (k ∣ ·), d) +
        ∑ d ∈ n.divisors.filter (fun d ↦ ¬ k ∣ d), d = ArithmeticFunction.sigma 1 n := by
      rw [Finset.sum_filter_add_sum_filter_not, ArithmeticFunction.sigma_one_apply]
    have hdvd_sum :
        ∑ d ∈ n.divisors.filter (k ∣ ·), d = k * ArithmeticFunction.sigma 1 (n / k) := by
      rw [ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
      refine (Finset.sum_bij (fun c _ ↦ k * c) ?_ ?_ ?_ ?_).symm
      · intro c hc
        have hcd := Nat.dvd_of_mem_divisors hc
        have hkc : k * c ∣ n := by
          obtain ⟨q, hq⟩ := hcd
          exact ⟨q, by rw [mul_assoc, ← hq, Nat.mul_div_cancel' hkn]⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkc, hn0⟩, dvd_mul_right k c⟩
      · intro c₁ _ c₂ _ h
        exact mul_left_cancel₀ hk0 h
      · intro d hd
        obtain ⟨hd_div, hkd⟩ := Finset.mem_filter.mp hd
        have hd_dvd := Nat.dvd_of_mem_divisors hd_div
        have hq0 : n / k ≠ 0 := by
          have hk_le : k ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hkn
          exact Nat.ne_of_gt (Nat.div_pos hk_le (Nat.pos_of_ne_zero hk0))
        have hcq : d / k ∣ n / k := by
          obtain ⟨m, hm⟩ := hd_dvd
          refine ⟨m, ?_⟩
          apply mul_left_cancel₀ hk0
          rw [← mul_assoc, Nat.mul_div_cancel' hkd, Nat.mul_div_cancel' hkn, hm]
        exact ⟨d / k, Nat.mem_divisors.mpr ⟨hcq, hq0⟩, Nat.mul_div_cancel' hkd⟩
      · intro c _
        rfl
    have hset : n.divisors.filter (· ∈ {m | ¬ k ∣ m}) = n.divisors.filter (fun d ↦ ¬ k ∣ d) := by
      ext d
      simp only [Finset.mem_filter, Set.mem_ofPred_eq]
    rw [hset, ← hsplit, hdvd_sum, Nat.add_sub_cancel_left]
  · rw [ite_eq_right hkn, Nat.sub_zero, ArithmeticFunction.sigma_one_apply]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Set.mem_ofPred_eq]
    exact ⟨fun hd ↦ ⟨hd, fun hkd ↦ hkn (hkd.trans (Nat.dvd_of_mem_divisors hd))⟩, fun h ↦ h.1⟩

/-- For `1 < k`, `kRegularWeight k 1 = 1`. -/
theorem kRegularWeight_one {k : ℕ} (hk : 1 < k) : kRegularWeight k 1 = 1 := by
  rw [kRegularWeight_eq_subsetDivisorSum]
  exact subsetDivisorSum_one_of_mem (Nat.not_dvd_of_pos_of_lt zero_lt_one hk)

/-- For `1 < k` and `1 ≤ n`, `1 ≤ kRegularWeight k n`. -/
theorem one_le_kRegularWeight {k n : ℕ} (hk : 1 < k) (hn : 1 ≤ n) : 1 ≤ kRegularWeight k n := by
  rw [kRegularWeight_eq_subsetDivisorSum]
  exact one_le_subsetDivisorSum (Nat.not_dvd_of_pos_of_lt zero_lt_one hk) hn

/-- `kRegularWeight k n` is always bounded above by `ArithmeticFunction.sigma 1 n`. -/
theorem kRegularWeight_le_sigma (k n : ℕ) :
    kRegularWeight k n ≤ ArithmeticFunction.sigma 1 n := by
  rw [kRegularWeight_def]
  exact Nat.sub_le _ _

/-- For every `1 < k`, the sequence `n ↦ (kRegularWeight k n : ℝ)` satisfies the small-index
conditions `SatisfiesSmallSigmaConditions`. -/
theorem satisfiesSmallSigmaConditions_kRegularWeight {k : ℕ} (hk : 1 < k) :
    SatisfiesSmallSigmaConditions (fun n ↦ (kRegularWeight k n : ℝ)) := by
  refine satisfiesSmallSigmaConditions_of_two_ge_two_or
    (fun n hn ↦ ⟨by exact_mod_cast one_le_kRegularWeight hk hn,
      by exact_mod_cast kRegularWeight_le_sigma k n⟩) ?_
  rcases eq_or_lt_of_le (by omega : 2 ≤ k) with rfl | hk3
  · right
    have hk4 : kRegularWeight 2 4 ≤ 6 := by decide
    have hk6 : kRegularWeight 2 6 ≤ 10 := by decide
    exact ⟨by exact_mod_cast hk4, by exact_mod_cast hk6⟩
  · left
    have hnot : ¬ k ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hk3
    have hk2 : kRegularWeight k 2 = 3 := by
      rw [kRegularWeight_def, ite_eq_right hnot, Nat.sub_zero]
      decide
    exact_mod_cast (by omega : 2 ≤ kRegularWeight k 2)

/-- Evaluating `darcaisPoly (fun m ↦ (kRegularWeight k m : ℝ)) n` at a natural number `r : ℕ`
recovers the `k`-regular `r`-colored partition count `weightedPartitionCount`. -/
theorem eval_natCast_darcaisPoly_kRegularWeight (k r n : ℕ) :
    (darcaisPoly (fun m ↦ (kRegularWeight k m : ℝ)) n).eval (r : ℝ) =
      (weightedPartitionCount (fun m ↦ if k ∣ m then 0 else r) n : ℝ) := by
  have hcongr_g : darcaisPoly (fun m ↦ (kRegularWeight k m : ℝ)) n =
      darcaisPoly (fun m ↦ (weightedDivisorSum (({j : ℕ | ¬ k ∣ j}).indicator (fun _ ↦ 1)) m : ℝ))
        n := by
    refine darcaisPoly_congr fun m _ ↦ ?_
    rw [kRegularWeight_eq_subsetDivisorSum, subsetDivisorSum_def]
  rw [hcongr_g, eval_natCast_darcaisPoly_weightedDivisorSum_real]
  congr 1
  refine weightedPartitionCount_congr fun m _ _ ↦ ?_
  by_cases hkm : k ∣ m
  · simp [Set.indicator_of_notMem, hkm]
  · simp [Set.indicator_of_mem, hkm]

/-- Evaluating `darcaisPoly (fun m ↦ (kRegularWeight k m : ℝ)) n` at `r : ℕ` equals the cardinality
of `ColoredPartition (fun m ↦ if k ∣ m then 0 else r) n`. -/
theorem eval_natCast_darcaisPoly_kRegularWeight_eq_card (k r n : ℕ) :
    (darcaisPoly (fun m ↦ (kRegularWeight k m : ℝ)) n).eval (r : ℝ) =
      (Fintype.card (ColoredPartition (fun m ↦ if k ∣ m then 0 else r) n) : ℝ) := by
  rw [eval_natCast_darcaisPoly_kRegularWeight, card_coloredPartition]

/-- Evaluating `darcaisPoly (fun m ↦ (kRegularWeight k m : ℝ)) n` at `r : ℕ` equals the
subset-restricted count `weightedPartitionCountOn {m : ℕ | ¬ k ∣ m} (fun _ ↦ r) n`. -/
theorem eval_natCast_darcaisPoly_kRegularWeight_eq_weightedPartitionCountOn (k r n : ℕ) :
    (darcaisPoly (fun m ↦ (kRegularWeight k m : ℝ)) n).eval (r : ℝ) =
      (weightedPartitionCountOn {m : ℕ | ¬ k ∣ m} (fun _ ↦ r) n : ℝ) := by
  rw [eval_natCast_darcaisPoly_kRegularWeight, weightedPartitionCountOn_def]
  congr 1
  refine weightedPartitionCount_congr fun m _ _ ↦ ?_
  by_cases hkm : k ∣ m
  · simp [Set.indicator_of_notMem, hkm]
  · simp [Set.indicator_of_mem, hkm]

/-- For every `1 < k` and `3 ≤ x`, the sequence `n ↦ P_n^{g^{(k)}}(x)` is submultiplicative. -/
theorem darcaisPoly_kRegularWeight_submultiplicative {k : ℕ} (hk : 1 < k) {x : ℝ} (hx : 3 ≤ x) :
    IsSubmultiplicativeSeq (fun n ↦ (darcaisPoly (fun m ↦ (kRegularWeight k m : ℝ)) n).eval x) :=
  darcaisPoly_submultiplicative_of_le_sigma_ge_three (by exact_mod_cast kRegularWeight_one hk)
    (fun n hn ↦ ⟨by exact_mod_cast one_le_kRegularWeight hk hn,
      by exact_mod_cast kRegularWeight_le_sigma k n⟩)
    (satisfiesSmallSigmaConditions_kRegularWeight hk) hx

/-- For every `1 < k` and `3 ≤ r`, the sequence of `k`-regular `r`-colored partition counts
`n ↦ Fintype.card (ColoredPartition (fun m ↦ if k ∣ m then 0 else r) n)` is submultiplicative. -/
theorem kRegularColoredPartition_submultiplicative {k r : ℕ} (hk : 1 < k) (hr : 3 ≤ r) :
    IsSubmultiplicativeSeq
      (fun n ↦ (Fintype.card (ColoredPartition (fun m ↦ if k ∣ m then 0 else r) n) : ℝ)) := by
  have hsub := darcaisPoly_kRegularWeight_submultiplicative hk (by exact_mod_cast hr : (3 : ℝ) ≤ r)
  exact hsub.congr fun n _ ↦ eval_natCast_darcaisPoly_kRegularWeight_eq_card k r n

/-- Natural-number submultiplicativity of `k`-regular `r`-colored partition counts via
`ColoredPartition` cardinality for `1 < k`, `3 ≤ r`, and `1 ≤ a, b`. -/
theorem kRegularColoredPartition_card_mul_le {k r a b : ℕ} (hk : 1 < k) (hr : 3 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Fintype.card (ColoredPartition (fun m ↦ if k ∣ m then 0 else r) (a + b)) ≤
      Fintype.card (ColoredPartition (fun m ↦ if k ∣ m then 0 else r) a) *
        Fintype.card (ColoredPartition (fun m ↦ if k ∣ m then 0 else r) b) := by
  have hreal := (isSubmultiplicativeSeq_iff _).mp
    (kRegularColoredPartition_submultiplicative hk hr) a b ha hb
  exact_mod_cast hreal

/-- Natural-number submultiplicativity of `k`-regular `r`-colored partition counts via
`weightedPartitionCount` for `1 < k`, `3 ≤ r`, and `1 ≤ a, b`. -/
theorem kRegularWeightedPartitionCount_mul_le {k r a b : ℕ} (hk : 1 < k) (hr : 3 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    weightedPartitionCount (fun m ↦ if k ∣ m then 0 else r) (a + b) ≤
      weightedPartitionCount (fun m ↦ if k ∣ m then 0 else r) a *
        weightedPartitionCount (fun m ↦ if k ∣ m then 0 else r) b := by
  simpa only [← card_coloredPartition] using kRegularColoredPartition_card_mul_le hk hr ha hb

/-- Natural-number submultiplicativity of `k`-regular `r`-colored partition counts via
`weightedPartitionCountOn` for `1 < k`, `3 ≤ r`, and `1 ≤ a, b`. -/
theorem kRegularWeightedPartitionCountOn_mul_le {k r a b : ℕ} (hk : 1 < k) (hr : 3 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    weightedPartitionCountOn {m : ℕ | ¬ k ∣ m} (fun _ ↦ r) (a + b) ≤
      weightedPartitionCountOn {m : ℕ | ¬ k ∣ m} (fun _ ↦ r) a *
        weightedPartitionCountOn {m : ℕ | ¬ k ∣ m} (fun _ ↦ r) b := by
  have hcongr : ∀ n : ℕ, weightedPartitionCountOn {m : ℕ | ¬ k ∣ m} (fun _ ↦ r) n =
      weightedPartitionCount (fun m ↦ if k ∣ m then 0 else r) n := fun n ↦ by
    rw [weightedPartitionCountOn_def]
    refine weightedPartitionCount_congr fun m _ _ ↦ ?_
    by_cases hkm : k ∣ m
    · simp [Set.indicator_of_notMem, hkm]
    · simp [Set.indicator_of_mem, hkm]
  rw [hcongr (a + b), hcongr a, hcongr b]
  exact kRegularWeightedPartitionCount_mul_le hk hr ha hb

end KRegularPartitions

end Papers.«arxiv_2607_11568»
