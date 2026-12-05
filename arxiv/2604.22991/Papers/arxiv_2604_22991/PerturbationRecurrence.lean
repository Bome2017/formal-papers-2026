module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Pfaffelhuber, "Optimal strategies in
   the all-heads coin game", arXiv:2604.22991, https://arxiv.org/abs/2604.22991. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22991.Deficit
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The All-Heads Coin Game: Suffix-Minimum Collapse and Linear Recurrence

This module formalizes Section 4.3 of Peter Pfaffelhuber's *Optimal strategies in the all-heads
coin game*, establishing the joint induction for the first-order perturbation coefficients $c_n$:
collapse of the suffix-minimum for $n \ge 7$, the uniform lower bound $c_n \ge 27 / 16$ for
$n \ge 4$, strict decrease of $(c_n)_{n \ge 5}$, and the non-autonomous linear recursion
$c_n = A_n + (1 - B_n) c_{n-1}$ for $n \ge 7$.

## Main declarations

- `Papers.arxiv_2604_22991.linearRecA`, `Papers.arxiv_2604_22991.linearRecB`: linear
  recurrence coefficients $A_n$ and $B_n$, with unfolding lemmas `linearRecA_def` and
  `linearRecB_def`.
- `Papers.arxiv_2604_22991.linearRecA_sub_mul_linearRecB`: algebraic identity
  $A_n - \frac{27}{16} B_n = -\frac{3(n^2 - 15n + 36)}{32 \cdot 2^n}$.
- `Papers.arxiv_2604_22991.linearRecB_pos`, `Papers.arxiv_2604_22991.linearRecB_lt_one`,
  `Papers.arxiv_2604_22991.linearRecA_nonneg`: sign and unit-interval bounds on $A_n$ and $B_n$.
- `Papers.arxiv_2604_22991.B_tail_bound`, `Papers.arxiv_2604_22991.sum_sq_div_two_pow_tail`,
  `Papers.arxiv_2604_22991.delta_tail_bound`: exact tail bounds for $n \ge 13$ via binomial
  tail telescoping.
- `Papers.arxiv_2604_22991.cum_eps_bound`: cumulative lower bound on iterated linear
  recurrence residuals.
- `Papers.arxiv_2604_22991.firstOrderCoeff_twelve_buffer`: exact rational buffer
  $1 / 60 < c_{12} - 27 / 16$.
- `Papers.arxiv_2604_22991.firstOrderCoeff_collapse_low`,
  `Papers.arxiv_2604_22991.firstOrderCoeff_collapse_high`,
  `Papers.arxiv_2604_22991.firstOrderCoeff_collapse`: collapse of the suffix-minimum in the
  perturbation recursion for $n \ge 7$.
- `Papers.arxiv_2604_22991.firstOrderCoeff_ge`: uniform lower bound $27 / 16 \le c_n$ for
  $n \ge 4$.
- `Papers.arxiv_2604_22991.firstOrderCoeff_strictAnti`: strict decrease $c_n < c_m$ for
  $5 \le m < n$.
- `Papers.arxiv_2604_22991.firstOrderCoeff_linear_rec`: linear recursion
  $c_n = A_n + (1 - B_n) c_{n-1}$ for $n \ge 7$.

## Source correspondence

- `manuscript.tex` (`arXiv:2604.22991`):
  - Section 4.3: `\label{eq:AB}`, and `\label{prop:linear}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_22991

public section

open Filter Finset
open scoped Topology

/-! ### Linear recurrence coefficients and algebraic identity -/

/-- Linear recurrence inhomogeneity $A_n$ for the first-order perturbation coefficients:
$A_n = \frac{n}{2^{n-1}} + \frac{n c_1 + \binom{n}{2} c_2 + \binom{n}{3} c_3}{2^n}$. -/
@[expose] noncomputable def linearRecA (n : ℕ) : ℝ :=
  (n : ℝ) / 2 ^ (n - 1) +
    ((n : ℝ) * firstOrderCoeff 1 + (Nat.choose n 2 : ℝ) * firstOrderCoeff 2 +
      (Nat.choose n 3 : ℝ) * firstOrderCoeff 3) / 2 ^ n

/-- Linear recurrence damping coefficient $B_n$ for the first-order perturbation coefficients:
$B_n = \frac{2 + n + \binom{n}{2} + \binom{n}{3}}{2^n}$. -/
@[expose] noncomputable def linearRecB (n : ℕ) : ℝ :=
  (2 + (n : ℝ) + (Nat.choose n 2 : ℝ) + (Nat.choose n 3 : ℝ)) / 2 ^ n

/-- Definitional unfolding of `linearRecA`. -/
theorem linearRecA_def (n : ℕ) :
    linearRecA n =
      (n : ℝ) / 2 ^ (n - 1) +
        ((n : ℝ) * firstOrderCoeff 1 + (Nat.choose n 2 : ℝ) * firstOrderCoeff 2 +
          (Nat.choose n 3 : ℝ) * firstOrderCoeff 3) / 2 ^ n :=
  rfl

/-- Definitional unfolding of `linearRecB`. -/
theorem linearRecB_def (n : ℕ) :
    linearRecB n =
      (2 + (n : ℝ) + (Nat.choose n 2 : ℝ) + (Nat.choose n 3 : ℝ)) / 2 ^ n :=
  rfl

private lemma choose_two_real (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, ih]
      push_cast
      ring

private lemma choose_three_real (n : ℕ) :
    (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Nat.choose_succ_succ n 2, Nat.cast_add, choose_two_real n, ih]
      push_cast
      ring

private lemma natCast_div_two_pow_pred (n : ℕ) :
    (n : ℝ) / 2 ^ (n - 1) = 2 * (n : ℝ) / 2 ^ n := by
  cases n with
  | zero => norm_num
  | succ m =>
      rw [Nat.add_sub_cancel]
      have h2 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [h2, mul_div_mul_left _ _ two_ne_zero]

/-- Exact algebraic identity relating `linearRecA n` and `linearRecB n`:
$A_n - \frac{27}{16} B_n = -\frac{3(n^2 - 15n + 36)}{32 \cdot 2^n}$ for every `n : ℕ`. -/
theorem linearRecA_sub_mul_linearRecB (n : ℕ) :
    linearRecA n - (27 / 16 : ℝ) * linearRecB n =
      -(3 * ((n : ℝ) ^ 2 - 15 * n + 36)) / (32 * 2 ^ n) := by
  rw [linearRecA_def, linearRecB_def, natCast_div_two_pow_pred,
    firstOrderCoeff_one, firstOrderCoeff_two, firstOrderCoeff_three,
    choose_two_real, choose_three_real]
  ring

/-- For every `n : ℕ`, `linearRecB n` is strictly positive. -/
theorem linearRecB_pos (n : ℕ) : 0 < linearRecB n := by
  rw [linearRecB_def]
  positivity

/-- For every `n ≥ 7`, `linearRecB n < 1`. -/
theorem linearRecB_lt_one {n : ℕ} (hn : 7 ≤ n) : linearRecB n < 1 := by
  rw [linearRecB_def, div_lt_one (by positivity)]
  let s : Finset ℕ := {0, 1, 2, 3, 4, n}
  have hs_sub : s ⊆ Finset.range (n + 1) := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hs_sum : ∑ j ∈ s, Nat.choose n j ≤ 2 ^ n := by
    calc
      ∑ j ∈ s, Nat.choose n j
        ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j :=
          Finset.sum_le_sum_of_subset hs_sub
      _ = 2 ^ n := Nat.sum_range_choose n
  have hs_eval :
      ∑ j ∈ s, Nat.choose n j =
        Nat.choose n 0 + Nat.choose n 1 + Nat.choose n 2 + Nat.choose n 3 +
          Nat.choose n 4 + Nat.choose n n := by
    dsimp only [s]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  have hc0 : Nat.choose n 0 = 1 := Nat.choose_zero_right n
  have hc1 : Nat.choose n 1 = n := Nat.choose_one_right n
  have hcn : Nat.choose n n = 1 := Nat.choose_self n
  have hc4 : 1 ≤ Nat.choose n 4 := Nat.choose_pos (by omega)
  have hnat : 2 + n + Nat.choose n 2 + Nat.choose n 3 < 2 ^ n := by omega
  have hreal : ((2 + n + Nat.choose n 2 + Nat.choose n 3 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hnat
  push_cast at hreal
  linarith

/-- For every `n : ℕ`, `linearRecA n` is non-negative. -/
theorem linearRecA_nonneg (n : ℕ) : 0 ≤ linearRecA n := by
  rw [linearRecA_def, firstOrderCoeff_one, firstOrderCoeff_two, firstOrderCoeff_three]
  positivity

/-! ### Exact binomial tail bounds and cumulative residual inequality -/

private noncomputable def binomTail (k n : ℕ) : ℝ :=
  (∑ r ∈ Finset.range (k + 1), (Nat.choose n r : ℝ)) / 2 ^ (n - 1)

private lemma sum_choose_succ (n k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), (Nat.choose (n + 1) r : ℝ)) =
      2 * (∑ r ∈ Finset.range (k + 1), (Nat.choose n r : ℝ)) - (Nat.choose n k : ℝ) := by
  have hnat :
      ∑ r ∈ Finset.range (k + 1), Nat.choose (n + 1) r =
        (∑ r ∈ Finset.range k, Nat.choose n r) +
          ∑ r ∈ Finset.range (k + 1), Nat.choose n r := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ (fun r => Nat.choose (n + 1) r) (k + 1), ih,
          Finset.sum_range_succ (fun r => Nat.choose n r) (k + 1),
          Finset.sum_range_succ (fun r => Nat.choose n r) k,
          Nat.choose_succ_succ n k, Nat.succ_eq_add_one]
        omega
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
  simp only [Nat.cast_add, Nat.cast_sum] at hreal
  rw [hreal, Finset.sum_range_succ (fun r => (Nat.choose n r : ℝ)) k]
  ring

private lemma binomTail_sub_succ (k n : ℕ) (hn : 1 ≤ n) :
    binomTail k n - binomTail k (n + 1) = (Nat.choose n k : ℝ) / 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [binomTail, binomTail, Nat.add_sub_cancel, Nat.add_sub_cancel, sum_choose_succ (m + 1) k]
  have h2 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [h2]
  field_simp
  ring

private lemma tendsto_choose_div_two_pow_zero (r : ℕ) :
    Tendsto (fun n : ℕ => (Nat.choose n r : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  have hstep :
      ∀ m : ℕ,
        (Nat.choose (3 * r + (m + 1)) r : ℝ) / 2 ^ (3 * r + (m + 1)) ≤
          (3 / 4 : ℝ) * ((Nat.choose (3 * r + m) r : ℝ) / 2 ^ (3 * r + m)) := by
    intro m
    set N := 3 * r + m
    have hmul := Nat.choose_mul_succ_eq N r
    have hineq_nat :
        2 * Nat.choose (N + 1) r * (N + 1 - r) ≤ 3 * Nat.choose N r * (N + 1 - r) := by
      calc
        2 * Nat.choose (N + 1) r * (N + 1 - r)
          = 2 * (Nat.choose (N + 1) r * (N + 1 - r)) := by ring
        _ = 2 * (Nat.choose N r * (N + 1)) := by rw [hmul]
        _ = Nat.choose N r * (2 * (N + 1)) := by ring
        _ ≤ Nat.choose N r * (3 * (N + 1 - r)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 3 * Nat.choose N r * (N + 1 - r) := by ring
    have hchoose_nat : 2 * Nat.choose (N + 1) r ≤ 3 * Nat.choose N r :=
      Nat.le_of_mul_le_mul_right hineq_nat (by omega)
    have hchoose_real : 2 * (Nat.choose (N + 1) r : ℝ) ≤ 3 * (Nat.choose N r : ℝ) := by
      exact_mod_cast hchoose_nat
    have hpow : (2 : ℝ) ^ (N + 1) = 2 * 2 ^ N := by ring
    rw [show 3 * r + (m + 1) = N + 1 by omega, hpow]
    calc
      (Nat.choose (N + 1) r : ℝ) / (2 * 2 ^ N)
        = (2 * (Nat.choose (N + 1) r : ℝ)) / (4 * 2 ^ N) := by ring
      _ ≤ (3 * (Nat.choose N r : ℝ)) / (4 * 2 ^ N) :=
          div_le_div_of_nonneg_right hchoose_real (by positivity)
      _ = (3 / 4 : ℝ) * ((Nat.choose N r : ℝ) / 2 ^ N) := by ring
  have hgeom :
      ∀ m : ℕ,
        (Nat.choose (3 * r + m) r : ℝ) / 2 ^ (3 * r + m) ≤
          (3 / 4 : ℝ) ^ m * ((Nat.choose (3 * r) r : ℝ) / 2 ^ (3 * r)) :=
    fun m =>
      le_geom (u := fun k => (Nat.choose (3 * r + k) r : ℝ) / 2 ^ (3 * r + k)) (c := 3 / 4)
        (by norm_num) m fun k _ => hstep k
  have hbound_tend :
      Tendsto
        (fun m : ℕ => (3 / 4 : ℝ) ^ m * ((Nat.choose (3 * r) r : ℝ) / 2 ^ (3 * r)))
        atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        ((Nat.choose (3 * r) r : ℝ) / 2 ^ (3 * r))
  have hshift :
      Tendsto (fun m : ℕ => (Nat.choose (3 * r + m) r : ℝ) / 2 ^ (3 * r + m))
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
      (Eventually.of_forall fun m => by positivity) (Eventually.of_forall hgeom)
  rw [← tendsto_add_atTop_iff_nat (3 * r)]
  refine hshift.congr fun m => ?_
  rw [add_comm]

private lemma tendsto_sum_choose_div_two_pow_zero (k : ℕ) :
    Tendsto (fun n : ℕ => ∑ r ∈ Finset.range (k + 1), (Nat.choose n r : ℝ) / 2 ^ n)
      atTop (𝓝 0) := by
  induction k with
  | zero =>
      simpa only [zero_add, Finset.range_one, Finset.sum_singleton] using
        tendsto_choose_div_two_pow_zero 0
  | succ k ih =>
      have h0 : (0 : ℝ) = 0 + 0 := (add_zero 0).symm
      rw [h0]
      have heq :
          (fun n : ℕ => ∑ r ∈ Finset.range (k + 1 + 1), (Nat.choose n r : ℝ) / 2 ^ n) =
            fun n : ℕ =>
              (∑ r ∈ Finset.range (k + 1), (Nat.choose n r : ℝ) / 2 ^ n) +
                (Nat.choose n (k + 1) : ℝ) / 2 ^ n := by
        ext n
        exact Finset.sum_range_succ (fun r => (Nat.choose n r : ℝ) / 2 ^ n) (k + 1)
      rw [heq]
      exact ih.add (tendsto_choose_div_two_pow_zero (k + 1))

private lemma tendsto_binomTail_zero (k : ℕ) :
    Tendsto (fun n : ℕ => binomTail k n) atTop (𝓝 0) := by
  have hsum_tend :
      Tendsto (fun n : ℕ => 2 * ∑ r ∈ Finset.range (k + 1), (Nat.choose n r : ℝ) / 2 ^ n)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_sum_choose_div_two_pow_zero k)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ((tendsto_add_atTop_iff_nat 1).mpr hsum_tend).congr fun n => ?_
  rw [binomTail, Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_div]
  have h2 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h2]
  ring

private lemma hasSum_choose_div_two_pow (k n₀ : ℕ) (hn₀ : 1 ≤ n₀) :
    HasSum (fun m : ℕ => (Nat.choose (n₀ + m) k : ℝ) / 2 ^ (n₀ + m)) (binomTail k n₀) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity) _).mpr ?_
  have hpart :
      ∀ N : ℕ,
        (∑ m ∈ Finset.range N, (Nat.choose (n₀ + m) k : ℝ) / 2 ^ (n₀ + m)) =
          binomTail k n₀ - binomTail k (n₀ + N) := by
    intro N
    have hterm :
        ∀ m : ℕ,
          (Nat.choose (n₀ + m) k : ℝ) / 2 ^ (n₀ + m) =
            binomTail k (n₀ + m) - binomTail k (n₀ + (m + 1)) := by
      intro m
      rw [← add_assoc]
      exact (binomTail_sub_succ k (n₀ + m) (by omega)).symm
    simp_rw [hterm]
    exact Finset.sum_range_sub' (fun m => binomTail k (n₀ + m)) N
  simp_rw [hpart]
  have htend : Tendsto (fun N : ℕ => binomTail k (n₀ + N)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat n₀).mpr (tendsto_binomTail_zero k)).congr fun N => by
      rw [add_comm]
  simpa only [sub_zero] using tendsto_const_nhds.sub htend

/-- Exact tail bound on the damping coefficients `linearRecB`:
$\sum_{m=0}^\infty B_{13 + m}$ is summable and strictly less than $1 / 8$. -/
theorem B_tail_bound :
    Summable (fun m : ℕ => linearRecB (13 + m)) ∧
      ∑' m : ℕ, linearRecB (13 + m) < 1 / 8 := by
  have hB_eq :
      (fun m : ℕ => linearRecB (13 + m)) =
        fun m : ℕ =>
          2 * ((Nat.choose (13 + m) 0 : ℝ) / 2 ^ (13 + m)) +
            (Nat.choose (13 + m) 1 : ℝ) / 2 ^ (13 + m) +
            (Nat.choose (13 + m) 2 : ℝ) / 2 ^ (13 + m) +
            (Nat.choose (13 + m) 3 : ℝ) / 2 ^ (13 + m) := by
    ext m
    rw [linearRecB_def, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
    ring
  have h0 := (hasSum_choose_div_two_pow 0 13 (by omega)).mul_left 2
  have h1 := hasSum_choose_div_two_pow 1 13 (by omega)
  have h2 := hasSum_choose_div_two_pow 2 13 (by omega)
  have h3 := hasSum_choose_div_two_pow 3 13 (by omega)
  have hsum :
      HasSum (fun m : ℕ => linearRecB (13 + m))
        (2 * binomTail 0 13 + binomTail 1 13 + binomTail 2 13 + binomTail 3 13) := by
    rw [hB_eq]
    exact HasSum.add (HasSum.add (HasSum.add h0 h1) h2) h3
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, binomTail, binomTail, binomTail, binomTail]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : Nat.choose 13 0 = 1 := by decide
  have hc1 : Nat.choose 13 1 = 13 := by decide
  have hc2 : Nat.choose 13 2 = 78 := by decide
  have hc3 : Nat.choose 13 3 = 286 := by decide
  rw [hc0, hc1, hc2, hc3]
  norm_num

private lemma hasSum_sq_div_two_pow_tail :
    HasSum (fun m : ℕ => ((13 + m : ℕ) : ℝ) ^ 2 / 2 ^ (13 + m)) (99 / 2048) := by
  have hsq_eq :
      (fun m : ℕ => ((13 + m : ℕ) : ℝ) ^ 2 / 2 ^ (13 + m)) =
        fun m : ℕ =>
          2 * ((Nat.choose (13 + m) 2 : ℝ) / 2 ^ (13 + m)) +
            (Nat.choose (13 + m) 1 : ℝ) / 2 ^ (13 + m) := by
    ext m
    rw [choose_two_real (13 + m), Nat.choose_one_right (13 + m)]
    ring
  have h2 := (hasSum_choose_div_two_pow 2 13 (by omega)).mul_left 2
  have h1 := hasSum_choose_div_two_pow 1 13 (by omega)
  have hval : 2 * binomTail 2 13 + binomTail 1 13 = (99 / 2048 : ℝ) := by
    rw [binomTail, binomTail]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hc0 : Nat.choose 13 0 = 1 := by decide
    have hc1 : Nat.choose 13 1 = 13 := by decide
    have hc2 : Nat.choose 13 2 = 78 := by decide
    rw [hc0, hc1, hc2]
    norm_num
  rw [hsq_eq, ← hval]
  exact HasSum.add h2 h1

/-- Exact tail identity for the quadratic series $\sum_{m=0}^\infty \frac{(13 + m)^2}{2^{13 + m}} =
\frac{99}{2048}$. -/
theorem sum_sq_div_two_pow_tail :
    ∑' m : ℕ, ((13 + m : ℕ) : ℝ) ^ 2 / 2 ^ (13 + m) = 99 / 2048 :=
  hasSum_sq_div_two_pow_tail.tsum_eq

/-- Exact tail bound on the quadratic residual terms $\delta_{13 + m} =
\frac{3((13 + m)^2 - 15(13 + m) + 36)}{32 \cdot 2^{13 + m}}$. -/
theorem delta_tail_bound :
    Summable (fun m : ℕ =>
      (3 * (((13 + m : ℕ) : ℝ) ^ 2 - 15 * ((13 + m : ℕ) : ℝ) + 36)) /
        (32 * 2 ^ (13 + m))) ∧
      ∑' m : ℕ,
        (3 * (((13 + m : ℕ) : ℝ) ^ 2 - 15 * ((13 + m : ℕ) : ℝ) + 36)) /
          (32 * 2 ^ (13 + m)) ≤ 297 / 65536 ∧
      ∑' m : ℕ,
        (3 * (((13 + m : ℕ) : ℝ) ^ 2 - 15 * ((13 + m : ℕ) : ℝ) + 36)) /
          (32 * 2 ^ (13 + m)) < 1 / 200 := by
  let f : ℕ → ℝ := fun m =>
    (3 * (((13 + m : ℕ) : ℝ) ^ 2 - 15 * ((13 + m : ℕ) : ℝ) + 36)) / (32 * 2 ^ (13 + m))
  let g : ℕ → ℝ := fun m => (3 / 32 : ℝ) * (((13 + m : ℕ) : ℝ) ^ 2 / 2 ^ (13 + m))
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f m := by
    intro m
    dsimp only [f]
    have hm : 13 ≤ 13 + m := by omega
    have hx : (13 : ℝ) ≤ ((13 + m : ℕ) : ℝ) := Nat.cast_le.mpr hm
    have hquad : 0 ≤ ((13 + m : ℕ) : ℝ) ^ 2 - 15 * ((13 + m : ℕ) : ℝ) + 36 := by nlinarith
    positivity
  have hf_le : ∀ m : ℕ, f m ≤ g m := by
    intro m
    dsimp only [f, g]
    have hm : 13 ≤ 13 + m := by omega
    have hx : (13 : ℝ) ≤ ((13 + m : ℕ) : ℝ) := Nat.cast_le.mpr hm
    have hdiff :
        (3 / 32 : ℝ) * (((13 + m : ℕ) : ℝ) ^ 2 / 2 ^ (13 + m)) -
          (3 * (((13 + m : ℕ) : ℝ) ^ 2 - 15 * ((13 + m : ℕ) : ℝ) + 36)) /
            (32 * 2 ^ (13 + m)) =
          (3 * (15 * ((13 + m : ℕ) : ℝ) - 36)) / (32 * 2 ^ (13 + m)) := by
      ring
    have hlin : 0 ≤ 15 * ((13 + m : ℕ) : ℝ) - 36 := by linarith
    have hdiff_nonneg :
        0 ≤ (3 * (15 * ((13 + m : ℕ) : ℝ) - 36)) / (32 * 2 ^ (13 + m)) := by
      positivity
    linarith
  have hg_sum : Summable g := hasSum_sq_div_two_pow_tail.summable.mul_left (3 / 32)
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nonneg hf_le hg_sum
  have htsum_le : ∑' m : ℕ, f m ≤ 297 / 65536 := by
    calc
      ∑' m : ℕ, f m ≤ ∑' m : ℕ, g m := hf_sum.tsum_le_tsum hf_le hg_sum
      _ = (3 / 32 : ℝ) * ∑' m : ℕ, ((13 + m : ℕ) : ℝ) ^ 2 / 2 ^ (13 + m) := tsum_mul_left
      _ = (3 / 32 : ℝ) * (99 / 2048) := by rw [sum_sq_div_two_pow_tail]
      _ = 297 / 65536 := by norm_num
  exact ⟨hf_sum, htsum_le, by linarith⟩

/-- Cumulative Bernoulli-style lower bound for iterated linear recurrence residuals: if
$\varepsilon_n = (1 - B_n) \varepsilon_{n-1} - \delta_n$ for $n \ge 13$ with $0 \le B_n \le 1$,
$\delta_n \ge 0$, and $\varepsilon_{12} \ge 0$, then
$(1 - \sum_{k=13}^n B_k) \varepsilon_{12} - \sum_{k=13}^n \delta_k \le \varepsilon_n$ for all
$n \ge 12$. -/
theorem cum_eps_bound {ε B δ : ℕ → ℝ}
    (hrec : ∀ n, 13 ≤ n → ε n = (1 - B n) * ε (n - 1) - δ n)
    (hB0 : ∀ n, 13 ≤ n → 0 ≤ B n)
    (hB1 : ∀ n, 13 ≤ n → B n ≤ 1)
    (hδ : ∀ n, 13 ≤ n → 0 ≤ δ n)
    (hε12 : 0 ≤ ε 12) (n : ℕ) (hn : 12 ≤ n) :
    (1 - ∑ k ∈ Finset.Icc 13 n, B k) * ε 12 - ∑ k ∈ Finset.Icc 13 n, δ k ≤ ε n := by
  induction n, hn using Nat.le_induction with
  | base =>
      have hemp : Finset.Icc 13 12 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp]
      simp
  | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 13 ≤ n + 1),
        Finset.sum_Icc_succ_top (by omega : 13 ≤ n + 1)]
      have hrec_n := hrec (n + 1) (by omega)
      rw [Nat.add_sub_cancel] at hrec_n
      set S := ∑ k ∈ Finset.Icc 13 n, B k
      set D := ∑ k ∈ Finset.Icc 13 n, δ k
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun k hk => hB0 k (Finset.mem_Icc.mp hk).1
      have hD0 : 0 ≤ D := Finset.sum_nonneg fun k hk => hδ k (Finset.mem_Icc.mp hk).1
      have hb0 : 0 ≤ B (n + 1) := hB0 (n + 1) (by omega)
      have hb1 : 0 ≤ 1 - B (n + 1) := sub_nonneg.mpr (hB1 (n + 1) (by omega))
      have hmul :
          (1 - B (n + 1)) * ((1 - S) * ε 12 - D) ≤ (1 - B (n + 1)) * ε n :=
        mul_le_mul_of_nonneg_left ih hb1
      have hpos : 0 ≤ B (n + 1) * S * ε 12 + B (n + 1) * D := by positivity
      have hid :
          (1 - (S + B (n + 1))) * ε 12 - (D + δ (n + 1)) =
            (1 - B (n + 1)) * ((1 - S) * ε 12 - D) - δ (n + 1) -
              (B (n + 1) * S * ε 12 + B (n + 1) * D) := by
        ring
      linarith

/-! ### Joint induction: collapse, lower bound, strict decrease, and linear recursion -/

private lemma collapse_and_linear_rec_of_ih {n : ℕ} (hn : 7 ≤ n)
    (hb : ∀ m, 4 ≤ m → m < n → 27 / 16 ≤ firstOrderCoeff m)
    (hc : ∀ m, 6 ≤ m → m < n → firstOrderCoeff m < firstOrderCoeff (m - 1)) :
    (∀ j, 1 ≤ j → j ≤ 3 →
      (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
        firstOrderCoeff j) ∧
    (∀ j, 4 ≤ j → j ≤ n - 1 →
      (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
        firstOrderCoeff (n - 1)) ∧
    firstOrderCoeff n = linearRecA n + (1 - linearRecB n) * firstOrderCoeff (n - 1) := by
  have hchain : ∀ a b, 5 ≤ a → a ≤ b → b < n → firstOrderCoeff b ≤ firstOrderCoeff a := by
    intro a b ha hab hbn
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih_b =>
        have hlt := hc (b + 1) (by omega) hbn
        rw [Nat.add_sub_cancel] at hlt
        exact hlt.le.trans (ih_b (by omega))
  have hlow :
      ∀ j, 1 ≤ j → j ≤ 3 →
        (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
          firstOrderCoeff j := by
    intro j hj1 hj3
    refine le_antisymm (Finset.inf'_le firstOrderCoeff (Finset.mem_insert_self j _)) ?_
    refine Finset.le_inf' _ _ fun m hm => ?_
    have hm_range : j ≤ m ∧ m < n := by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact ⟨le_rfl, by omega⟩
      · have := Finset.mem_Icc.mp hm'
        exact ⟨this.1, by omega⟩
    obtain ⟨h12, h23, _, _, _⟩ := firstOrderCoeff_small_chain
    have hj_le_27 : firstOrderCoeff j ≤ 27 / 16 := by
      rw [← firstOrderCoeff_three]
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
      · exact (h12.trans h23).le
      · exact h23.le
      · exact le_rfl
    rcases le_or_gt m 3 with hm3 | hm4
    · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;>
        rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;>
        first | omega | exact le_rfl | exact h12.le | exact h23.le | exact (h12.trans h23).le
    · exact hj_le_27.trans (hb m (by omega) hm_range.2)
  have hhigh :
      ∀ j, 4 ≤ j → j ≤ n - 1 →
        (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
          firstOrderCoeff (n - 1) := by
    intro j hj4 hjn
    refine le_antisymm ?_ ?_
    · exact Finset.inf'_le firstOrderCoeff
        (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hjn, le_rfl⟩))
    · refine Finset.le_inf' _ _ fun m hm => ?_
      have hm_range : 4 ≤ m ∧ m ≤ n - 1 := by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact ⟨hj4, hjn⟩
        · have := Finset.mem_Icc.mp hm'
          exact ⟨by omega, this.2⟩
      rcases eq_or_lt_of_le hm_range.1 with rfl | hm5
      · obtain ⟨_, _, _, _, h64⟩ := firstOrderCoeff_small_chain
        exact (hchain 6 (n - 1) (by omega) (by omega) (by omega)).trans h64.le
      · exact hchain m (n - 1) (by omega) hm_range.2 (by omega)
  refine ⟨hlow, hhigh, ?_⟩
  rw [firstOrderCoeff_rec n (by omega : 2 ≤ n)]
  have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 3 ∪ Finset.Icc 4 (n - 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 (n - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2
    omega
  have hsum_split :
      (∑ j ∈ Finset.Icc 1 (n - 1),
        (Nat.choose n j : ℝ) *
          ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
            firstOrderCoeff)) =
        (∑ j ∈ Finset.Icc 1 3, (Nat.choose n j : ℝ) * firstOrderCoeff j) +
          (∑ j ∈ Finset.Icc 4 (n - 1), (Nat.choose n j : ℝ)) * firstOrderCoeff (n - 1) := by
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm := Finset.mem_Icc.mp hj
      rw [hlow j hjm.1 hjm.2]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm := Finset.mem_Icc.mp hj
      rw [hhigh j hjm.1 hjm.2]
  have hsum_low :
      (∑ j ∈ Finset.Icc 1 3, (Nat.choose n j : ℝ) * firstOrderCoeff j) =
        (n : ℝ) * firstOrderCoeff 1 + (Nat.choose n 2 : ℝ) * firstOrderCoeff 2 +
          (Nat.choose n 3 : ℝ) * firstOrderCoeff 3 := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, Nat.choose_one_right]
  have hsum_choose_all :
      (∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℝ)) = 2 ^ n - 2 := by
    have hbin := sum_Icc_choose_mul_pow n (by omega : 1 ≤ n) 1 1
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hbin
    simp only [one_pow, mul_one] at hbin
    linarith
  have hsum_choose_split :
      (∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℝ)) =
        (n : ℝ) + (Nat.choose n 2 : ℝ) + (Nat.choose n 3 : ℝ) +
          ∑ j ∈ Finset.Icc 4 (n - 1), (Nat.choose n j : ℝ) := by
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, Nat.choose_one_right]
  have hsum_high :
      (∑ j ∈ Finset.Icc 4 (n - 1), (Nat.choose n j : ℝ)) =
        2 ^ n - (2 + (n : ℝ) + (Nat.choose n 2 : ℝ) + (Nat.choose n 3 : ℝ)) := by
    linarith
  rw [hsum_split, hsum_low, hsum_high, linearRecA_def, linearRecB_def, natCast_div_two_pow_pred]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma firstOrderCoeff_eval_step {n : ℕ} (hn : 6 ≤ n)
    (hge : ∀ m, 4 ≤ m → m ≤ n → 27 / 16 ≤ firstOrderCoeff m)
    (hdec : ∀ m, 6 ≤ m → m ≤ n → firstOrderCoeff m < firstOrderCoeff (m - 1)) :
    firstOrderCoeff (n + 1) =
      ((n + 1 : ℕ) : ℝ) / 2 ^ n +
        (((n + 1 : ℕ) : ℝ) * 1 +
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * (3 / 2) +
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
            (((n + 1 : ℕ) : ℝ) - 2) / 6) * (27 / 16)) / 2 ^ (n + 1) +
        (1 - (2 + ((n + 1 : ℕ) : ℝ) +
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) +
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
            (((n + 1 : ℕ) : ℝ) - 2) / 6)) / 2 ^ (n + 1)) * firstOrderCoeff n := by
  have h := (collapse_and_linear_rec_of_ih (by omega : 7 ≤ n + 1)
    (fun m hm hmn => hge m hm (by omega))
    (fun m hm hmn => hdec m hm (by omega))).2.2
  rw [h, linearRecA_def, linearRecB_def, Nat.add_sub_cancel, firstOrderCoeff_one,
    firstOrderCoeff_two, firstOrderCoeff_three, choose_two_real, choose_three_real]

private lemma extend_ge {n : ℕ}
    (hge : ∀ m, 4 ≤ m → m ≤ n → 27 / 16 ≤ firstOrderCoeff m)
    (hnew : 27 / 16 ≤ firstOrderCoeff (n + 1)) :
    ∀ m, 4 ≤ m → m ≤ n + 1 → 27 / 16 ≤ firstOrderCoeff m := by
  intro m hm1 hm2
  rcases eq_or_lt_of_le hm2 with rfl | hlt
  · exact hnew
  · exact hge m hm1 (by omega)

private lemma extend_dec {n : ℕ}
    (hdec : ∀ m, 6 ≤ m → m ≤ n → firstOrderCoeff m < firstOrderCoeff (m - 1))
    (hnew : firstOrderCoeff (n + 1) < firstOrderCoeff n) :
    ∀ m, 6 ≤ m → m ≤ n + 1 → firstOrderCoeff m < firstOrderCoeff (m - 1) := by
  intro m hm1 hm2
  rcases eq_or_lt_of_le hm2 with rfl | hlt
  · simpa [Nat.add_sub_cancel] using hnew
  · exact hdec m hm1 (by omega)

private lemma firstOrderCoeff_up_to_twelve :
    (∀ m, 4 ≤ m → m ≤ 12 → 27 / 16 ≤ firstOrderCoeff m) ∧
      (∀ m, 6 ≤ m → m ≤ 12 → firstOrderCoeff m < firstOrderCoeff (m - 1)) ∧
      (1 / 60 : ℝ) < firstOrderCoeff 12 - 27 / 16 := by
  have hge6 : ∀ m, 4 ≤ m → m ≤ 6 → 27 / 16 ≤ firstOrderCoeff m := by
    intro m hm1 hm2
    rcases (by omega : m = 4 ∨ m = 5 ∨ m = 6) with rfl | rfl | rfl
    · rw [firstOrderCoeff_four]; norm_num
    · rw [firstOrderCoeff_five]; norm_num
    · rw [firstOrderCoeff_six]; norm_num
  have hdec6 : ∀ m, 6 ≤ m → m ≤ 6 → firstOrderCoeff m < firstOrderCoeff (m - 1) := by
    intro m hm1 hm2
    have hm : m = 6 := by omega
    subst hm
    rw [firstOrderCoeff_six, firstOrderCoeff_five]
    norm_num
  have hc7 : firstOrderCoeff 7 = 14451591 / 8388608 := by
    rw [firstOrderCoeff_eval_step (by omega) hge6 hdec6, firstOrderCoeff_six]
    norm_num
  have hge7 := extend_ge hge6 (by rw [hc7]; norm_num)
  have hdec7 := extend_dec hdec6 (by rw [hc7, firstOrderCoeff_six]; norm_num)
  have hc8 : firstOrderCoeff 8 = 1843764663 / 1073741824 := by
    rw [firstOrderCoeff_eval_step (by omega) hge7 hdec7, hc7]
    norm_num
  have hge8 := extend_ge hge7 (by rw [hc8]; norm_num)
  have hdec8 := extend_dec hdec7 (by rw [hc8, hc7]; norm_num)
  have hc9 : firstOrderCoeff 9 = 941650327899 / 549755813888 := by
    rw [firstOrderCoeff_eval_step (by omega) hge8 hdec8, hc8]
    norm_num
  have hge9 := extend_ge hge8 (by rw [hc9]; norm_num)
  have hdec9 := extend_dec hdec8 (by rw [hc9, hc8]; norm_num)
  have hc10 : firstOrderCoeff 10 = 962504571896853 / 562949953421312 := by
    rw [firstOrderCoeff_eval_step (by omega) hge9 hdec9, hc9]
    norm_num
  have hge10 := extend_ge hge9 (by rw [hc10]; norm_num)
  have hdec10 := extend_dec hdec9 (by rw [hc10, hc9]; norm_num)
  have hc11 : firstOrderCoeff 11 = 1968712895268696291 / 1152921504606846976 := by
    rw [firstOrderCoeff_eval_step (by omega) hge10 hdec10, hc10]
    norm_num
  have hge11 := extend_ge hge10 (by rw [hc11]; norm_num)
  have hdec11 := extend_dec hdec10 (by rw [hc11, hc10]; norm_num)
  have hc12 : firstOrderCoeff 12 = 2014225165536796850559 / 1180591620717411303424 := by
    rw [firstOrderCoeff_eval_step (by omega) hge11 hdec11, hc11]
    norm_num
  have hge12 := extend_ge hge11 (by rw [hc12]; norm_num)
  have hdec12 := extend_dec hdec11 (by rw [hc12, hc11]; norm_num)
  exact ⟨hge12, hdec12, by rw [hc12]; norm_num⟩

/-- Exact rational buffer at `n = 12`: `1 / 60 < firstOrderCoeff 12 - 27 / 16`. -/
theorem firstOrderCoeff_twelve_buffer : (1 / 60 : ℝ) < firstOrderCoeff 12 - 27 / 16 :=
  firstOrderCoeff_up_to_twelve.2.2

private lemma firstOrderCoeff_joint (n : ℕ) :
    (4 ≤ n → 27 / 16 ≤ firstOrderCoeff n) ∧
      (6 ≤ n → firstOrderCoeff n < firstOrderCoeff (n - 1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases le_or_gt n 12 with hn12 | hn13
      · exact ⟨fun hn4 => firstOrderCoeff_up_to_twelve.1 n hn4 hn12,
          fun hn6 => firstOrderCoeff_up_to_twelve.2.1 n hn6 hn12⟩
      · have hlin_le :
            ∀ k, 7 ≤ k → k ≤ n →
              firstOrderCoeff k =
                linearRecA k + (1 - linearRecB k) * firstOrderCoeff (k - 1) := by
          intro k hk7 hkn
          exact (collapse_and_linear_rec_of_ih hk7
            (fun m hm4 hmk => (ih m (by omega)).1 hm4)
            (fun m hm6 hmk => (ih m (by omega)).2 hm6)).2.2
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · let δ : ℕ → ℝ := fun k => (3 * ((k : ℝ) ^ 2 - 15 * k + 36)) / (32 * 2 ^ k)
          let ε : ℕ → ℝ := Nat.rec (firstOrderCoeff 0 - 27 / 16) fun m prev =>
            if m + 1 ≤ n then firstOrderCoeff (m + 1) - 27 / 16
            else (1 - linearRecB (m + 1)) * prev - δ (m + 1)
          have hε_eq : ∀ k ≤ n, ε k = firstOrderCoeff k - 27 / 16 := by
            intro k hk
            cases k with
            | zero => rfl
            | succ m =>
                dsimp only [ε]
                split_ifs
                rfl
          have hrec : ∀ k, 13 ≤ k → ε k = (1 - linearRecB k) * ε (k - 1) - δ k := by
            intro k hk13
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [Nat.add_sub_cancel]
            by_cases hmn : m + 1 ≤ n
            · rw [hε_eq (m + 1) hmn, hε_eq m (by omega)]
              have hlin_k := hlin_le (m + 1) (by omega) hmn
              rw [Nat.add_sub_cancel] at hlin_k
              have halg := linearRecA_sub_mul_linearRecB (m + 1)
              calc
                firstOrderCoeff (m + 1) - 27 / 16
                  = (linearRecA (m + 1) - (27 / 16 : ℝ) * linearRecB (m + 1)) +
                      (1 - linearRecB (m + 1)) * (firstOrderCoeff m - 27 / 16) := by
                      rw [hlin_k]
                      ring
                _ = (1 - linearRecB (m + 1)) * (firstOrderCoeff m - 27 / 16) - δ (m + 1) := by
                      rw [halg]
                      dsimp only [δ]
                      ring
            · dsimp only [ε]
              split_ifs
              rfl
          have hδ_nonneg : ∀ k, 13 ≤ k → 0 ≤ δ k := by
            intro k hk
            dsimp only [δ]
            have hk13 : (13 : ℝ) ≤ k := Nat.cast_le.mpr hk
            have hquad : 0 ≤ (k : ℝ) ^ 2 - 15 * k + 36 := by nlinarith
            positivity
          have hcum := cum_eps_bound hrec (fun k _ => (linearRecB_pos k).le)
            (fun k hk => (linearRecB_lt_one (by omega)).le) hδ_nonneg
            (by rw [hε_eq 12 (by omega)]; linarith [firstOrderCoeff_twelve_buffer])
            n (by omega)
          rw [hε_eq n le_rfl, hε_eq 12 (by omega)] at hcum
          have hIcc_eq : Finset.Icc 13 n = Finset.Ico 13 (n + 1) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_Ico]
            omega
          obtain ⟨hB_sum, hB_lt⟩ := B_tail_bound
          have hB_fin :
              ∑ k ∈ Finset.Icc 13 n, linearRecB k ≤ ∑' m : ℕ, linearRecB (13 + m) := by
            rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
            exact hB_sum.sum_le_tsum (Finset.range (n + 1 - 13))
              (fun m _ => (linearRecB_pos (13 + m)).le)
          obtain ⟨hδ_sum, _, hδ_lt⟩ := delta_tail_bound
          have hδ_fin : ∑ k ∈ Finset.Icc 13 n, δ k ≤ ∑' m : ℕ, δ (13 + m) := by
            rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
            exact hδ_sum.sum_le_tsum (Finset.range (n + 1 - 13))
              (fun m _ => hδ_nonneg (13 + m) (by omega))
          have hbuf := firstOrderCoeff_twelve_buffer
          have hB_upper : ∑ k ∈ Finset.Icc 13 n, linearRecB k < 1 / 8 := hB_fin.trans_lt hB_lt
          have hδ_upper : ∑ k ∈ Finset.Icc 13 n, δ k < 1 / 200 := hδ_fin.trans_lt hδ_lt
          have hprod :
              (7 / 8 : ℝ) * (1 / 60) ≤
                (1 - ∑ k ∈ Finset.Icc 13 n, linearRecB k) * (firstOrderCoeff 12 - 27 / 16) := by
            nlinarith
          linarith
        · have hlin_n := hlin_le n (by omega) le_rfl
          have hprev : 27 / 16 ≤ firstOrderCoeff (n - 1) := (ih (n - 1) (by omega)).1 (by omega)
          have hBn_pos : 0 < linearRecB n := linearRecB_pos n
          have hprod_nonneg : 0 ≤ linearRecB n * (firstOrderCoeff (n - 1) - 27 / 16) :=
            mul_nonneg hBn_pos.le (by linarith)
          have halg_neg : linearRecA n - (27 / 16 : ℝ) * linearRecB n < 0 := by
            rw [linearRecA_sub_mul_linearRecB n]
            have hn13' : 13 ≤ n := by omega
            have hn_real : (13 : ℝ) ≤ n := Nat.cast_le.mpr hn13'
            have hquad_pos : 0 < (n : ℝ) ^ 2 - 15 * n + 36 := by nlinarith
            have hden_pos : (0 : ℝ) < 32 * 2 ^ n := by positivity
            exact div_neg_of_neg_of_pos (by linarith) hden_pos
          have hid :
              firstOrderCoeff n - firstOrderCoeff (n - 1) =
                (linearRecA n - (27 / 16 : ℝ) * linearRecB n) -
                  linearRecB n * (firstOrderCoeff (n - 1) - 27 / 16) := by
            rw [hlin_n]
            ring
          linarith

/-- Uniform lower bound on the first-order perturbation coefficients: `27 / 16 ≤ firstOrderCoeff n`
for all `n ≥ 4`. -/
theorem firstOrderCoeff_ge {n : ℕ} (hn : 4 ≤ n) : 27 / 16 ≤ firstOrderCoeff n :=
  (firstOrderCoeff_joint n).1 hn

/-- Strict decrease of the first-order perturbation coefficients from `m = 5` onwards:
`firstOrderCoeff n < firstOrderCoeff m` whenever `5 ≤ m` and `m < n`. -/
theorem firstOrderCoeff_strictAnti {m n : ℕ} (hm : 5 ≤ m) (hmn : m < n) :
    firstOrderCoeff n < firstOrderCoeff m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - m - 1, by omega⟩
  induction k with
  | zero =>
      have h := (firstOrderCoeff_joint (m + 1)).2 (by omega)
      simpa [Nat.add_sub_cancel] using h
  | succ k ih =>
      have h := (firstOrderCoeff_joint (m + 1 + (k + 1))).2 (by omega)
      have hsub : m + 1 + (k + 1) - 1 = m + 1 + k := by omega
      rw [hsub] at h
      exact h.trans (ih (by omega))

private lemma firstOrderCoeff_triple {n : ℕ} (hn : 7 ≤ n) :
    (∀ j, 1 ≤ j → j ≤ 3 →
      (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
        firstOrderCoeff j) ∧
    (∀ j, 4 ≤ j → j ≤ n - 1 →
      (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
        firstOrderCoeff (n - 1)) ∧
    firstOrderCoeff n = linearRecA n + (1 - linearRecB n) * firstOrderCoeff (n - 1) :=
  collapse_and_linear_rec_of_ih hn
    (fun _ hm _ => firstOrderCoeff_ge hm)
    (fun m hm _ => (firstOrderCoeff_joint m).2 hm)

/-- Suffix-minimum collapse in the low regime `1 ≤ j ≤ 3`: for all `n ≥ 7`, the minimum of
`firstOrderCoeff` over `{j, ..., n - 1}` is attained at `j`. -/
theorem firstOrderCoeff_collapse_low {n j : ℕ} (hn : 7 ≤ n) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
      firstOrderCoeff j :=
  (firstOrderCoeff_triple hn).1 j hj1 hj3

/-- Suffix-minimum collapse in the high regime `4 ≤ j ≤ n - 1`: for all `n ≥ 7`, the minimum of
`firstOrderCoeff` over `{j, ..., n - 1}` is attained at `n - 1`. -/
theorem firstOrderCoeff_collapse_high {n j : ℕ} (hn : 7 ≤ n) (hj4 : 4 ≤ j) (hjn : j ≤ n - 1) :
    (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
      firstOrderCoeff (n - 1) :=
  (firstOrderCoeff_triple hn).2.1 j hj4 hjn

/-- Unified suffix-minimum collapse for `n ≥ 7` and `1 ≤ j ≤ n - 1`: the minimum of
`firstOrderCoeff` over `{j, ..., n - 1}` equals `firstOrderCoeff j` if `j ≤ 3`, and
`firstOrderCoeff (n - 1)` otherwise. -/
theorem firstOrderCoeff_collapse {n j : ℕ} (hn : 7 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff =
      if j ≤ 3 then firstOrderCoeff j else firstOrderCoeff (n - 1) := by
  split_ifs with hj3
  · exact firstOrderCoeff_collapse_low hn hj1 hj3
  · exact firstOrderCoeff_collapse_high hn (by omega) hjn

/-- Non-autonomous linear recursion for `firstOrderCoeff`: for all `n ≥ 7`,
`firstOrderCoeff n = linearRecA n + (1 - linearRecB n) * firstOrderCoeff (n - 1)`. -/
theorem firstOrderCoeff_linear_rec {n : ℕ} (hn : 7 ≤ n) :
    firstOrderCoeff n = linearRecA n + (1 - linearRecB n) * firstOrderCoeff (n - 1) :=
  (firstOrderCoeff_triple hn).2.2

end

end Papers.arxiv_2604_22991
