module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Elementary Binomial, Factorial, and Sum Estimates

Elementary quantitative and asymptotic bounds on factorials, binomial coefficients, and the
weighted binomial-factorial sequence $\binom{t}{j}(u - j)!$.

## Main declarations

- `Papers.arxiv_2605_26051.div_exp_pow_le_factorial`,
  `Papers.arxiv_2605_26051.choose_le_exp_mul_div_pow`,
  `Papers.arxiv_2605_26051.choose_le_exp_mul_div_pow_all`: lower bound $(n / e)^n \le n!$ and
  upper bound $\binom{n}{k} \le (en / k)^k$.
- `Papers.arxiv_2605_26051.div_exp_pow_sub_mul_factorial_le`,
  `Papers.arxiv_2605_26051.div_exp_pow_sub_le_factorial_div`: falling factorial lower bound
  $(n / e)^{n - k} \le n! / k!$ for $k \le n$.
- `Papers.arxiv_2605_26051.div_sub_one_pow_mul_choose_lt`,
  `Papers.arxiv_2605_26051.choose_lt_div_pow_mul_choose`,
  `Papers.arxiv_2605_26051.choose_gt_and_lt_of_lt`: comparison bounds for $\binom{x}{b}$ against
  $\binom{x}{a}$ when $1 \le a < b \le x$.
- `Papers.arxiv_2605_26051.choose_le_inv_div_sub_one_pow_mul_choose`,
  `Papers.arxiv_2605_26051.choose_lt_inv_div_sub_one_pow_mul_choose`,
  `Papers.arxiv_2605_26051.inv_div_pow_mul_choose_lt`,
  `Papers.arxiv_2605_26051.choose_lt_and_gt_of_lt`,
  `Papers.arxiv_2605_26051.choose_lt_and_gt_counterexample`: comparison bounds for $\binom{x}{b}$
  against $\binom{x}{a}$ when $b < a < x$ (including $b = 0$ for the upper bound) and
  counterexample showing the literal `a > b` orientation fails.
- `Papers.arxiv_2605_26051.choose_add_le_exp_mul`,
  `Papers.arxiv_2605_26051.choose_add_mul_le_exp_mul`,
  `Papers.arxiv_2605_26051.tendsto_choose_add_div_choose`,
  `Papers.arxiv_2605_26051.tendsto_choose_add_mul_div_choose`: non-asymptotic and asymptotic
  stability of $\binom{a + k b}{b} / \binom{a}{b}$ when $b = o(\sqrt{a})$.
- `Papers.arxiv_2605_26051.akTerm`, `Papers.arxiv_2605_26051.akTerm_def`,
  `Papers.arxiv_2605_26051.akTerm_apply`, `Papers.arxiv_2605_26051.akTerm_nonneg`,
  `Papers.arxiv_2605_26051.akTerm_pos`, `Papers.arxiv_2605_26051.akTerm_eq_zero`,
  `Papers.arxiv_2605_26051.akTerm_div_succ`, `Papers.arxiv_2605_26051.akTerm_div_succ_lt_of_lt`,
  `Papers.arxiv_2605_26051.akTerm_ratio_sub_ge`,
  `Papers.arxiv_2605_26051.akTerm_max_le_two_mul_div`,
  `Papers.arxiv_2605_26051.akTerm_max_ge_and_le`,
  `Papers.arxiv_2605_26051.tendsto_akTerm_max_div`,
  `Papers.arxiv_2605_26051.sum_akTerm_le_sup_div_ten`,
  `Papers.arxiv_2605_26051.sum_akTerm_le`,
  `Papers.arxiv_2605_26051.sum_akTerm_le_of_le`: location of the maximizer and quantitative sum
  bounds for $j \mapsto \binom{t}{j}(u - j)!$.

## Source correspondence

Anchored to `permutations_paper_57.tex` (`arXiv:2605.26051v1`):
- `\label{lem:binom_bound}` (lines 511–521): `div_exp_pow_le_factorial`,
  `choose_le_exp_mul_div_pow`, `choose_le_exp_mul_div_pow_all`.
- `\label{lem:factorial_bound}` (lines 522–551): `div_exp_pow_sub_mul_factorial_le`,
  `div_exp_pow_sub_le_factorial_div`.
- `\label{lem:binom_bound_2}` (lines 552–569, and applications at lines 1972 and 2169):
  `choose_gt_and_lt_of_lt`, `choose_lt_and_gt_of_lt`, `choose_lt_and_gt_counterexample`, and sharp
  one-sided bounds.
- `\label{lem:close_binomial}` (lines 570–587): `choose_add_le_exp_mul`,
  `choose_add_mul_le_exp_mul`, `tendsto_choose_add_div_choose`,
  `tendsto_choose_add_mul_div_choose`.
- `\label{lem:bound_sum_A}` (lines 657–751): `akTerm`, `akTerm_div_succ`, `akTerm_ratio_sub_ge`,
  `akTerm_max_ge_and_le`, `tendsto_akTerm_max_div`, `sum_akTerm_le`, `sum_akTerm_le_of_le`.

## Formalization Notes

- **`\label{lem:binom_bound_2}` (`arXiv:2605.26051v1`, lines 552–569)**: The source statement
  writes the hypothesis `a > b` (with `x \ge 2b`) together with the conclusion
  `((x / b - 1) ^ (b - a)) * \binom{x}{a} < \binom{x}{b} < ((x / a) ^ (b - a)) * \binom{x}{a}`.
  The source proof writes `\binom{x}{b} / \binom{x}{a}` as a product from `a + 1` to `b`, which
  applies to `a < b`; when `a > b`, the negative exponent `b - a < 0` reverses the inequality
  direction (`choose_lt_and_gt_counterexample` at `a = 2, b = 1, x = 10`, where
  `\binom{10}{1} = 10 > 9 = (10 / 2) ^ (-1) * \binom{10}{2}`), and downstream applications
  (lines 1972 and 2169) use the reversed `b < a` upper bound with `x / a - 1`. Both repaired
  cases (`a < b` in `choose_gt_and_lt_of_lt` and `b < a` in `choose_lt_and_gt_of_lt`, together
  with the `b = 0`-valid bound `choose_le_inv_div_sub_one_pow_mul_choose`) are formalized.
- **Formalization notes**: In `\label{lem:binom_bound}`, `choose_le_exp_mul_div_pow` makes
  `1 \le k` explicit, while `choose_le_exp_mul_div_pow_all` records the `k = 0` boundary via
  `0 ^ 0 = 1`. In `\label{lem:bound_sum_A}`, part (b) is established explicitly for all `1 \le t`,
  `20 \le u`, and `100 * t \le u ^ 2` (covering both `t < u` and `u \le t`).
-/

public section

namespace Papers.arxiv_2605_26051

open scoped Asymptotics Topology

section FactorialAndBinomialBounds

/-- For every natural number `n`, `(n / exp 1) ^ n ≤ n!`. -/
theorem div_exp_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rw [show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul, mul_one],
    div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos)] at h
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]; linarith

/-- For `1 ≤ k`, `(n.choose k : ℝ) ≤ (exp 1 * n / k) ^ k`. -/
theorem choose_le_exp_mul_div_pow {n k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
    _ ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (div_exp_pow_le_factorial k)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← div_pow, div_div_eq_mul_div, mul_comm (n : ℝ) (Real.exp 1)]

/-- Totalized form of `choose_le_exp_mul_div_pow` valid for all `n, k : ℕ` (using `0 ^ 0 = 1`
at `k = 0`). -/
theorem choose_le_exp_mul_div_pow_all (n k : ℕ) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  rcases k with rfl | k <;> [simp; exact choose_le_exp_mul_div_pow (Nat.succ_pos k)]

private lemma prod_range_mul_div_eq_prod_pow (a b : ℕ) (f : ℕ → ℕ) :
    ∏ i ∈ Finset.range (a * b), f (i / a) = (∏ q ∈ Finset.range b, f q) ^ a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      rw [Nat.mul_succ, Finset.prod_range_add, ih, Finset.prod_range_succ, mul_pow]
      congr 1
      calc ∏ r ∈ Finset.range a, f ((a * b + r) / a) = ∏ _r ∈ Finset.range a, f b :=
            Finset.prod_congr rfl fun r hr ↦ by
              rw [Nat.mul_add_div ha_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
        _ = f b ^ a := by simp

private lemma factorial_pow_sub_le_prod_pow {n k : ℕ} (hk : k < n) :
    n.factorial ^ (n - k) ≤ (∏ j ∈ Finset.Ico k n, (j + 1)) ^ n := by
  set m := n - k
  have hmn : m + k = n := Nat.sub_add_cancel hk.le
  rw [Finset.prod_Ico_eq_prod_range, ← Finset.prod_range_add_one_eq_factorial n,
    ← prod_range_mul_div_eq_prod_pow n m (fun q ↦ k + q + 1),
    ← prod_range_mul_div_eq_prod_pow m n (fun q ↦ q + 1), Nat.mul_comm m n]
  refine Finset.prod_le_prod fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hlt : i < m * (i / n + k + 1) := by
    have hmod := Nat.div_add_mod i n
    have hrem : i % n < n := Nat.mod_lt i (Nat.zero_lt_of_lt hk)
    have hq_lt : i / n < m := by
      by_contra hq; have := Nat.mul_le_mul_left n (le_of_not_gt hq); lia
    have hk_le : k ≤ k * (m - i / n) := Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt hq_lt)
    have hmul : k * (i / n) + k * (m - i / n) = k * m := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hq_lt.le]
    zify [hq_lt.le] at *; nlinarith
  have hdiv : i / m < i / n + k + 1 := Nat.div_lt_of_lt_mul hlt
  lia

/-- Multiplicative falling-factorial lower bound: `(n / exp 1) ^ (n - k) * k! ≤ n!` for `k ≤ n`. -/
theorem div_exp_pow_sub_mul_factorial_le {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ (n - k) * (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · have hn_pos : 0 < n := Nat.zero_lt_of_lt hlt
    have hprod_nat : k.factorial * ∏ j ∈ Finset.Ico k n, (j + 1) = n.factorial := by
      rw [← show ∏ j ∈ Finset.Ico 0 k, (j + 1) = k.factorial by
          rw [Nat.Ico_zero_eq_range, Finset.prod_range_add_one_eq_factorial],
        ← show ∏ j ∈ Finset.Ico 0 n, (j + 1) = n.factorial by
          rw [Nat.Ico_zero_eq_range, Finset.prod_range_add_one_eq_factorial],
        Finset.prod_Ico_consecutive (fun j ↦ j + 1) (Nat.zero_le k) hk]
    have hpow_real : (((n : ℝ) / Real.exp 1) ^ (n - k)) ^ n ≤
        ((∏ j ∈ Finset.Ico k n, (j + 1) : ℕ) : ℝ) ^ n := by
      calc (((n : ℝ) / Real.exp 1) ^ (n - k)) ^ n
          = (((n : ℝ) / Real.exp 1) ^ n) ^ (n - k) := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (n.factorial : ℝ) ^ (n - k) :=
            pow_le_pow_left₀ (by positivity) (div_exp_pow_le_factorial n) (n - k)
        _ ≤ ((∏ j ∈ Finset.Ico k n, (j + 1) : ℕ) : ℝ) ^ n := by
            exact_mod_cast factorial_pow_sub_le_prod_pow hlt
    have hroot := le_of_pow_le_pow_left₀ hn_pos.ne' (by positivity) hpow_real
    have hprod_real : (k.factorial : ℝ) * ((∏ j ∈ Finset.Ico k n, (j + 1) : ℕ) : ℝ) =
        n.factorial := by exact_mod_cast hprod_nat
    linarith [mul_le_mul_of_nonneg_right hroot (by positivity : (0 : ℝ) ≤ k.factorial)]

/-- Division falling-factorial lower bound: `(n / exp 1) ^ (n - k) ≤ n! / k!` for `k ≤ n`. -/
theorem div_exp_pow_sub_le_factorial_div {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ (n - k) ≤ (n.factorial : ℝ) / (k.factorial : ℝ) :=
  (le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mpr (div_exp_pow_sub_mul_factorial_le hk)

end FactorialAndBinomialBounds

section BinomialComparisons

private lemma choose_mul_prod_Ico_eq {a b x : ℕ} (hab : a ≤ b) (hbx : b ≤ x) :
    (x.choose b : ℝ) * ∏ j ∈ Finset.Ico a b, ((j : ℝ) + 1) =
      (x.choose a : ℝ) * ∏ j ∈ Finset.Ico a b, ((x : ℝ) - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hbd : a + d ≤ x := by lia
    have hle : a ≤ a + d := Nat.le_add_right a d
    rw [← Nat.add_assoc, Finset.prod_Ico_succ_top hle, Finset.prod_Ico_succ_top hle]
    have hrec : (x.choose (a + d + 1) : ℝ) * ((a + d : ℝ) + 1) =
        (x.choose (a + d) : ℝ) * ((x : ℝ) - (a + d : ℕ)) := by
      rw [← Nat.cast_sub hbd]; exact_mod_cast Nat.choose_succ_right_eq x (a + d)
    calc (x.choose (a + d + 1) : ℝ) *
          ((∏ j ∈ Finset.Ico a (a + d), ((j : ℝ) + 1)) * (((a + d : ℕ) : ℝ) + 1))
        = ((x.choose (a + d + 1) : ℝ) * ((a + d : ℝ) + 1)) *
            ∏ j ∈ Finset.Ico a (a + d), ((j : ℝ) + 1) := by push_cast; ring
      _ = (x.choose a : ℝ) * ((∏ j ∈ Finset.Ico a (a + d), ((x : ℝ) - j)) *
            ((x : ℝ) - (a + d : ℕ))) := by rw [hrec, mul_right_comm, ih hle hbd]; ring

private lemma choose_eq_choose_mul_prod_Ico_div {a b x : ℕ} (hab : a ≤ b) (hbx : b ≤ x) :
    (x.choose b : ℝ) =
      (x.choose a : ℝ) * ∏ j ∈ Finset.Ico a b, (((x : ℝ) - j) / ((j : ℝ) + 1)) := by
  have hden : 0 < ∏ j ∈ Finset.Ico a b, ((j : ℝ) + 1) := Finset.prod_pos fun _ _ ↦ by positivity
  rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hden.ne']
  exact choose_mul_prod_Ico_eq hab hbx

private lemma choose_eq_choose_mul_prod_Ico_inv_div {a b x : ℕ} (hab : a ≤ b) (hbx : b < x) :
    (x.choose a : ℝ) =
      (x.choose b : ℝ) * ∏ j ∈ Finset.Ico a b, (((j : ℝ) + 1) / ((x : ℝ) - j)) := by
  have hden : 0 < ∏ j ∈ Finset.Ico a b, ((x : ℝ) - j) := Finset.prod_pos fun j hj ↦ by
    have : (j : ℝ) < x := Nat.cast_lt.mpr ((Finset.mem_Ico.mp hj).2.trans hbx); linarith
  rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hden.ne']
  exact (choose_mul_prod_Ico_eq hab hbx.le).symm

/-- Lower comparison bound when `1 ≤ a < b ≤ x`:
`((x : ℝ) / b - 1) ^ (b - a) * x.choose a < x.choose b`. -/
theorem div_sub_one_pow_mul_choose_lt {a b x : ℕ} (ha : 1 ≤ a) (hab : a < b) (hx : b ≤ x) :
    ((x : ℝ) / (b : ℝ) - 1) ^ (b - a) * (x.choose a : ℝ) < (x.choose b : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [div_self (Nat.cast_ne_zero.mpr (by lia)), sub_self,
      zero_pow (Nat.sub_pos_of_lt hab).ne', zero_mul, Nat.choose_self, Nat.cast_one]
    exact zero_lt_one
  · have hxa_pos : (0 : ℝ) < x.choose a := Nat.cast_pos.mpr (Nat.choose_pos (hab.le.trans hx))
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans hab.le)
    have hbase_pos : 0 < (x : ℝ) / (b : ℝ) - 1 := by
      rw [sub_pos, one_lt_div hb_pos]; exact Nat.cast_lt.mpr hlt
    have hprod_lt : ((x : ℝ) / (b : ℝ) - 1) ^ (b - a) <
        ∏ j ∈ Finset.Ico a b, (((x : ℝ) - j) / ((j : ℝ) + 1)) := by
      rw [show ((x : ℝ) / (b : ℝ) - 1) ^ (b - a) =
          ∏ _j ∈ Finset.Ico a b, ((x : ℝ) / (b : ℝ) - 1) by rw [Finset.prod_const, Nat.card_Ico]]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hbase_pos) (fun j hj ↦ ?_)
        (Finset.nonempty_Ico.mpr hab)
      rw [Finset.mem_Ico] at hj
      have hnum_lt : (x : ℝ) - b < (x : ℝ) - j := by
        have : (j : ℝ) < b := Nat.cast_lt.mpr hj.2; linarith
      calc (x : ℝ) / (b : ℝ) - 1 = ((x : ℝ) - b) / b := by field_simp
        _ < ((x : ℝ) - j) / b := div_lt_div_of_pos_right hnum_lt hb_pos
        _ ≤ ((x : ℝ) - j) / ((j : ℝ) + 1) := div_le_div_of_nonneg_left
            (by linarith [Nat.cast_le (α := ℝ).mpr (hj.2.le.trans hx)])
            (by positivity) (by exact_mod_cast hj.2)
    rw [choose_eq_choose_mul_prod_Ico_div hab.le hx, mul_comm (((x : ℝ) / (b : ℝ) - 1) ^ (b - a))]
    exact mul_lt_mul_of_pos_left hprod_lt hxa_pos

/-- Upper comparison bound when `1 ≤ a < b ≤ x`:
`x.choose b < (x / a) ^ (b - a) * x.choose a`. -/
theorem choose_lt_div_pow_mul_choose {a b x : ℕ} (ha : 1 ≤ a) (hab : a < b) (hx : b ≤ x) :
    (x.choose b : ℝ) < ((x : ℝ) / (a : ℝ)) ^ (b - a) * (x.choose a : ℝ) := by
  have hxa_pos : (0 : ℝ) < x.choose a := Nat.cast_pos.mpr (Nat.choose_pos (hab.le.trans hx))
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hprod_lt :
      ∏ j ∈ Finset.Ico a b, (((x : ℝ) - j) / ((j : ℝ) + 1)) < ((x : ℝ) / (a : ℝ)) ^ (b - a) := by
    rw [show ((x : ℝ) / (a : ℝ)) ^ (b - a) = ∏ _j ∈ Finset.Ico a b, ((x : ℝ) / (a : ℝ)) by
        rw [Finset.prod_const, Nat.card_Ico]]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      (Finset.nonempty_Ico.mpr hab)
    · have : (j : ℝ) < x := Nat.cast_lt.mpr ((Finset.mem_Ico.mp hj).2.trans_le hx)
      exact _root_.div_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    · rw [Finset.mem_Ico] at hj
      have ha_lt : (a : ℝ) < (j : ℝ) + 1 := by
        have : (a : ℝ) ≤ j := Nat.cast_le.mpr hj.1; linarith
      calc ((x : ℝ) - j) / ((j : ℝ) + 1) < (x : ℝ) / ((j : ℝ) + 1) := by
            refine div_lt_div_of_pos_right ?_ (by positivity)
            have : (0 : ℝ) < j := Nat.cast_pos.mpr (lt_of_lt_of_le ha hj.1); linarith
        _ ≤ (x : ℝ) / a := div_le_div_of_nonneg_left (Nat.cast_nonneg x) ha_pos ha_lt.le
  rw [choose_eq_choose_mul_prod_Ico_div hab.le hx, mul_comm (((x : ℝ) / (a : ℝ)) ^ (b - a))]
  exact mul_lt_mul_of_pos_left hprod_lt hxa_pos

/-- Repaired upward comparison (`a < b`) for binomial coefficients: for `1 ≤ a`, `a < b`, `b ≤ x`,
`((x / b - 1) ^ (b - a)) * x.choose a < x.choose b < (x / a) ^ (b - a) * x.choose a`. -/
theorem choose_gt_and_lt_of_lt {a b x : ℕ} (ha : 1 ≤ a) (hab : a < b) (hx : b ≤ x) :
    ((x : ℝ) / (b : ℝ) - 1) ^ (b - a) * (x.choose a : ℝ) < (x.choose b : ℝ) ∧
      (x.choose b : ℝ) < ((x : ℝ) / (a : ℝ)) ^ (b - a) * (x.choose a : ℝ) :=
  ⟨div_sub_one_pow_mul_choose_lt ha hab hx, choose_lt_div_pow_mul_choose ha hab hx⟩

/-- Strict downward upper bound (`b < a < x`, valid even at `b = 0`):
`x.choose b < ((x / a - 1)⁻¹) ^ (a - b) * x.choose a`. -/
theorem choose_lt_inv_div_sub_one_pow_mul_choose {a b x : ℕ} (hba : b < a) (hx : a < x) :
    (x.choose b : ℝ) < (((x : ℝ) / (a : ℝ) - 1)⁻¹) ^ (a - b) * (x.choose a : ℝ) := by
  have hxa_pos : (0 : ℝ) < x.choose a := Nat.cast_pos.mpr (Nat.choose_pos hx.le)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hba)
  have hprod_lt : ∏ j ∈ Finset.Ico b a, (((j : ℝ) + 1) / ((x : ℝ) - j)) <
      (((x : ℝ) / (a : ℝ) - 1)⁻¹) ^ (a - b) := by
    rw [show (((x : ℝ) / (a : ℝ) - 1)⁻¹) ^ (a - b) =
        ∏ _j ∈ Finset.Ico b a, (((x : ℝ) / (a : ℝ) - 1)⁻¹) by rw [Finset.prod_const, Nat.card_Ico]]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun j hj ↦ _root_.div_pos (by positivity) (by
        have : (j : ℝ) < x := Nat.cast_lt.mpr ((Finset.mem_Ico.mp hj).2.trans hx); linarith))
      (fun j hj ↦ ?_) (Finset.nonempty_Ico.mpr hba)
    rw [Finset.mem_Ico] at hj
    have hx_sub_a_pos : 0 < (x : ℝ) - a := by have : (a : ℝ) < x := Nat.cast_lt.mpr hx; linarith
    have hden_lt : (x : ℝ) - a < (x : ℝ) - j := by
      have : (j : ℝ) < a := Nat.cast_lt.mpr hj.2; linarith
    rw [show ((x : ℝ) / (a : ℝ) - 1)⁻¹ = (a : ℝ) / ((x : ℝ) - a) by field_simp]
    exact (div_lt_div_of_pos_left (by positivity) hx_sub_a_pos hden_lt).trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast hj.2) hx_sub_a_pos.le)
  rw [choose_eq_choose_mul_prod_Ico_inv_div hba.le hx,
    mul_comm ((((x : ℝ) / (a : ℝ) - 1)⁻¹) ^ (a - b))]
  exact mul_lt_mul_of_pos_left hprod_lt hxa_pos

/-- Weak downward upper bound (`b ≤ a < x`, valid at `b = 0` and `b = a`):
`x.choose b ≤ ((x / a - 1)⁻¹) ^ (a - b) * x.choose a`. -/
theorem choose_le_inv_div_sub_one_pow_mul_choose {a b x : ℕ} (hba : b ≤ a) (hx : a < x) :
    (x.choose b : ℝ) ≤ (((x : ℝ) / (a : ℝ) - 1)⁻¹) ^ (a - b) * (x.choose a : ℝ) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · exact (choose_lt_inv_div_sub_one_pow_mul_choose hlt hx).le

/-- Strict downward lower bound (`1 ≤ b < a ≤ x`):
`((x / b)⁻¹) ^ (a - b) * x.choose a < x.choose b`. -/
theorem inv_div_pow_mul_choose_lt {a b x : ℕ} (hb : 1 ≤ b) (hba : b < a) (hx : a ≤ x) :
    (((x : ℝ) / (b : ℝ))⁻¹) ^ (a - b) * (x.choose a : ℝ) < (x.choose b : ℝ) := by
  have hxa_pos : (0 : ℝ) < x.choose a := Nat.cast_pos.mpr (Nat.choose_pos hx)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hba) hx)
  have hbase_pos : 0 < ((x : ℝ) / (b : ℝ))⁻¹ := by positivity
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [Nat.choose_self, Nat.cast_one, mul_one]
    have hdiv_lt : ((a : ℝ) / (b : ℝ))⁻¹ < 1 := by
      rw [inv_div]; exact (div_lt_one hx_pos).mpr (Nat.cast_lt.mpr hba)
    exact (pow_lt_one₀ hbase_pos.le hdiv_lt (Nat.sub_pos_of_lt hba).ne').trans_le
      (by exact_mod_cast Nat.choose_pos hba.le)
  · have hprod_lt : (((x : ℝ) / (b : ℝ))⁻¹) ^ (a - b) <
        ∏ j ∈ Finset.Ico b a, (((j : ℝ) + 1) / ((x : ℝ) - j)) := by
      rw [show (((x : ℝ) / (b : ℝ))⁻¹) ^ (a - b) =
          ∏ _j ∈ Finset.Ico b a, (((x : ℝ) / (b : ℝ))⁻¹) by rw [Finset.prod_const, Nat.card_Ico]]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hbase_pos) (fun j hj ↦ ?_)
        (Finset.nonempty_Ico.mpr hba)
      rw [Finset.mem_Ico] at hj; rw [inv_div]
      have hj1_gt : (b : ℝ) < (j : ℝ) + 1 := by
        have : (b : ℝ) ≤ j := Nat.cast_le.mpr hj.1; linarith
      have hx_sub_pos : 0 < (x : ℝ) - j := by
        have : (j : ℝ) < x := Nat.cast_lt.mpr (hj.2.trans hlt); linarith
      have hsub_lt : (x : ℝ) - j < x := by
        have : (0 : ℝ) < j := Nat.cast_pos.mpr (lt_of_lt_of_le hb hj.1); linarith
      exact (div_lt_div_of_pos_right hj1_gt hx_pos).trans_le
        (div_le_div_of_nonneg_left (by positivity) hx_sub_pos hsub_lt.le)
    rw [choose_eq_choose_mul_prod_Ico_inv_div hba.le hlt,
      mul_comm ((((x : ℝ) / (b : ℝ))⁻¹) ^ (a - b))]
    exact mul_lt_mul_of_pos_left hprod_lt hxa_pos

/-- Repaired downward comparison (`b < a`) for binomial coefficients: for `1 ≤ b < a < x`,
`((x / b)⁻¹) ^ (a - b) * x.choose a < x.choose b < ((x / a - 1)⁻¹) ^ (a - b) * x.choose a`. -/
theorem choose_lt_and_gt_of_lt {a b x : ℕ} (hb : 1 ≤ b) (hba : b < a) (hx : a < x) :
    (((x : ℝ) / (b : ℝ))⁻¹) ^ (a - b) * (x.choose a : ℝ) < (x.choose b : ℝ) ∧
      (x.choose b : ℝ) < (((x : ℝ) / (a : ℝ) - 1)⁻¹) ^ (a - b) * (x.choose a : ℝ) :=
  ⟨inv_div_pow_mul_choose_lt hb hba hx.le, choose_lt_inv_div_sub_one_pow_mul_choose hba hx⟩

/-- Counterexample showing that the literal `a > b` orientation in `\label{lem:binom_bound_2}`
(`((x / b - 1) ^ (b - a)) * choose x a < choose x b < (x / a) ^ (b - a) * choose x a`) fails
at `a = 2`, `b = 1`, `x = 10` (satisfying `1 ≤ a`, `1 ≤ b`, `b < a`, `2 * b ≤ x`), where
`choose 10 1 = 10 > 9 = (10 / 2) ^ (-1 : ℤ) * choose 10 2`. -/
theorem choose_lt_and_gt_counterexample :
    let a : ℕ := 2
    let b : ℕ := 1
    let x : ℕ := 10
    1 ≤ a ∧ 1 ≤ b ∧ b < a ∧ 2 * b ≤ x ∧
      (((x : ℝ) / (a : ℝ)) ^ ((b : ℤ) - (a : ℤ))) * (x.choose a : ℝ) < (x.choose b : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h1 : Nat.choose 10 1 = 10 := by decide
  have h2 : Nat.choose 10 2 = 45 := by decide
  rw [h1, h2]
  norm_num

end BinomialComparisons

section CloseBinomial

/-- Non-asymptotic close-binomial upper bound: for `b ≤ a`,
`(a + b).choose b ≤ exp (b ^ 2 / (a - b + 1)) * a.choose b`. -/
theorem choose_add_le_exp_mul {a b : ℕ} (hb : b ≤ a) :
    ((a + b).choose b : ℝ) ≤
      Real.exp ((b : ℝ) ^ 2 / ((a : ℝ) - (b : ℝ) + 1)) * (a.choose b : ℝ) := by
  have hcast_prod : ∀ c, b ≤ c →
      (c.choose b : ℝ) * (b.factorial : ℝ) = ∏ j ∈ Finset.range b, ((c : ℝ) - j) := by
    intro c hbc
    have hnat : c.choose b * b.factorial = ∏ j ∈ Finset.range b, (c - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hp : ((∏ j ∈ Finset.range b, (c - j) : ℕ) : ℝ) =
        ∏ j ∈ Finset.range b, ((c : ℝ) - j) := by
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hbc)
    rw [← hp]; exact_mod_cast hnat
  have hprod_eq : ((a + b).choose b : ℝ) * ∏ j ∈ Finset.range b, ((a : ℝ) - j) =
      (a.choose b : ℝ) * ∏ j ∈ Finset.range b, ((a : ℝ) + b - j) := by
    have hsum_cast : ∏ j ∈ Finset.range b, (((a + b : ℕ) : ℝ) - j) =
        ∏ j ∈ Finset.range b, ((a : ℝ) + b - j) :=
      Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [← hsum_cast, ← hcast_prod (a + b) (Nat.le_add_left b a), ← hcast_prod a hb]; ring
  have hden_pos : 0 < ∏ j ∈ Finset.range b, ((a : ℝ) - j) := Finset.prod_pos fun j hj ↦ by
    have : (j : ℝ) < a := Nat.cast_lt.mpr ((Finset.mem_range.mp hj).trans_le hb); linarith
  have hratio : ((a + b).choose b : ℝ) =
      (a.choose b : ℝ) * ∏ j ∈ Finset.range b, (((a : ℝ) + b - j) / ((a : ℝ) - j)) := by
    rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hden_pos.ne']; exact hprod_eq
  have hgap_pos : 0 < (a : ℝ) - b + 1 := by have : (b : ℝ) ≤ a := Nat.cast_le.mpr hb; linarith
  have hterm_le : ∀ j ∈ Finset.range b,
      ((a : ℝ) + b - j) / ((a : ℝ) - j) ≤ Real.exp ((b : ℝ) / ((a : ℝ) - b + 1)) := by
    intro j hj
    have hj1_le : (j : ℝ) + 1 ≤ b := by exact_mod_cast Finset.mem_range.mp hj
    have hsub_pos : 0 < (a : ℝ) - j := lt_of_lt_of_le hgap_pos (by linarith)
    calc ((a : ℝ) + b - j) / ((a : ℝ) - j) = 1 + (b : ℝ) / ((a : ℝ) - j) := by field_simp; ring
      _ ≤ (b : ℝ) / ((a : ℝ) - b + 1) + 1 := by
          have : (b : ℝ) / ((a : ℝ) - j) ≤ (b : ℝ) / ((a : ℝ) - b + 1) := by gcongr; linarith
          linarith
      _ ≤ Real.exp ((b : ℝ) / ((a : ℝ) - b + 1)) := Real.add_one_le_exp _
  have hprod_le : ∏ j ∈ Finset.range b, (((a : ℝ) + b - j) / ((a : ℝ) - j)) ≤
      Real.exp ((b : ℝ) ^ 2 / ((a : ℝ) - b + 1)) := by
    calc ∏ j ∈ Finset.range b, (((a : ℝ) + b - j) / ((a : ℝ) - j))
        ≤ ∏ _j ∈ Finset.range b, Real.exp ((b : ℝ) / ((a : ℝ) - b + 1)) :=
          Finset.prod_le_prod₀ (fun j hj ↦ _root_.div_nonneg
            (by have : (j : ℝ) < a := Nat.cast_lt.mpr ((Finset.mem_range.mp hj).trans_le hb)
                linarith [Nat.cast_nonneg (α := ℝ) b])
            (by have : (j : ℝ) < a := Nat.cast_lt.mpr ((Finset.mem_range.mp hj).trans_le hb)
                linarith)) hterm_le
      _ = Real.exp ((b : ℝ) ^ 2 / ((a : ℝ) - b + 1)) := by
          simp only [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]; congr 1; ring
  rw [hratio, mul_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)

/-- Iterated non-asymptotic close-binomial upper bound: for `b ≤ a` and `k : ℕ`,
`(a + k * b).choose b ≤ exp (k * b ^ 2 / (a - b + 1)) * a.choose b`. -/
theorem choose_add_mul_le_exp_mul {a b : ℕ} (hb : b ≤ a) (k : ℕ) :
    ((a + k * b).choose b : ℝ) ≤
      Real.exp ((k : ℝ) * (b : ℝ) ^ 2 / ((a : ℝ) - (b : ℝ) + 1)) * (a.choose b : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := choose_add_le_exp_mul (hb.trans (Nat.le_add_right a (k * b)))
    have hgap_pos : 0 < (a : ℝ) - b + 1 := by have : (b : ℝ) ≤ a := Nat.cast_le.mpr hb; linarith
    have hexp_le : Real.exp ((b : ℝ) ^ 2 / (((a + k * b : ℕ) : ℝ) - b + 1)) ≤
        Real.exp ((b : ℝ) ^ 2 / ((a : ℝ) - b + 1)) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) hgap_pos ?_)
      have : (a : ℝ) ≤ ((a + k * b : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a (k * b)
      linarith
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    calc (((a + k * b) + b).choose b : ℝ)
        ≤ Real.exp ((b : ℝ) ^ 2 / ((a : ℝ) - b + 1)) * ((a + k * b).choose b : ℝ) :=
          hstep.trans (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _))
      _ ≤ Real.exp ((b : ℝ) ^ 2 / ((a : ℝ) - b + 1)) *
            (Real.exp ((k : ℝ) * (b : ℝ) ^ 2 / ((a : ℝ) - b + 1)) * (a.choose b : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * (b : ℝ) ^ 2 / ((a : ℝ) - b + 1)) * (a.choose b : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf

/-- Iterated asymptotic close-binomial lemma: if `a i → ∞` and `b i = o(√(a i))`, then for every
constant `k : ℕ`, `(a i + k * b i).choose (b i) / (a i).choose (b i) → 1`. -/
theorem tendsto_choose_add_mul_div_choose {ι : Type*} {l : Filter ι} {a b : ι → ℕ}
    (ha : Filter.Tendsto (fun i ↦ (a i : ℝ)) l Filter.atTop)
    (hb : (fun i ↦ (b i : ℝ)) =o[l] (fun i ↦ Real.sqrt (a i))) (k : ℕ) :
    Filter.Tendsto
      (fun i ↦ ((a i + k * b i).choose (b i) : ℝ) / ((a i).choose (b i) : ℝ)) l (𝓝 1) := by
  have hdiv0 := hb.tendsto_div_nhds_zero
  have ha4 : ∀ᶠ i in l, (4 : ℝ) ≤ a i := ha.eventually_ge_atTop 4
  have hb_half : ∀ᶠ i in l, |(b i : ℝ) / Real.sqrt (a i)| < 1 / 2 :=
    (hdiv0.abs.eventually_lt_const (by norm_num : |(0 : ℝ)| < 1 / 2)).mono fun _ hi ↦ by
      simpa using hi
  have h_ev : ∀ᶠ i in l, b i ≤ a i ∧ (1 / 2 : ℝ) * (a i : ℝ) ≤ (a i : ℝ) - (b i : ℝ) + 1 ∧
      0 < (a i : ℝ) := by
    filter_upwards [ha4, hb_half] with i hai hbi
    have hsqrt_pos : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_le : Real.sqrt (a i) ≤ a i := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have : (b i : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (a i) := by
      have := (abs_lt.mp hbi).2; rw [div_lt_iff₀ hsqrt_pos] at this; linarith
    exact ⟨by exact_mod_cast (by linarith : (b i : ℝ) ≤ a i), by linarith, by linarith⟩
  have hsq_zero : Filter.Tendsto (fun i ↦ ((b i : ℝ) ^ 2) / (a i : ℝ)) l (𝓝 0) := by
    have hpow := hdiv0.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hpow
    exact hpow.congr' (ha4.mono fun i hi ↦ by rw [div_pow, Real.sq_sqrt (by linarith)])
  have hexp_arg_zero : Filter.Tendsto
      (fun i ↦ (k : ℝ) * (b i : ℝ) ^ 2 / ((a i : ℝ) - (b i : ℝ) + 1)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsq_zero.const_mul (2 * (k : ℝ)))
      (h_ev.mono fun i ⟨_, _, hai⟩ ↦ _root_.div_nonneg (by positivity) (by linarith))
      (h_ev.mono fun i ⟨_, hgap, hai⟩ ↦ ?_)
    calc (k : ℝ) * (b i : ℝ) ^ 2 / ((a i : ℝ) - (b i : ℝ) + 1)
        ≤ (k : ℝ) * (b i : ℝ) ^ 2 / ((1 / 2 : ℝ) * (a i : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hgap
      _ = (2 * (k : ℝ)) * (((b i : ℝ) ^ 2) / (a i : ℝ)) := by ring
  have hexp_one : Filter.Tendsto
      (fun i ↦ Real.exp ((k : ℝ) * (b i : ℝ) ^ 2 / ((a i : ℝ) - (b i : ℝ) + 1))) l (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hexp_arg_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_one
    (h_ev.mono fun i ⟨hb_le, _, _⟩ ↦ by
      rw [one_le_div (Nat.cast_pos.mpr (Nat.choose_pos hb_le))]
      exact_mod_cast Nat.choose_le_choose (b i) (Nat.le_add_right (a i) (k * b i)))
    (h_ev.mono fun i ⟨hb_le, _, _⟩ ↦ by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hb_le))]
      exact choose_add_mul_le_exp_mul hb_le k)

/-- Asymptotic close-binomial lemma: if `a i → ∞` and `b i = o(√(a i))`, then
`(a i + b i).choose (b i) / (a i).choose (b i) → 1`. -/
theorem tendsto_choose_add_div_choose {ι : Type*} {l : Filter ι} {a b : ι → ℕ}
    (ha : Filter.Tendsto (fun i ↦ (a i : ℝ)) l Filter.atTop)
    (hb : (fun i ↦ (b i : ℝ)) =o[l] (fun i ↦ Real.sqrt (a i))) :
    Filter.Tendsto
      (fun i ↦ ((a i + b i).choose (b i) : ℝ) / ((a i).choose (b i) : ℝ)) l (𝓝 1) := by
  simpa only [one_mul] using tendsto_choose_add_mul_div_choose ha hb 1

end CloseBinomial

section SumAkTerm

/-- The binomial-factorial term `binom(t, j) * (u - j)!` arising in layer bounds. -/
noncomputable def akTerm (t u j : ℕ) : ℝ :=
  (t.choose j : ℝ) * ((u - j).factorial : ℝ)

/-- Definitional unfolding of `akTerm`. -/
theorem akTerm_def (t u j : ℕ) :
    akTerm t u j = (t.choose j : ℝ) * ((u - j).factorial : ℝ) := by rfl

@[simp, grind =]
theorem akTerm_apply (t u j : ℕ) :
    akTerm t u j = (t.choose j : ℝ) * ((u - j).factorial : ℝ) := by rfl

/-- `akTerm t u j` is always nonnegative. -/
theorem akTerm_nonneg (t u j : ℕ) : 0 ≤ akTerm t u j := by rw [akTerm_def]; positivity

/-- `akTerm t u j` is strictly positive whenever `j ≤ t`. -/
theorem akTerm_pos {t u j : ℕ} (hj : j ≤ t) : 0 < akTerm t u j := by
  rw [akTerm_def]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- `akTerm t u j = 0` when `t < j`. -/
theorem akTerm_eq_zero {t u j : ℕ} (hj : t < j) : akTerm t u j = 0 := by
  rw [akTerm_def, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul]

/-- Consecutive ratio of `akTerm`: for `j < t` and `j < u`,
`akTerm t u j / akTerm t u (j + 1) = (j + 1) * (u - j) / (t - j)`. -/
theorem akTerm_div_succ {t u j : ℕ} (hjt : j < t) (hju : j < u) :
    akTerm t u j / akTerm t u (j + 1) = ((j : ℝ) + 1) * ((u : ℝ) - j) / ((t : ℝ) - j) := by
  rw [akTerm_def, akTerm_def]
  have hfac : ((u - j).factorial : ℝ) = ((u : ℝ) - j) * ((u - (j + 1)).factorial : ℝ) := by
    rw [← Nat.cast_sub hju.le]
    exact_mod_cast (by rw [show u - j = (u - (j + 1)) + 1 by lia, Nat.factorial_succ])
  have hch_real : (t.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (t.choose j : ℝ) * ((t : ℝ) - j) := by
    rw [← Nat.cast_sub hjt.le]; exact_mod_cast Nat.choose_succ_right_eq t j
  have hc_pos : (0 : ℝ) < t.choose (j + 1) := Nat.cast_pos.mpr (Nat.choose_pos hjt)
  have hf_pos : (0 : ℝ) < (u - (j + 1)).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have htj_ne : (t : ℝ) - j ≠ 0 := by have : (j : ℝ) < t := Nat.cast_lt.mpr hjt; linarith
  rw [hfac, show (t.choose j : ℝ) * (((u : ℝ) - j) * ((u - (j + 1)).factorial : ℝ)) /
      ((t.choose (j + 1) : ℝ) * ((u - (j + 1)).factorial : ℝ)) =
      (t.choose j : ℝ) * ((u : ℝ) - j) / (t.choose (j + 1) : ℝ) by field_simp,
    div_eq_div_iff hc_pos.ne' htj_ne]
  calc (t.choose j : ℝ) * ((u : ℝ) - j) * ((t : ℝ) - j)
      = ((t.choose j : ℝ) * ((t : ℝ) - j)) * ((u : ℝ) - j) := by ring
    _ = ((j : ℝ) + 1) * ((u : ℝ) - j) * (t.choose (j + 1) : ℝ) := by rw [← hch_real]; ring

private lemma akTerm_ratio_diff_eq {t u a b : ℕ} (hab : a < b) (hbt : b < t) (hbu : b < u) :
    akTerm t u b / akTerm t u (b + 1) - akTerm t u a / akTerm t u (a + 1) =
      ((b : ℝ) - a) * ((t : ℝ) * u + (a : ℝ) * b - a * t - b * t - t + u) /
        (((t : ℝ) - a) * ((t : ℝ) - b)) := by
  rw [akTerm_div_succ hbt hbu, akTerm_div_succ (hab.trans hbt) (hab.trans hbu)]
  have hta : (t : ℝ) - a ≠ 0 := by have : (a : ℝ) < t := Nat.cast_lt.mpr (hab.trans hbt); linarith
  have htb : (t : ℝ) - b ≠ 0 := by have : (b : ℝ) < t := Nat.cast_lt.mpr hbt; linarith
  field_simp; ring

/-- Strict monotonicity of the consecutive ratio `akTerm t u j / akTerm t u (j + 1)` on
`0 ≤ j ≤ u / 2` with `j < t`. -/
theorem akTerm_div_succ_lt_of_lt {t u a b : ℕ} (hab : a < b) (hbu : b ≤ u / 2) (hbt : b < t) :
    akTerm t u a / akTerm t u (a + 1) < akTerm t u b / akTerm t u (b + 1) := by
  rw [← sub_pos, akTerm_ratio_diff_eq hab hbt (by lia : b < u)]
  have hba : 0 < (b : ℝ) - a := by have : (a : ℝ) < b := Nat.cast_lt.mpr hab; linarith
  have hsum : (a : ℝ) + b + 1 ≤ u := by exact_mod_cast (by lia : a + b + 1 ≤ u)
  have hnum : 0 < (t : ℝ) * u + (a : ℝ) * b - a * t - b * t - t + u := by
    rw [show (t : ℝ) * u + (a : ℝ) * b - a * t - b * t - t + u =
        (t : ℝ) * ((u : ℝ) - ((a : ℝ) + b + 1)) + (a : ℝ) * b + u by ring]
    have : 0 ≤ (t : ℝ) * ((u : ℝ) - ((a : ℝ) + b + 1)) :=
      mul_nonneg (Nat.cast_nonneg t) (by linarith)
    have : (0 : ℝ) < u := Nat.cast_pos.mpr (by lia)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)]
  exact _root_.div_pos (mul_pos hba hnum) (mul_pos
    (by have : (a : ℝ) < t := Nat.cast_lt.mpr (hab.trans hbt); linarith)
    (by have : (b : ℝ) < t := Nat.cast_lt.mpr hbt; linarith))

/-- Quantitative linear growth of the consecutive ratio `akTerm t u j / akTerm t u (j + 1)` on
`[0, min (u / 10) (t - 1)]`. -/
theorem akTerm_ratio_sub_ge {t u a b : ℕ} (hab : a < b) (hb : b < min (u / 10 + 1) t) :
    ((b : ℝ) - a) * ((u : ℝ) / (2 * t)) ≤
      akTerm t u b / akTerm t u (b + 1) - akTerm t u a / akTerm t u (a + 1) := by
  have hbt : b < t := by lia
  rw [akTerm_ratio_diff_eq hab hbt (by lia : b < u)]
  have hsum_le : (a : ℝ) + b + 1 ≤ (u : ℝ) / 5 := by
    have : (a : ℝ) + b + 1 ≤ 2 * ((u / 10 : ℕ) : ℝ) := by
      exact_mod_cast (by lia : a + b + 1 ≤ 2 * (u / 10))
    have : ((u / 10 : ℕ) : ℝ) * 10 ≤ u := by exact_mod_cast Nat.div_mul_le_self u 10
    linarith
  have hnum_ge : (1 / 2 : ℝ) * t * u ≤ (t : ℝ) * u + (a : ℝ) * b - a * t - b * t - t + u := by
    rw [show (t : ℝ) * u + (a : ℝ) * b - a * t - b * t - t + u =
        (t : ℝ) * ((u : ℝ) - ((a : ℝ) + b + 1)) + (a : ℝ) * b + u by ring]
    have := mul_le_mul_of_nonneg_left (by linarith : (4 / 5 : ℝ) * u ≤ u - ((a : ℝ) + b + 1))
      (Nat.cast_nonneg t)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) u)]
  have hden_pos : 0 < ((t : ℝ) - a) * ((t : ℝ) - b) := mul_pos
    (by have : (a : ℝ) < t := Nat.cast_lt.mpr (hab.trans hbt); linarith)
    (by have : (b : ℝ) < t := Nat.cast_lt.mpr hbt; linarith)
  have hden_le : ((t : ℝ) - a) * ((t : ℝ) - b) ≤ (t : ℝ) ^ 2 := by
    have : (a : ℝ) < t := Nat.cast_lt.mpr (hab.trans hbt)
    have : (b : ℝ) < t := Nat.cast_lt.mpr hbt
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hba : 0 ≤ (b : ℝ) - a := by have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab.le; linarith
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le b) hbt)
  calc ((b : ℝ) - a) * ((u : ℝ) / (2 * t))
      = ((b : ℝ) - a) * ((1 / 2 : ℝ) * t * u) / (t : ℝ) ^ 2 := by field_simp
    _ ≤ ((b : ℝ) - a) * ((t : ℝ) * u + (a : ℝ) * b - a * t - b * t - t + u) / (t : ℝ) ^ 2 := by
        gcongr
    _ ≤ ((b : ℝ) - a) * ((t : ℝ) * u + (a : ℝ) * b - a * t - b * t - t + u) /
          (((t : ℝ) - a) * ((t : ℝ) - b)) := div_le_div_of_nonneg_left
        (mul_nonneg hba ((by positivity : 0 ≤ (1 / 2 : ℝ) * t * u).trans hnum_ge)) hden_pos hden_le

private lemma akTerm_max_prev_mul_le {t u m j₀ : ℕ} (hm : m ≤ u / 2)
    (hj₀_mem : j₀ ∈ Finset.range (m + 1))
    (hj₀_max : ∀ j ∈ Finset.range (m + 1), akTerm t u j ≤ akTerm t u j₀) :
    j₀ ≤ t ∧ (1 ≤ j₀ → (j₀ : ℝ) * ((u : ℝ) - ((j₀ - 1 : ℕ) : ℝ)) ≤ (t : ℝ)) := by
  have hj₀_le_t : j₀ ≤ t := by
    by_contra hgt
    have h0 := hj₀_max 0 (Finset.mem_range.mpr (Nat.succ_pos _))
    rw [akTerm_eq_zero (lt_of_not_ge hgt)] at h0
    exact (akTerm_pos (Nat.zero_le t)).not_ge h0
  refine ⟨hj₀_le_t, fun hj₀_pos ↦ ?_⟩
  have hj_lt_m : j₀ - 1 < m := by rw [Finset.mem_range] at hj₀_mem; lia
  have hsucc : j₀ - 1 + 1 = j₀ := Nat.sub_add_cancel hj₀_pos
  have hr : akTerm t u (j₀ - 1) / akTerm t u ((j₀ - 1) + 1) ≤ 1 := by
    simpa [hsucc] using
      (div_le_one (akTerm_pos hj₀_le_t)).mpr (hj₀_max (j₀ - 1) (Finset.mem_range.mpr (by lia)))
  rw [akTerm_div_succ (by lia) (by lia), div_le_one (by
      have : ((j₀ - 1 : ℕ) : ℝ) < t := Nat.cast_lt.mpr (by lia); linarith),
    show (((j₀ - 1 : ℕ) : ℝ) + 1) = j₀ by exact_mod_cast hsucc] at hr
  linarith [Nat.cast_nonneg (α := ℝ) (j₀ - 1)]

private lemma akTerm_max_le_two_mul_div_on {t u m j₀ : ℕ} (hu : 1 ≤ u) (hm : m ≤ u / 2)
    (hj₀_mem : j₀ ∈ Finset.range (m + 1))
    (hj₀_max : ∀ j ∈ Finset.range (m + 1), akTerm t u j ≤ akTerm t u j₀) :
    j₀ ≤ t ∧ (j₀ : ℝ) ≤ 2 * (t : ℝ) / u := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have ⟨hj₀_le_t, hprev⟩ := akTerm_max_prev_mul_le hm hj₀_mem hj₀_max
  refine ⟨hj₀_le_t, ?_⟩
  rcases eq_or_ne j₀ 0 with rfl | hj₀_ne
  · rw [Nat.cast_zero]; positivity
  have hj_lt_m : j₀ - 1 < m := by rw [Finset.mem_range] at hj₀_mem; lia
  have hsub_u : (u : ℝ) / 2 ≤ (u : ℝ) - ((j₀ - 1 : ℕ) : ℝ) := by
    have : 2 * ((j₀ - 1 : ℕ) : ℝ) ≤ u := by exact_mod_cast (by lia : 2 * (j₀ - 1) ≤ u)
    linarith
  have hmul : (j₀ : ℝ) * ((u : ℝ) / 2) ≤ t :=
    (mul_le_mul_of_nonneg_left hsub_u (Nat.cast_nonneg j₀)).trans
      (hprev (Nat.pos_of_ne_zero hj₀_ne))
  rw [le_div_iff₀ hu_pos]; linarith

/-- Any maximizer `j₀ ≤ u / 2` of `akTerm t u` on `Finset.range (u / 2 + 1)` satisfies
`j₀ ≤ 2 * t / u` (when `1 ≤ u`). -/
theorem akTerm_max_le_two_mul_div {t u j₀ : ℕ} (hu : 1 ≤ u)
    (hj₀_mem : j₀ ∈ Finset.range (u / 2 + 1))
    (hj₀_max : ∀ j ∈ Finset.range (u / 2 + 1), akTerm t u j ≤ akTerm t u j₀) :
    (j₀ : ℝ) ≤ 2 * (t : ℝ) / u :=
  (akTerm_max_le_two_mul_div_on hu le_rfl hj₀_mem hj₀_max).2

/-- Quantitative location of a maximizer `j₀ ∈ [0, u / 2]` of `akTerm t u` when
`1 ≤ t`, `5 ≤ u`, and `6 * t ≤ u ^ 2`. -/
theorem akTerm_max_ge_and_le {t u j₀ : ℕ} (ht : 1 ≤ t) (hu : 5 ≤ u) (htu : 6 * t ≤ u ^ 2)
    (hj₀_mem : j₀ ∈ Finset.range (u / 2 + 1))
    (hj₀_max : ∀ j ∈ Finset.range (u / 2 + 1), akTerm t u j ≤ akTerm t u j₀) :
    (t : ℝ) / u - 2 * t / u ^ 2 - 1 ≤ j₀ ∧ (j₀ : ℝ) ≤ (t : ℝ) / ((u : ℝ) - 2 * t / u) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by lia)
  have ⟨_, hle2⟩ := akTerm_max_le_two_mul_div_on (by lia) le_rfl hj₀_mem hj₀_max
  have htu_r : 6 * (t : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast htu
  have hj₀_lt_u2 : j₀ < u / 2 := by
    have h1 : 2 * (t : ℝ) / u * 3 ≤ u := by rw [div_mul_eq_mul_div, div_le_iff₀ hu_pos]; nlinarith
    have h2 : (u : ℝ) < 3 * ((u - 1 : ℕ) : ℝ) / 2 := by
      have : (5 : ℝ) ≤ u := by exact_mod_cast hu
      rw [Nat.cast_sub (by omega : 1 ≤ u)]; linarith
    have : 2 * j₀ < u - 1 := by exact_mod_cast (by linarith : 2 * (j₀ : ℝ) < (u - 1 : ℕ))
    lia
  have hj₀_lt_t : j₀ < t := by
    have h2u : 2 * (t : ℝ) / u < t := by
      rw [div_lt_iff₀ hu_pos]
      have : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have : (2 : ℝ) < u := by exact_mod_cast (by lia : 2 < u)
      nlinarith
    exact_mod_cast hle2.trans_lt h2u
  have hratio_ge : 1 ≤ akTerm t u j₀ / akTerm t u (j₀ + 1) :=
    (one_le_div (akTerm_pos hj₀_lt_t)).mpr (hj₀_max (j₀ + 1) (Finset.mem_range.mpr (by lia)))
  rw [akTerm_div_succ hj₀_lt_t (by lia), one_le_div (by
      have : (j₀ : ℝ) < t := Nat.cast_lt.mpr hj₀_lt_t; linarith)] at hratio_ge
  have hlow : (t : ℝ) / u - 2 * t / u ^ 2 - 1 ≤ j₀ := by
    have := mul_le_mul_of_nonneg_left
      (by linarith [Nat.cast_nonneg (α := ℝ) j₀] : (u : ℝ) - j₀ ≤ u)
      (by positivity : 0 ≤ (j₀ : ℝ) + 1)
    have hdiv : ((t : ℝ) - 2 * (t : ℝ) / u) / u ≤ (j₀ : ℝ) + 1 := by
      rw [div_le_iff₀ hu_pos]; linarith
    rw [show ((t : ℝ) - 2 * (t : ℝ) / u) / u = (t : ℝ) / u - 2 * t / u ^ 2 by field_simp] at hdiv
    linarith
  have hden_pos : 0 < (u : ℝ) - 2 * t / u := by
    have : 2 * (t : ℝ) / u < u := by rw [div_lt_iff₀ hu_pos]; nlinarith
    linarith
  refine ⟨hlow, ?_⟩
  rcases eq_or_ne j₀ 0 with rfl | hj₀_ne
  · rw [Nat.cast_zero]; exact _root_.div_nonneg (Nat.cast_nonneg t) hden_pos.le
  · have hprev := (akTerm_max_prev_mul_le le_rfl hj₀_mem hj₀_max).2 (Nat.pos_of_ne_zero hj₀_ne)
    have hsub_u_ge : (u : ℝ) - 2 * t / u ≤ (u : ℝ) - ((j₀ - 1 : ℕ) : ℝ) := by
      have : ((j₀ - 1 : ℕ) : ℝ) ≤ j₀ := by exact_mod_cast Nat.sub_le j₀ 1
      linarith
    exact (le_div_iff₀ hden_pos).mpr
      ((mul_le_mul_of_nonneg_left hsub_u_ge (Nat.cast_nonneg j₀)).trans hprev)

/-- Asymptotic location of the maximizer `j₀` on `[0, u / 2]`: if `u → ∞`, `t / u → ∞`, and
`t / u ^ 2 → 0`, then `j₀ / (t / u) → 1`. -/
theorem tendsto_akTerm_max_div {ι : Type*} {l : Filter ι} {t u j₀ : ι → ℕ}
    (hu : Filter.Tendsto (fun i ↦ (u i : ℝ)) l Filter.atTop)
    (htu : Filter.Tendsto (fun i ↦ (t i : ℝ) / (u i : ℝ)) l Filter.atTop)
    (htu2 : Filter.Tendsto (fun i ↦ (t i : ℝ) / ((u i : ℝ) ^ 2)) l (𝓝 0))
    (hj₀ : ∀ᶠ i in l, j₀ i ∈ Finset.range (u i / 2 + 1) ∧
      ∀ j ∈ Finset.range (u i / 2 + 1), akTerm (t i) (u i) j ≤ akTerm (t i) (u i) (j₀ i)) :
    Filter.Tendsto (fun i ↦ (j₀ i : ℝ) / ((t i : ℝ) / (u i : ℝ))) l (𝓝 1) := by
  have hu5 : ∀ᶠ i in l, 5 ≤ u i :=
    (hu.eventually_ge_atTop 5).mono fun _ hi ↦ by exact_mod_cast hi
  have htu6 : ∀ᶠ i in l, 6 * t i ≤ u i ^ 2 := by
    filter_upwards [hu5, htu2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 6)] with i hui hli
    have hu_pos : (0 : ℝ) < (u i : ℝ) ^ 2 := by
      have : (0 : ℝ) < u i := Nat.cast_pos.mpr (by lia); positivity
    rw [div_le_iff₀ hu_pos] at hli; exact_mod_cast (by linarith : 6 * (t i : ℝ) ≤ (u i : ℝ) ^ 2)
  have h_bounds : ∀ᶠ i in l, ((t i : ℝ) / u i - 2 * t i / u i ^ 2 - 1) ≤ j₀ i ∧
      (j₀ i : ℝ) ≤ (t i : ℝ) / ((u i : ℝ) - 2 * t i / u i) ∧
      0 < (u i : ℝ) ∧ 0 < (t i : ℝ) / u i := by
    filter_upwards [hu5, htu.eventually_ge_atTop 1, htu6, hj₀] with i hui htu1i htu6i ⟨hmem, hmax⟩
    have hu_pos : (0 : ℝ) < u i := Nat.cast_pos.mpr (by lia)
    have ht1 : 1 ≤ t i := by
      have hmul := mul_le_mul_of_nonneg_right htu1i hu_pos.le
      rw [div_mul_cancel₀ _ hu_pos.ne', one_mul] at hmul
      exact_mod_cast (by exact_mod_cast (by lia : 1 ≤ u i) : (1 : ℝ) ≤ u i).trans hmul
    have hb := akTerm_max_ge_and_le ht1 hui htu6i hmem hmax
    exact ⟨hb.1, hb.2, hu_pos, by linarith⟩
  have h_low_lim :
      Filter.Tendsto (fun i ↦ 1 - 2 / (u i : ℝ) - (u i : ℝ) / (t i : ℝ)) l (𝓝 1) := by
    have h1 := tendsto_const_nhds.div_atTop hu (a := (2 : ℝ))
    have h2 : Filter.Tendsto (fun i ↦ (u i : ℝ) / (t i : ℝ)) l (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp htu).congr (fun i ↦ inv_div (t i : ℝ) (u i : ℝ))
    simpa using (tendsto_const_nhds.sub h1).sub h2
  have h_upp_lim :
      Filter.Tendsto (fun i ↦ (1 - 2 * ((t i : ℝ) / ((u i : ℝ) ^ 2)))⁻¹) l (𝓝 1) := by
    simpa using (by simpa using tendsto_const_nhds.sub (htu2.const_mul 2) :
      Filter.Tendsto (fun i ↦ 1 - 2 * ((t i : ℝ) / ((u i : ℝ) ^ 2))) l (𝓝 1)).inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_lim h_upp_lim ?_ ?_
  · filter_upwards [h_bounds] with i ⟨hlow, _, hu_pos, htu_pos⟩
    have ht_ne : (t i : ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at htu_pos; exact lt_irrefl _ htu_pos
    have hdiv := div_le_div_of_nonneg_right hlow htu_pos.le
    rwa [show ((t i : ℝ) / u i - 2 * t i / u i ^ 2 - 1) / ((t i : ℝ) / u i) =
        1 - 2 / (u i : ℝ) - (u i : ℝ) / (t i : ℝ) by field_simp] at hdiv
  · filter_upwards [h_bounds, htu6] with i ⟨_, hupp, hu_pos, htu_pos⟩ htu6i
    have ht_ne : (t i : ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at htu_pos; exact lt_irrefl _ htu_pos
    have hden_ne : (u i : ℝ) - 2 * (t i : ℝ) / (u i : ℝ) ≠ 0 := by
      have : 6 * (t i : ℝ) ≤ (u i : ℝ) ^ 2 := by exact_mod_cast htu6i
      have : 2 * (t i : ℝ) / (u i : ℝ) < u i := by rw [div_lt_iff₀ hu_pos]; nlinarith
      linarith
    have hdiv := div_le_div_of_nonneg_right hupp htu_pos.le
    rwa [show (t i : ℝ) / ((u i : ℝ) - 2 * (t i : ℝ) / (u i : ℝ)) / ((t i : ℝ) / (u i : ℝ)) =
        (1 - 2 * ((t i : ℝ) / ((u i : ℝ) ^ 2)))⁻¹ by field_simp] at hdiv

private lemma prod_sqrt_inv_ge {t u L : ℕ} (ht_pos : (0 : ℝ) < t) (hu_pos : (0 : ℝ) < u)
    (hL : 2 * Real.sqrt ((t : ℝ) / u) ≤ L) :
    Real.sqrt ((u : ℝ) / t) ≤ (L : ℝ) * ((u : ℝ) / (2 * t)) := by
  calc Real.sqrt ((u : ℝ) / t) = Real.sqrt (((t : ℝ) / u) * ((u : ℝ) / t) ^ 2) := by
        congr 1; field_simp
    _ = (2 * Real.sqrt ((t : ℝ) / u)) * ((u : ℝ) / (2 * t)) := by
        rw [Real.sqrt_mul (_root_.div_pos ht_pos hu_pos).le, Real.sqrt_sq (by positivity)]; ring
    _ ≤ (L : ℝ) * ((u : ℝ) / (2 * t)) := by gcongr

private lemma akTerm_right_decay {t u j₀ L : ℕ} (hL : 2 * Real.sqrt ((t : ℝ) / u) ≤ L)
    (hj₀_lt_t : j₀ < t) (hj₀_lt_u10 : j₀ < u / 10)
    (hstep : 1 ≤ akTerm t u j₀ / akTerm t u (j₀ + 1)) :
    ∀ k : ℕ, j₀ + L + k ≤ u / 10 →
      akTerm t u (j₀ + L + k) ≤ ((1 + Real.sqrt ((u : ℝ) / t))⁻¹) ^ k * akTerm t u j₀ := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj₀_lt_t)
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by lia)
  set x : ℝ := Real.sqrt ((u : ℝ) / t)
  have hmono : ∀ j, j₀ ≤ j → j < u / 10 → akTerm t u (j + 1) ≤ akTerm t u j := by
    intro j hj1 hj2; rcases le_or_gt t j with htj | hjt
    · rw [akTerm_eq_zero (by lia : t < j + 1)]; exact akTerm_nonneg t u j
    · rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact (one_le_div (akTerm_pos hj₀_lt_t)).mp hstep
      · have := akTerm_ratio_sub_ge hlt (by lia : j < min (u / 10 + 1) t)
        have : 0 ≤ ((j : ℝ) - j₀) * ((u : ℝ) / (2 * t)) :=
          mul_nonneg (by have : (j₀ : ℝ) ≤ j := Nat.cast_le.mpr hj1; linarith) (by positivity)
        exact (one_le_div (akTerm_pos hjt)).mp (by linarith)
  have hj₀_L_le : ∀ d : ℕ, j₀ + d ≤ u / 10 → akTerm t u (j₀ + d) ≤ akTerm t u j₀ := by
    intro d hd; induction d with
    | zero => simp
    | succ d ih => exact (hmono (j₀ + d) (Nat.le_add_right j₀ d) (by lia)).trans (ih (by lia))
  intro k hk; induction k with
  | zero => simpa using hj₀_L_le L hk
  | succ k ih =>
    rcases le_or_gt t (j₀ + L + k) with htj | hjt
    · rw [akTerm_eq_zero (by lia : t < j₀ + L + (k + 1))]
      exact mul_nonneg (pow_nonneg (by positivity) _) (akTerm_nonneg t u j₀)
    · have hL_pos : 1 ≤ L := by
        by_contra h0; rw [(by lia : L = 0), Nat.cast_zero] at hL
        linarith [Real.sqrt_pos.mpr (_root_.div_pos ht_pos hu_pos)]
      have hdiff := akTerm_ratio_sub_ge (by lia : j₀ < j₀ + L + k)
        (by lia : j₀ + L + k < min (u / 10 + 1) t)
      have hsub_ge : (L : ℝ) ≤ ((j₀ + L + k : ℕ) : ℝ) - j₀ := by
        rw [← Nat.cast_sub (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))]
        exact_mod_cast (by lia : L ≤ j₀ + L + k - j₀)
      have hr_ge : 1 + x ≤ akTerm t u (j₀ + L + k) / akTerm t u (j₀ + L + k + 1) := by
        have := prod_sqrt_inv_ge ht_pos hu_pos hL
        have := mul_le_mul_of_nonneg_right hsub_ge (by positivity : 0 ≤ (u : ℝ) / (2 * t)); linarith
      have hstep_le : akTerm t u (j₀ + L + k + 1) ≤ (1 + x)⁻¹ * akTerm t u (j₀ + L + k) := by
        have := (le_div_iff₀ (akTerm_pos hjt)).mp hr_ge
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      calc akTerm t u (j₀ + L + (k + 1)) = akTerm t u (j₀ + L + k + 1) := by ring_nf
        _ ≤ (1 + x)⁻¹ * ((1 + x)⁻¹ ^ k * akTerm t u j₀) :=
            hstep_le.trans (mul_le_mul_of_nonneg_left (ih (by lia)) (by positivity))
        _ = (1 + x)⁻¹ ^ (k + 1) * akTerm t u j₀ := by ring

private lemma akTerm_left_decay {t u j₀ L : ℕ} (hL : 2 * Real.sqrt ((t : ℝ) / u) ≤ L)
    (hj₀_lt_t : j₀ < t) (hj₀_lt_u10 : j₀ < u / 10)
    (hj₀_max : ∀ j ∈ Finset.range (u / 10 + 1), akTerm t u j ≤ akTerm t u j₀) :
    ∀ k : ℕ, L + k < j₀ →
      akTerm t u (j₀ - 1 - (L + k)) ≤ ((1 + Real.sqrt ((u : ℝ) / t))⁻¹) ^ k * akTerm t u j₀ := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj₀_lt_t)
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by lia)
  set x : ℝ := Real.sqrt ((u : ℝ) / t)
  intro k hk; have hj₀_pos : 0 < j₀ := by lia
  induction k with
  | zero => simpa using hj₀_max (j₀ - 1 - L) (Finset.mem_range.mpr (by lia))
  | succ k ih =>
    set i := j₀ - 1 - (L + (k + 1))
    have hi1 : i + 1 = j₀ - 1 - (L + k) := by lia
    have hdiff := akTerm_ratio_sub_ge (by lia : i < j₀ - 1) (by lia : j₀ - 1 < min (u / 10 + 1) t)
    have hsub_ge : (L : ℝ) ≤ ((j₀ - 1 : ℕ) : ℝ) - i := by
      rw [← Nat.cast_sub (by lia : i ≤ j₀ - 1)]; exact_mod_cast (by lia : L ≤ (j₀ - 1) - i)
    have hprev_le : akTerm t u (j₀ - 1) / akTerm t u j₀ ≤ 1 :=
      (div_le_one (akTerm_pos hj₀_lt_t.le)).mpr (hj₀_max (j₀ - 1) (Finset.mem_range.mpr (by lia)))
    have hratio_i : akTerm t u i / akTerm t u (i + 1) ≤ 1 - x := by
      rw [show (j₀ - 1) + 1 = j₀ by lia] at hdiff
      have := prod_sqrt_inv_ge ht_pos hu_pos hL
      have := mul_le_mul_of_nonneg_right hsub_ge (by positivity : 0 ≤ (u : ℝ) / (2 * t)); linarith
    have hi1_pos : 0 < akTerm t u (i + 1) := akTerm_pos (by lia)
    have h1x_pos : 0 < 1 - x :=
      lt_of_lt_of_le (_root_.div_pos (akTerm_pos (by lia)) hi1_pos) hratio_i
    have h1x_le : 1 - x ≤ (1 + x)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg x]
    have hstep_le : akTerm t u i ≤ (1 + x)⁻¹ * akTerm t u (i + 1) :=
      (div_le_iff₀ hi1_pos).mp (hratio_i.trans h1x_le)
    calc akTerm t u (j₀ - 1 - (L + (k + 1))) = akTerm t u i := rfl
      _ ≤ (1 + x)⁻¹ * ((1 + x)⁻¹ ^ k * akTerm t u j₀) := by
          rw [hi1] at hstep_le
          exact hstep_le.trans (mul_le_mul_of_nonneg_left (ih (by lia)) (by positivity))
      _ = (1 + x)⁻¹ ^ (k + 1) * akTerm t u j₀ := by ring

private lemma sum_range_mul_eq_sum_sum {M : Type*} [AddCommMonoid M] (N L : ℕ) (f : ℕ → M) :
    ∑ d ∈ Finset.range (N * L), f d =
      ∑ m ∈ Finset.range N, ∑ r ∈ Finset.range L, f (m * L + r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma akTerm_half_sum_le {t u L : ℕ} {S : Finset ℕ} (e inv : ℕ → ℕ)
    (cond : ℕ → Prop) {x M : ℝ}
    (hL : 1 ≤ L) (hx : 0 ≤ x) (hM : 0 ≤ M) (hpowL : ((1 + x)⁻¹) ^ L ≤ 1 / 3)
    (hinj : Set.InjOn e S) (he_lt : ∀ j ∈ S, e j < u + 1)
    (hinv : ∀ j ∈ S, cond (e j) ∧ inv (e j) = j)
    (h0 : ∀ r, r < L → cond r → akTerm t u (inv r) ≤ M)
    (htail : ∀ k, cond (L + k) → akTerm t u (inv (L + k)) ≤ ((1 + x)⁻¹) ^ k * M) :
    ∑ j ∈ S, akTerm t u j ≤ (5 / 2 : ℝ) * (L : ℝ) * M := by
  classical
  let g : ℕ → ℝ := fun d ↦ if cond d then akTerm t u (inv d) else 0
  have hsum_inj : ∑ j ∈ S, akTerm t u j ≤ ∑ d ∈ Finset.range ((u + 1) * L), g d := by
    refine Finset.sum_le_sum_of_injOn e hinj (fun d hd ↦ ?_) (fun j hj ↦ ?_) (fun d _ _ ↦ ?_)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_range.mpr (lt_of_lt_of_le (he_lt j hj) (Nat.le_mul_of_pos_right (u + 1) hL))
    · simp only [g, (hinv j hj).1, ↓reduceIte, (hinv j hj).2, le_rfl]
    · simp only [g]; split_ifs <;> [exact akTerm_nonneg _ _ _; exact le_rfl]
  have htail' : ∀ k, g (L + k) ≤ ((1 + x)⁻¹) ^ k * M := fun k ↦ by
    simp only [g]; split_ifs with h <;> [exact htail k h; positivity]
  have hblock : ∀ m r : ℕ, g (m * L + r) ≤ (if m = 0 then 1 else (1 / 3 : ℝ) ^ (m - 1)) * M := by
    intro m r; rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte, one_mul, Nat.zero_mul, Nat.zero_add]
      by_cases hr : r < L
      · simp only [g]; split_ifs with h <;> [exact h0 r hr h; exact hM]
      · rw [← Nat.add_sub_cancel' (le_of_not_gt hr)]
        exact (htail' (r - L)).trans (mul_le_of_le_one_left hM
          (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))))
    · simp only [hm0, ↓reduceIte]
      have hd_ge : L ≤ m * L + r :=
        (Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero hm0)).trans (Nat.le_add_right _ _)
      have hk_ge : (m - 1) * L ≤ m * L + r - L := by have := Nat.sub_one_mul m L; lia
      calc g (m * L + r) = g (L + (m * L + r - L)) := by rw [Nat.add_sub_cancel' hd_ge]
        _ ≤ ((1 + x)⁻¹) ^ (m * L + r - L) * M := htail' _
        _ ≤ (((1 + x)⁻¹) ^ L) ^ (m - 1) * M := by
            rw [← pow_mul, mul_comm L (m - 1)]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
              (inv_le_one_of_one_le₀ (by linarith)) hk_ge) hM
        _ ≤ (1 / 3 : ℝ) ^ (m - 1) * M :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpowL _) hM
  have hgeom : ∑ m ∈ Finset.range u, (1 / 3 : ℝ) ^ m ≤ 3 / 2 := by
    have h := geom_sum_mul_neg (1 / 3 : ℝ) u; rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) u]
  refine hsum_inj.trans ?_; rw [sum_range_mul_eq_sum_sum]
  calc ∑ m ∈ Finset.range (u + 1), ∑ r ∈ Finset.range L, g (m * L + r)
      ≤ ∑ m ∈ Finset.range (u + 1),
          ∑ _r ∈ Finset.range L, (if m = 0 then 1 else (1 / 3 : ℝ) ^ (m - 1)) * M :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ hblock m r
    _ = (L : ℝ) * M * (1 + ∑ m ∈ Finset.range u, (1 / 3 : ℝ) ^ m) := by
        rw [Finset.sum_range_succ', mul_add, mul_one, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ↓reduceIte, one_mul,
          Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        rw [add_comm _ ((L : ℝ) * M)]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ (5 / 2 : ℝ) * (L : ℝ) * M := by nlinarith [hgeom, show 0 ≤ (L : ℝ) * M by positivity]

/-- Quantitative sum bound for `akTerm` against the maximum over `[0, u / 10]`: for `1 ≤ t`,
`20 ≤ u`, and `100 * t ≤ u ^ 2`,
`∑ j ∈ range (u / 10 + 1), akTerm t u j ≤ 20 * (√(t / u) + 1) * max_{j ≤ u / 10} akTerm t u j`.
-/
theorem sum_akTerm_le_sup_div_ten {t u : ℕ} (ht : 1 ≤ t) (hu : 20 ≤ u) (htu : 100 * t ≤ u ^ 2) :
    ∑ j ∈ Finset.range (u / 10 + 1), akTerm t u j ≤
      20 * (Real.sqrt ((t : ℝ) / u) + 1) *
        (Finset.range (u / 10 + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ akTerm t u j) := by
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.range (u / 10 + 1))
    (fun j ↦ akTerm t u j) Finset.nonempty_range_add_one
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by lia)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ⟨_, hj₀_le_two⟩ :=
    akTerm_max_le_two_mul_div_on (by lia) (by omega : u / 10 ≤ u / 2) hj₀_mem hj₀_max
  have hj₀_lt_u10 : j₀ < u / 10 := by
    have htu_r : 100 * (t : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast htu
    have : 2 * (t : ℝ) / u ≤ (u : ℝ) / 50 := by rw [div_le_div_iff₀ hu_pos (by norm_num)]; linarith
    have : 50 * j₀ ≤ u := by exact_mod_cast (by linarith : 50 * (j₀ : ℝ) ≤ u)
    lia
  have hj₀_lt_t : j₀ < t := by
    have h2u : 2 * (t : ℝ) / u < t := by
      rw [div_lt_iff₀ hu_pos]; have : (20 : ℝ) ≤ u := by exact_mod_cast hu
      nlinarith
    exact_mod_cast hj₀_le_two.trans_lt h2u
  have hstep : 1 ≤ akTerm t u j₀ / akTerm t u (j₀ + 1) :=
    (one_le_div (akTerm_pos hj₀_lt_t)).mpr (hj₀_max (j₀ + 1) (Finset.mem_range.mpr (by lia)))
  set s : ℝ := Real.sqrt ((t : ℝ) / u); set x : ℝ := Real.sqrt ((u : ℝ) / t)
  set L : ℕ := Nat.floor (2 * s) + 1
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (_root_.div_pos hu_pos ht_pos)
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hL_ge : 2 * s ≤ L := by push_cast [L]; exact (Nat.lt_floor_add_one (2 * s)).le
  have hL_le : (L : ℝ) ≤ 2 * s + 1 := by
    have : (Nat.floor (2 * s) : ℝ) ≤ 2 * s := Nat.floor_le (by positivity); push_cast [L]; linarith
  have hpowL : ((1 + x)⁻¹) ^ L ≤ 1 / 3 := by
    have hmul : s * x = 1 := by
      rw [← Real.sqrt_mul (_root_.div_pos ht_pos hu_pos).le,
        show (t : ℝ) / u * ((u : ℝ) / t) = 1 by field_simp, Real.sqrt_one]
    have hLx : 2 ≤ (L : ℝ) * x :=
      (by linarith : (2 : ℝ) = (2 * s) * x).trans_le (mul_le_mul_of_nonneg_right hL_ge hx_pos.le)
    have := one_add_mul_le_pow (a := x) (by linarith) L
    rw [inv_pow, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  set M : ℝ := akTerm t u j₀
  have hM_nonneg : 0 ≤ M := akTerm_nonneg t u j₀
  have hright_dec := akTerm_right_decay hL_ge hj₀_lt_t hj₀_lt_u10 hstep
  have hleft_dec := akTerm_left_decay hL_ge hj₀_lt_t hj₀_lt_u10 hj₀_max
  have hsplit : ∑ j ∈ Finset.range (u / 10 + 1), akTerm t u j =
      (∑ j ∈ (Finset.range (u / 10 + 1)).filter (· < j₀), akTerm t u j) +
        (∑ j ∈ (Finset.range (u / 10 + 1)).filter (¬ · < j₀), akTerm t u j) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (u / 10 + 1)) (· < j₀)
      (fun j ↦ akTerm t u j)).symm
  have hsum_right_le : ∑ j ∈ (Finset.range (u / 10 + 1)).filter (¬ · < j₀), akTerm t u j ≤
      (5 / 2 : ℝ) * (L : ℝ) * M :=
    akTerm_half_sum_le (fun j ↦ j - j₀) (fun d ↦ j₀ + d) (fun d ↦ j₀ + d ≤ u / 10)
      hL_pos hx_pos.le hM_nonneg hpowL
      (fun j1 hj1 j2 hj2 _ ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at hj1 hj2; lia)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj; lia)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨by lia, Nat.add_sub_cancel' (le_of_not_gt hj.2)⟩)
      (fun r _ h ↦ hj₀_max _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
      (fun k h ↦ by rw [← Nat.add_assoc]; exact hright_dec k (by lia))
  have hsum_left_le : ∑ j ∈ (Finset.range (u / 10 + 1)).filter (· < j₀), akTerm t u j ≤
      (5 / 2 : ℝ) * (L : ℝ) * M :=
    akTerm_half_sum_le (fun j ↦ j₀ - 1 - j) (fun d ↦ j₀ - 1 - d) (fun d ↦ d < j₀)
      hL_pos hx_pos.le hM_nonneg hpowL
      (fun j1 hj1 j2 hj2 _ ↦ by simp only [Finset.mem_coe, Finset.mem_filter] at hj1 hj2; lia)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj; lia)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj; exact ⟨by lia, by lia⟩)
      (fun r _ h ↦ hj₀_max _ (Finset.mem_range.mpr (by lia))) hleft_dec
  have hM_le_sup : M ≤ (Finset.range (u / 10 + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ akTerm t u j) := Finset.le_sup' (fun j ↦ akTerm t u j) hj₀_mem
  calc ∑ j ∈ Finset.range (u / 10 + 1), akTerm t u j ≤ 5 * (L : ℝ) * M := by linarith
    _ ≤ 20 * (s + 1) * M := mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
    _ ≤ 20 * (s + 1) * (Finset.range (u / 10 + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ akTerm t u j) := mul_le_mul_of_nonneg_left hM_le_sup (by positivity)

/-- Quantitative sum bound for `akTerm`: for `1 ≤ t`, `20 ≤ u`, and `100 * t ≤ u ^ 2`,
`∑ j ∈ Finset.range (u / 10 + 1), akTerm t u j ≤ 20 * (√(t / u) + 1) * max_{j ≤ u} akTerm t u j`.
-/
theorem sum_akTerm_le {t u : ℕ} (ht : 1 ≤ t) (hu : 20 ≤ u) (htu : 100 * t ≤ u ^ 2) :
    ∑ j ∈ Finset.range (u / 10 + 1), akTerm t u j ≤
      20 * (Real.sqrt ((t : ℝ) / u) + 1) *
        (Finset.range (u + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ akTerm t u j) :=
  (sum_akTerm_le_sup_div_ten ht hu htu).trans <| mul_le_mul_of_nonneg_left
    (Finset.sup'_le _ _ fun _ hj ↦ Finset.le_sup' (fun j ↦ akTerm t u j)
      (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; lia))) (by positivity)

/-- Quantitative sum bound for `akTerm` when `u ≤ t`: for `20 ≤ u`, `u ≤ t`, and
`100 * t ≤ u ^ 2`,
`∑ j ∈ Finset.range (u / 10 + 1), akTerm t u j ≤ 40 * √(t / u) * max_{j ≤ u} akTerm t u j`. -/
theorem sum_akTerm_le_of_le {t u : ℕ} (hu : 20 ≤ u) (hut : u ≤ t) (htu : 100 * t ≤ u ^ 2) :
    ∑ j ∈ Finset.range (u / 10 + 1), akTerm t u j ≤
      40 * Real.sqrt ((t : ℝ) / u) *
        (Finset.range (u + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ akTerm t u j) := by
  have hsqrt_ge : 1 ≤ Real.sqrt ((t : ℝ) / u) := by
    rw [Real.one_le_sqrt, one_le_div (Nat.cast_pos.mpr (by lia))]; exact_mod_cast hut
  have hsup_nonneg : 0 ≤ (Finset.range (u + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ akTerm t u j) := (akTerm_nonneg t u 0).trans
    (Finset.le_sup' (fun j ↦ akTerm t u j) (Finset.mem_range.mpr (Nat.succ_pos u)))
  exact (sum_akTerm_le (by lia : 1 ≤ t) hu htu).trans <|
    mul_le_mul_of_nonneg_right (by linarith) hsup_nonneg

end SumAkTerm

end Papers.arxiv_2605_26051

end
