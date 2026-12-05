module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Hong,
   "On the problem of assigning multiple interceptors over multiple aerial threats",
   arXiv:2608.31143 (v1), https://arxiv.org/abs/2608.31143v1.
   Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2608_31143.Model

import PaperLib.Order.Monotone.DiscreteConvex
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Surplus-Regime Comparison and Global Optimality of Even Salvo Assignment (`arXiv:2608.31143v1`)

Analysis of single-salvo interceptor assignment when the number of identical interceptors $m$ is at
least the number of identical aerial threats $n$ ($m \ge n \ge 2$) and the single-shot hit
probability satisfies $0 < p < 1$:

- **Bernoulli's inequality**: non-strict and strict real-base forms (`bernoulli_inequality` for
  $b \ge 1$ and `strict_bernoulli_inequality` for $b \ge 2$) when $x \ge -1$ and $x \ne 0$.
- **Comparison of Strategy A and Strategy B for $m \ge n$**: strict positivity of both expected
  missed-threat counts (`expectedMissedA_pos_of_ge`, `expectedMissedB_pos_of_ge`), lower bound
  $1 \le \mathsf{E}[X_B] / \mathsf{E}[X_A]$ (`one_le_expectedMissedB_div_expectedMissedA_of_ge`),
  dominated expectation $\mathsf{E}[X_A] \le \mathsf{E}[X_B]$
  (`expectedMissedA_le_expectedMissedB_of_ge`), and strict separation
  $\mathsf{E}[X_A] < \mathsf{E}[X_B]$ (`expectedMissedA_lt_expectedMissedB_of_ge`).
- **Per-threat efficiency gain $D$ and concrete engagement bounds**: unit-interval enclosures
  $0 \le D \le 1$ (`efficiencyGain_mem_Icc_of_ge`) and $0 < D < 1$
  (`efficiencyGain_mem_Ioo_of_ge`), together with exact rational identities and certified error
  bounds at $m = 21$, $n = 10$, $p = 4 / 5$ (`example1_expectedMissedA_div`,
  `example1_expectedMissedB_div`, `example1_numerical_bounds`).
- **Global optimality of Strategy A for $m \ge n$**: pigeonhole existence of a doubly-targeted
  threat whenever some threat is untargeted (`exists_two_le_of_eq_zero_of_ge`), exact algebraic
  identities and strict negativity for zero-shot and gap-two one-interceptor transfers
  (`zero_shot_transfer_diff_eq`, `zero_shot_transfer_diff_neg`, `gap_two_transfer_diff_eq`,
  `gap_two_transfer_diff_neg`), global optimality of `expectedMissedA` over all deterministic and
  randomized salvo strategies (`expectedMissedA_le_expectedMissed_pure_of_ge`,
  `expectedMissedA_le_expectedMissed_of_ge`, `isLeast_expectedMissed_of_ge`), strict equality
  rigidity (`expectedMissed_eq_expectedMissedA_iff_of_ge`), and a joint non-degenerate engagement
  witness (`exists_surplus_engagement_witness`).

## Main declarations

- `strict_bernoulli_inequality`, `bernoulli_inequality`.
- `expectedMissedA_pos_of_ge`, `expectedMissedB_pos_of_ge`,
  `Papers.arxiv_2608_31143.one_le_expectedMissedB_div_expectedMissedA_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB_of_ge`.
- `Papers.arxiv_2608_31143.efficiencyGain_mem_Icc_of_ge`,
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Ioo_of_ge`,
  `Papers.arxiv_2608_31143.example1_expectedMissedA_div`,
  `Papers.arxiv_2608_31143.example1_expectedMissedB_div`,
  `Papers.arxiv_2608_31143.example1_numerical_bounds`.
- `Papers.arxiv_2608_31143.exists_two_le_of_eq_zero_of_ge`,
  `Papers.arxiv_2608_31143.zero_shot_transfer_diff_eq`,
  `Papers.arxiv_2608_31143.zero_shot_transfer_diff_neg`,
  `Papers.arxiv_2608_31143.gap_two_transfer_diff_eq`,
  `Papers.arxiv_2608_31143.gap_two_transfer_diff_neg`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_pure_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_ge`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_ge`,
  `Papers.arxiv_2608_31143.exists_surplus_engagement_witness`.

## Source correspondence

Source file: `DefenseMultipleTargets_v1.0.tex` (`arXiv:2608.31143v1`)

- Section 2 preamble, Lemma 1 (Bernoulli's inequality, lines 160–165):
  `bernoulli_inequality`, `strict_bernoulli_inequality`.
- Section 2.1, Theorem 2.1 (`thm:comparison`, comparison $\mathsf{E}[X_A] \le \mathsf{E}[X_B]$
  and ratio
  factorization when $m \ge n \ge 2$, lines 176–194):
  `expectedMissedA_pos_of_ge`, `expectedMissedB_pos_of_ge`,
  `Papers.arxiv_2608_31143.one_le_expectedMissedB_div_expectedMissedA_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB_of_ge`.
- Section 2.1, efficiency difference $D$ and Example 1 (`ex1`, unit-interval bounds on $D$ and
  worked
  evaluation at $p = 0.8$, $n = 10$, $k = 2$, $r = 1$, lines 196–214):
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Icc_of_ge`,
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Ioo_of_ge`,
  `Papers.arxiv_2608_31143.example1_expectedMissedA_div`,
  `Papers.arxiv_2608_31143.example1_expectedMissedB_div`,
  `Papers.arxiv_2608_31143.example1_numerical_bounds`.
- Section 2.1, Theorem 2.2 (`thm:optimal`, pigeonhole step, one-shot transfer differences, global
  optimality of Strategy A when $m \ge n \ge 2$, and intended-domain engagement witness,
  lines 217–257):
  `Papers.arxiv_2608_31143.exists_two_le_of_eq_zero_of_ge`,
  `Papers.arxiv_2608_31143.zero_shot_transfer_diff_eq`,
  `Papers.arxiv_2608_31143.zero_shot_transfer_diff_neg`,
  `Papers.arxiv_2608_31143.gap_two_transfer_diff_eq`,
  `Papers.arxiv_2608_31143.gap_two_transfer_diff_neg`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_pure_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_ge`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_ge`,
  `Papers.arxiv_2608_31143.exists_surplus_engagement_witness`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2608_31143

/-! ### 1. Bernoulli's Inequality -/

section BernoulliInequality

/-- Strict Bernoulli inequality on $\mathbb{R}$: for every $x \ge -1$ with $x \ne 0$ and every
natural exponent $b \ge 2$, $1 + bx < (1 + x)^b$. -/
theorem strict_bernoulli_inequality {x : ℝ} {b : ℕ} (hx : -1 ≤ x) (hx0 : x ≠ 0) (hb : 2 ≤ b) :
    1 + (b : ℝ) * x < (1 + x) ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hpow : 1 + ((1 + c : ℕ) : ℝ) * x ≤ (1 + x) ^ (1 + c) :=
    one_add_mul_le_pow (by linarith) (1 + c)
  have hmul : (1 + ((1 + c : ℕ) : ℝ) * x) * (1 + x) ≤ (1 + x) ^ (2 + c) := by
    rw [show 2 + c = (1 + c) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_right hpow (by linarith)
  have hpos : 0 < ((1 + c : ℕ) : ℝ) * x ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero hx0)
  have hid :
      (1 + ((1 + c : ℕ) : ℝ) * x) * (1 + x) =
        1 + ((2 + c : ℕ) : ℝ) * x + ((1 + c : ℕ) : ℝ) * x ^ 2 := by
    push_cast
    ring
  linarith

/-- Bernoulli's inequality on $\mathbb{R}$: for every $x \ge -1$ with $x \ne 0$ and every natural
exponent $b \ge 1$, $1 + bx \le (1 + x)^b$. -/
theorem bernoulli_inequality {x : ℝ} {b : ℕ} (hx : -1 ≤ x) (hx0 : x ≠ 0) (hb : 1 ≤ b) :
    1 + (b : ℝ) * x ≤ (1 + x) ^ b := by
  obtain rfl | hb2 := hb.eq_or_lt
  · simp
  · exact (strict_bernoulli_inequality hx hx0 hb2).le

end BernoulliInequality

/-! ### 2. Comparison of Strategy A and Strategy B for $m \ge n$ -/

section SurplusComparison

private lemma expectedMissedA_eq_pow_mul_sub_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p = (1 - p) ^ (m / n) * ((n : ℝ) - ((m % n : ℕ) : ℝ) * p) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hk : 1 ≤ m / n := Nat.div_pos hmn hn_pos
  have hr : m % n < n := Nat.mod_lt m hn_pos
  have hm : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  rw [expectedMissedA_eq_of_div_mod hm hk hr hp0 hp1]
  ring

private lemma one_sub_mul_div_le_pow {n b : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) :
    1 - (b : ℝ) * p / (n : ℝ) ≤ (1 - p / (n : ℝ)) ^ b := by
  obtain rfl | hb := Nat.eq_zero_or_pos b
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hn)
    have hx : -1 ≤ -(p / (n : ℝ)) :=
      neg_le_neg ((div_le_one hn_pos).mpr (hp1.le.trans hn_ge))
    have hx0 : -(p / (n : ℝ)) ≠ 0 := neg_ne_zero.mpr (div_pos hp0 hn_pos).ne'
    have hbern := bernoulli_inequality hx hx0 hb
    simpa only [sub_eq_add_neg, mul_neg, mul_div_assoc] using hbern

private lemma expectedMissedB_div_expectedMissedA_factorization {m n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hmn : n ≤ m) (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedB m n p / expectedMissedA m n p =
      ((1 - p / (n : ℝ)) ^ (m % n) / (1 - ((m % n : ℕ) : ℝ) * p / (n : ℝ))) *
        ((1 - p / (n : ℝ)) ^ n / (1 - p)) ^ (m / n) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [expectedMissedB_eq hn_pos hp0.le hp1.le, expectedMissedA_eq_pow_mul_sub_of_ge hn hmn hp0 hp1]
  set k := m / n
  set r := m % n
  have hm : m = n * k + r := (Nat.div_add_mod m n).symm
  have hnum :
      (n : ℝ) * (1 - p / (n : ℝ)) ^ m =
        (n : ℝ) * ((1 - p / (n : ℝ)) ^ r * ((1 - p / (n : ℝ)) ^ n) ^ k) := by
    rw [hm, pow_add, pow_mul, mul_comm (((1 - p / (n : ℝ)) ^ n) ^ k) _]
  have hden :
      (1 - p) ^ k * ((n : ℝ) - (r : ℝ) * p) =
        (n : ℝ) * ((1 - (r : ℝ) * p / (n : ℝ)) * (1 - p) ^ k) := by
    field_simp [hn_ne]
  rw [hnum, hden, mul_div_mul_left _ _ hn_ne, ← div_mul_div_comm, div_pow]

private lemma one_lt_expectedMissedB_div_expectedMissedA_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hmn : n ≤ m) (hp0 : 0 < p) (hp1 : p < 1) :
    1 < expectedMissedB m n p / expectedMissedA m n p := by
  rw [expectedMissedB_div_expectedMissedA_factorization hn hmn hp0 hp1]
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hk : 1 ≤ m / n := Nat.div_pos hmn hn_pos
  have hr_lt : ((m % n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast Nat.mod_lt m hn_pos
  have hrp_lt : ((m % n : ℕ) : ℝ) * p < (n : ℝ) :=
    lt_of_le_of_lt (mul_le_of_le_one_right (Nat.cast_nonneg _) hp1.le) hr_lt
  have hden_r : 0 < 1 - ((m % n : ℕ) : ℝ) * p / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_rpos).mpr hrp_lt)
  have hfac1 :
      1 ≤ (1 - p / (n : ℝ)) ^ (m % n) / (1 - ((m % n : ℕ) : ℝ) * p / (n : ℝ)) :=
    (one_le_div hden_r).mpr (one_sub_mul_div_le_pow hn hp0 hp1)
  have hx : -1 ≤ -(p / (n : ℝ)) :=
    neg_le_neg ((div_le_one hn_rpos).mpr (hp1.le.trans hn_ge))
  have hx0 : -(p / (n : ℝ)) ≠ 0 := neg_ne_zero.mpr (div_pos hp0 hn_rpos).ne'
  have hstrict : 1 - p < (1 - p / (n : ℝ)) ^ n := by
    have hb := strict_bernoulli_inequality hx hx0 hn
    have hmul : 1 + (n : ℝ) * -(p / (n : ℝ)) = 1 - p := by
      field_simp [hn_rpos.ne']
      ring
    simpa only [sub_eq_add_neg, hmul] using hb
  have hbase_lt : 1 < (1 - p / (n : ℝ)) ^ n / (1 - p) :=
    (one_lt_div (sub_pos.mpr hp1)).mpr hstrict
  have hfac2 : 1 < ((1 - p / (n : ℝ)) ^ n / (1 - p)) ^ (m / n) :=
    one_lt_pow₀ hbase_lt (Nat.pos_iff_ne_zero.mp hk)
  calc
    (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ < ((1 - p / (n : ℝ)) ^ (m % n) / (1 - ((m % n : ℕ) : ℝ) * p / (n : ℝ))) *
          ((1 - p / (n : ℝ)) ^ n / (1 - p)) ^ (m / n) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hfac1 hfac2 zero_le_one
        (zero_lt_one.trans_le hfac1)

/-- When $m \ge n \ge 2$ and $0 < p < 1$, the expected number of missed threats under Strategy A is
strictly positive. -/
theorem expectedMissedA_pos_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) : 0 < expectedMissedA m n p := by
  rw [expectedMissedA_eq_pow_mul_sub_of_ge hn hmn hp0 hp1]
  have hr_lt : ((m % n : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.mod_lt m (Nat.zero_lt_of_lt hn)
  have hrp_le : ((m % n : ℕ) : ℝ) * p ≤ ((m % n : ℕ) : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hp1.le
  exact mul_pos (pow_pos (sub_pos.mpr hp1) _) (by linarith)

/-- When $m \ge n \ge 2$ and $0 < p < 1$, the expected number of missed threats under Strategy B is
strictly positive. -/
theorem expectedMissedB_pos_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) : 0 < expectedMissedB m n p := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hk : 1 ≤ m / n := Nat.div_pos hmn hn_pos
  rw [expectedMissedB_eq hn_pos hp0.le hp1.le]
  have hm : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  rw [hm, pow_add, pow_mul]
  have hbern_n : 0 < (1 - p / (n : ℝ)) ^ n := by
    have hle := one_sub_mul_div_le_pow (b := n) hn hp0 hp1
    have hmul : 1 - (n : ℝ) * p / (n : ℝ) = 1 - p := by
      rw [mul_div_cancel_left₀ p hn_rpos.ne']
    linarith
  have hr_lt : ((m % n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast Nat.mod_lt m hn_pos
  have hrp_lt : ((m % n : ℕ) : ℝ) * p < (n : ℝ) :=
    lt_of_le_of_lt (mul_le_of_le_one_right (Nat.cast_nonneg _) hp1.le) hr_lt
  have hbern_r : 0 < (1 - p / (n : ℝ)) ^ (m % n) :=
    lt_of_lt_of_le (sub_pos.mpr ((div_lt_one hn_rpos).mpr hrp_lt))
      (one_sub_mul_div_le_pow hn hp0 hp1)
  have hk_pos : 0 < ((1 - p / (n : ℝ)) ^ n) ^ (m / n) := by
    rw [← Nat.sub_add_cancel hk, pow_succ]
    exact mul_pos (pow_pos hbern_n _) hbern_n
  exact mul_pos hn_rpos (mul_pos hk_pos hbern_r)

/-- When $m \ge n \ge 2$ and $0 < p < 1$, the ratio $\mathsf{E}[X_B] / \mathsf{E}[X_A]$ of expected
missed threats under Strategy B to Strategy A is at least $1$. -/
theorem one_le_expectedMissedB_div_expectedMissedA_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hmn : n ≤ m) (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ expectedMissedB m n p / expectedMissedA m n p :=
  (one_lt_expectedMissedB_div_expectedMissedA_of_ge hn hmn hp0 hp1).le

/-- When $m \ge n \ge 2$ and $0 < p < 1$, the expected number of missed threats under Strategy A is
at most that under Strategy B: $\mathsf{E}[X_A] \le \mathsf{E}[X_B]$. -/
theorem expectedMissedA_le_expectedMissedB_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p ≤ expectedMissedB m n p :=
  (one_le_div (expectedMissedA_pos_of_ge hn hmn hp0 hp1)).mp
    (one_le_expectedMissedB_div_expectedMissedA_of_ge hn hmn hp0 hp1)

/-- Strict comparison refinement: when $m \ge n \ge 2$ and $0 < p < 1$, Strategy A achieves a
strictly smaller expected number of missed threats than Strategy B
($\mathsf{E}[X_A] < \mathsf{E}[X_B]$). -/
theorem expectedMissedA_lt_expectedMissedB_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p < expectedMissedB m n p :=
  (one_lt_div (expectedMissedA_pos_of_ge hn hmn hp0 hp1)).mp
    (one_lt_expectedMissedB_div_expectedMissedA_of_ge hn hmn hp0 hp1)

end SurplusComparison

/-! ### 3. Per-Threat Efficiency Gain $D$ and Concrete Engagement Evaluation -/

section EfficiencyGainAndExample

/-- When $m \ge n \ge 2$ and $0 < p < 1$, the per-threat efficiency gain
$D = \mathsf{E}[X_B] / n - \mathsf{E}[X_A] / n$ lies in $[0, 1]$. -/
theorem efficiencyGain_mem_Icc_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ efficiencyGain m n p ∧ efficiencyGain m n p ≤ 1 := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  have hA := expectedMissedA_div_mem_Icc (m := m) hn1 hp0.le hp1.le
  have hB := expectedMissedB_div_mem_Icc (m := m) hn1 hp0.le hp1.le
  rw [efficiencyGain_def]
  exact ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right
    (expectedMissedA_le_expectedMissedB_of_ge hn hmn hp0 hp1) (Nat.cast_nonneg n)), by linarith⟩

/-- Strict unit-interval bounds: when $m \ge n \ge 2$ and $0 < p < 1$, the per-threat efficiency
gain $D = \mathsf{E}[X_B] / n - \mathsf{E}[X_A] / n$ satisfies $0 < D < 1$. -/
theorem efficiencyGain_mem_Ioo_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < efficiencyGain m n p ∧ efficiencyGain m n p < 1 := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hB := expectedMissedB_div_mem_Icc (m := m) hn_pos hp0.le hp1.le
  have hA_pos : 0 < expectedMissedA m n p / (n : ℝ) :=
    div_pos (expectedMissedA_pos_of_ge hn hmn hp0 hp1) hn_rpos
  rw [efficiencyGain_def]
  exact ⟨sub_pos.mpr (div_lt_div_of_pos_right
    (expectedMissedA_lt_expectedMissedB_of_ge hn hmn hp0 hp1) hn_rpos), by linarith⟩

/-- Exact normalized missed-threat mean under Strategy A for $m = 21$ interceptors, $n = 10$
threats, and single-shot hit probability $p = 4 / 5$:
$\mathsf{E}[X_A] / 10 = 368 / 10000 = 0.0368$. -/
theorem example1_expectedMissedA_div :
    expectedMissedA 21 10 (4 / 5) / 10 = 368 / 10000 := by
  rw [expectedMissedA_eq_of_div_mod (k := 2) (r := 1) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num)]
  norm_num

/-- Exact normalized missed-threat mean under Strategy B for $m = 21$ interceptors, $n = 10$
threats, and single-shot hit probability $p = 4 / 5$:
$\mathsf{E}[X_B] / 10 = (23 / 25)^{21}$. -/
theorem example1_expectedMissedB_div :
    expectedMissedB 21 10 (4 / 5) / 10 = (23 / 25 : ℝ) ^ 21 := by
  rw [expectedMissedB_eq (by decide) (by norm_num) (by norm_num)]
  norm_num

/-- Certified rational identities and decimal error bounds for the engagement $m = 21$, $n = 10$,
$p = 4 / 5$: $\mathsf{E}[X_A] / 10 = 0.0368$, $|\mathsf{E}[X_B] / 10 - 0.1736| < 5 \times 10^{-5}$,
$|\mathsf{E}[X_A] / \mathsf{E}[X_B] - 0.2120| < 5 \times 10^{-5}$,
$|D - 0.137| < 5 \times 10^{-4}$, and $4 < \mathsf{E}[X_B] / \mathsf{E}[X_A] < 5$. -/
theorem example1_numerical_bounds :
    expectedMissedA 21 10 (4 / 5) / 10 = 368 / 10000 ∧
      |expectedMissedB 21 10 (4 / 5) / 10 - 1736 / 10000| < 5 / 100000 ∧
      |expectedMissedA 21 10 (4 / 5) / expectedMissedB 21 10 (4 / 5) - 2120 / 10000| <
        5 / 100000 ∧
      |efficiencyGain 21 10 (4 / 5) - 137 / 1000| < 5 / 10000 ∧
      4 < expectedMissedB 21 10 (4 / 5) / expectedMissedA 21 10 (4 / 5) ∧
      expectedMissedB 21 10 (4 / 5) / expectedMissedA 21 10 (4 / 5) < 5 := by
  have hA : expectedMissedA 21 10 (4 / 5) = 10 * (368 / 10000 : ℝ) := by
    linarith [example1_expectedMissedA_div]
  have hB : expectedMissedB 21 10 (4 / 5) = 10 * (23 / 25 : ℝ) ^ 21 := by
    linarith [example1_expectedMissedB_div]
  rw [efficiencyGain_def, Nat.cast_ofNat, hA, hB]
  norm_num

end EfficiencyGainAndExample

/-! ### 4. Global Optimality of Strategy A for $m \ge n$ -/

section SurplusOptimality

/-- Pigeonhole step: if $m \ge n \ge 2$ interceptors are distributed across $n$ threats with
$\sum_{i=1}^n v_i = m$ and threat $i$ receives $v_i = 0$ interceptors, then some threat $j \ne i$
receives at least $2$ interceptors. -/
theorem exists_two_le_of_eq_zero_of_ge {m n : ℕ} (hn : 2 ≤ n) (hmn : n ≤ m)
    {v : Fin n → ℕ} (hv : ∑ i : Fin n, v i = m) {i : Fin n} (hi : v i = 0) :
    ∃ j : Fin n, j ≠ i ∧ 2 ≤ v j := by
  by_contra! h
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hsum_le : ∑ k : Fin n, v k ≤ n - 1 := by
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i), hi, zero_add]
    calc
      ∑ j ∈ Finset.univ.erase i, v j ≤ ∑ _j ∈ Finset.univ.erase i, 1 :=
        Finset.sum_le_sum fun j hj ↦ Nat.lt_succ_iff.mp (h j (Finset.mem_erase.mp hj).1)
      _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hlt : n - 1 < m := lt_of_lt_of_le (Nat.sub_lt hn_pos zero_lt_one) hmn
  omega

/-- Exact net change in expected missed threats when transferring one interceptor from a threat with
$m_j \ge 1$ shots to an untargeted threat ($0$ shots):
$((1 - p)^1 - (1 - p)^0) + ((1 - p)^{m_j - 1} - (1 - p)^{m_j}) = p ((1 - p)^{m_j - 1} - 1)$. -/
theorem zero_shot_transfer_diff_eq {mj : ℕ} {p : ℝ} (hmj : 1 ≤ mj) :
    (1 - p) ^ 1 - (1 - p) ^ 0 + ((1 - p) ^ (mj - 1) - (1 - p) ^ mj) =
      p * ((1 - p) ^ (mj - 1) - 1) := by
  have hpow : (1 - p) ^ mj = (1 - p) ^ (mj - 1) * (1 - p) := by
    rw [← pow_succ, Nat.sub_add_cancel hmj]
  rw [hpow]
  ring

/-- Transferring one interceptor from a threat with $m_j \ge 2$ shots to an untargeted threat ($0$
shots) strictly decreases the expected number of missed threats whenever $0 < p < 1$. -/
theorem zero_shot_transfer_diff_neg {mj : ℕ} {p : ℝ} (hmj : 2 ≤ mj)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) ^ 1 - (1 - p) ^ 0 + ((1 - p) ^ (mj - 1) - (1 - p) ^ mj) < 0 := by
  rw [zero_shot_transfer_diff_eq (Nat.one_le_of_lt hmj)]
  have hpow_lt : (1 - p) ^ (mj - 1) < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hp1.le) (by linarith) (by omega)
  exact mul_neg_of_pos_of_neg hp0 (sub_neg.mpr hpow_lt)

/-- Exact net change in expected missed threats when transferring one interceptor from a threat with
$m_i \ge 1$ shots to a threat with $m_j$ shots:
$((1 - p)^{m_i - 1} - (1 - p)^{m_i}) + ((1 - p)^{m_j + 1} - (1 - p)^{m_j})
  = p ((1 - p)^{m_i - 1} - (1 - p)^{m_j})$. -/
theorem gap_two_transfer_diff_eq {mi mj : ℕ} {p : ℝ} (hmi : 1 ≤ mi) :
    (1 - p) ^ (mi - 1) - (1 - p) ^ mi + ((1 - p) ^ (mj + 1) - (1 - p) ^ mj) =
      p * ((1 - p) ^ (mi - 1) - (1 - p) ^ mj) := by
  have hpow : (1 - p) ^ mi = (1 - p) ^ (mi - 1) * (1 - p) := by
    rw [← pow_succ, Nat.sub_add_cancel hmi]
  rw [hpow, pow_succ]
  ring

/-- Transferring one interceptor across a shot-count gap $m_j + 2 \le m_i$ strictly decreases the
expected number of missed threats whenever $0 < p < 1$. -/
theorem gap_two_transfer_diff_neg {mi mj : ℕ} {p : ℝ} (hgap : mj + 2 ≤ mi)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) ^ (mi - 1) - (1 - p) ^ mi + ((1 - p) ^ (mj + 1) - (1 - p) ^ mj) < 0 := by
  rw [gap_two_transfer_diff_eq (by omega)]
  have hpow_lt : (1 - p) ^ (mi - 1) < (1 - p) ^ mj :=
    pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hp1) (by linarith) (by omega)
  exact mul_neg_of_pos_of_neg hp0 (sub_neg.mpr hpow_lt)

private lemma expectedMissedA_eq_nsmul_div_mod_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p =
      (n - m % n) • (1 - p) ^ (m / n) + (m % n) • (1 - p) ^ (m / n + 1) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hk : 1 ≤ m / n := Nat.div_pos hmn hn_pos
  have hr : m % n < n := Nat.mod_lt m hn_pos
  have hm : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  rw [expectedMissedA_eq_of_div_mod hm hk hr hp0 hp1, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hr.le]

/-- Deterministic optimality in the surplus regime: when $m \ge n \ge 2$ and $0 < p < 1$, Strategy A
achieves an expected number of missed threats less than or equal to that of every deterministic
assignment $\alpha : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$. -/
theorem expectedMissedA_le_expectedMissed_pure_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) (α : Fin m → Fin n) :
    expectedMissedA m n p ≤ expectedMissed (PMF.pure α) p := by
  rw [expectedMissedA_eq_nsmul_div_mod_of_ge hn hmn hp0 hp1, expectedMissed_pure α hp0.le hp1.le]
  exact (isDiscreteConvex_pow (sub_nonneg.mpr hp1.le)).nsmul_div_mod_le_sum
    (Nat.zero_lt_of_lt hn) (sum_shotCounts α)

/-- Global optimality of Strategy A in the surplus regime: when $m \ge n \ge 2$ and $0 < p < 1$,
$\mathsf{E}[X_A] \le \mathsf{E}[X_\sigma]$ for every salvo strategy
$\sigma : \mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$. -/
theorem expectedMissedA_le_expectedMissed_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) (σ : PMF (Fin m → Fin n)) :
    expectedMissedA m n p ≤ expectedMissed σ p := by
  have hpure : ∀ α : Fin m → Fin n,
      expectedMissedA m n p ≤ ∑ i : Fin n, (1 - p) ^ shotCounts α i := by
    intro α
    simpa only [expectedMissed_pure α hp0.le hp1.le] using
      expectedMissedA_le_expectedMissed_pure_of_ge hn hmn hp0 hp1 α
  calc
    expectedMissedA m n p
        = (∑ α : Fin m → Fin n, (σ α).toReal) * expectedMissedA m n p := by
          rw [σ.sum_toReal_eq_one, one_mul]
    _ = ∑ α : Fin m → Fin n, (σ α).toReal * expectedMissedA m n p := Finset.sum_mul _ _ _
    _ ≤ ∑ α : Fin m → Fin n, (σ α).toReal * ∑ i : Fin n, (1 - p) ^ shotCounts α i :=
        Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hpure α) ENNReal.toReal_nonneg
    _ = expectedMissed σ p := (expectedMissed_eq_sum σ hp0.le hp1.le).symm

/-- Order-theoretic optimality formulation: when $m \ge n \ge 2$ and $0 < p < 1$,
`expectedMissedA m n p` is the least element of the range of `σ ↦ expectedMissed σ p` over all salvo
strategies $\sigma : \mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$. -/
theorem isLeast_expectedMissed_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) :
    IsLeast (Set.range fun σ : PMF (Fin m → Fin n) ↦ expectedMissed σ p)
      (expectedMissedA m n p) := by
  let _ : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  refine ⟨⟨evenSalvoPMF m n, (expectedMissedA_eq_expectedMissed_evenSalvoPMF m n p).symm⟩, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact expectedMissedA_le_expectedMissed_of_ge hn hmn hp0 hp1 σ

/-- Strict optimality characterization in the surplus regime: when $m \ge n \ge 2$ and $0 < p < 1$,
a salvo strategy $\sigma : \mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$ attains the minimum
mean $\mathsf{E}[X_A]$ if and only if every assignment $\alpha$ in the support of $\sigma$ has
balanced per-threat shot counts (`IsBalancedFin (shotCounts α)`). -/
theorem expectedMissed_eq_expectedMissedA_iff_of_ge {m n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hmn : n ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) (σ : PMF (Fin m → Fin n)) :
    expectedMissed σ p = expectedMissedA m n p ↔
      ∀ α ∈ σ.support, IsBalancedFin (shotCounts α) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hg : IsStrictDiscreteConvex (fun t : ℕ ↦ (1 - p) ^ t) :=
    isStrictDiscreteConvex_pow (sub_pos.mpr hp1) (sub_lt_self 1 hp0).ne
  have hpure_le : ∀ α : Fin m → Fin n,
      expectedMissedA m n p ≤ ∑ i : Fin n, (1 - p) ^ shotCounts α i := by
    intro α
    simpa only [expectedMissed_pure α hp0.le hp1.le] using
      expectedMissedA_le_expectedMissed_pure_of_ge hn hmn hp0 hp1 α
  have hpure_eq_iff : ∀ α : Fin m → Fin n,
      ∑ i : Fin n, (1 - p) ^ shotCounts α i = expectedMissedA m n p ↔
        IsBalancedFin (shotCounts α) := by
    intro α
    rw [expectedMissedA_eq_nsmul_div_mod_of_ge hn hmn hp0 hp1]
    exact hg.sum_eq_nsmul_div_mod_iff hn_pos (sum_shotCounts α)
  have hdiff :
      expectedMissed σ p - expectedMissedA m n p =
        ∑ α : Fin m → Fin n,
          (σ α).toReal * ((∑ i : Fin n, (1 - p) ^ shotCounts α i) - expectedMissedA m n p) := by
    rw [expectedMissed_eq_sum σ hp0.le hp1.le]
    have hconst :
        expectedMissedA m n p =
          ∑ α : Fin m → Fin n, (σ α).toReal * expectedMissedA m n p := by
      rw [← Finset.sum_mul, σ.sum_toReal_eq_one, one_mul]
    nth_rw 1 [hconst]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ (mul_sub _ _ _).symm
  have hnonneg : ∀ α ∈ (Finset.univ : Finset (Fin m → Fin n)),
      0 ≤ (σ α).toReal * ((∑ i : Fin n, (1 - p) ^ shotCounts α i) - expectedMissedA m n p) :=
    fun α _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hpure_le α))
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun hall α hα ↦ ?_, fun hbal α _ ↦ ?_⟩
  · have hzero := mul_eq_zero.mp (hall α (Finset.mem_univ α))
    have htoReal_ne : (σ α).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff σ α).mp hα, σ.apply_ne_top α⟩
    exact (hpure_eq_iff α).mp (sub_eq_zero.mp (hzero.resolve_left htoReal_ne))
  · by_cases hα : α ∈ σ.support
    · exact mul_eq_zero_of_right _ (sub_eq_zero.mpr ((hpure_eq_iff α).mpr (hbal α hα)))
    · have hzero : σ α = 0 := not_not.mp ((PMF.mem_support_iff σ α).not.mp hα)
      simp only [hzero, ENNReal.toReal_zero, zero_mul]

/-- Joint non-vacuity witness in the surplus engagement domain ($m = 21$, $n = 10$, $p = 4 / 5$):
simultaneously satisfies $2 \le n \le m$ and $0 < p < 1$, inhabits the salvo strategy space
$\mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$, exhibits strict superiority
$\mathsf{E}[X_A] < \mathsf{E}[X_B]$, and attains the global minimum `IsLeast` across all salvo
strategies. -/
theorem exists_surplus_engagement_witness :
    ∃ (m n : ℕ) (p : ℝ),
      2 ≤ n ∧
        n ≤ m ∧
        0 < p ∧
        p < 1 ∧
        Nonempty (PMF (Fin m → Fin n)) ∧
        expectedMissedA m n p < expectedMissedB m n p ∧
        IsLeast (Set.range fun σ : PMF (Fin m → Fin n) ↦ expectedMissed σ p)
          (expectedMissedA m n p) :=
  ⟨21, 10, 4 / 5, by decide, by decide, by norm_num, by norm_num, ⟨evenSalvoPMF 21 10⟩,
    expectedMissedA_lt_expectedMissedB_of_ge (by decide) (by decide) (by norm_num) (by norm_num),
    isLeast_expectedMissed_of_ge (by decide) (by decide) (by norm_num) (by norm_num)⟩

end SurplusOptimality

end Papers.arxiv_2608_31143
