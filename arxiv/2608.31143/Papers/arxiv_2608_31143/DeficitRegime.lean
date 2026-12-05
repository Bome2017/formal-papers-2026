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
# Deficit Salvo Regime: When $m < n$ (`arXiv:2608.31143v1`)

Analysis of the salvo weapon-target assignment problem in the interceptor-deficit regime $m < n$,
where $m$ identical interceptors with single-shot hit probability $p \in (0, 1)$ are launched
without feedback against $n$ identical aerial threats:

- **Closed-form mean formulas**: exact identity $\mathsf{E}[X_A] = n - mp$ for all $1 \le n$,
  $m \le n$, and $p \in [0, 1]$ (`expectedMissedA_eq_of_le`), together with the joint and marginal
  deficit-regime mean formulas $\mathsf{E}[X_A] = n - mp$ and
  $\mathsf{E}[X_B] = n(1 - p/n)^m$ for $2 \le m < n$ and $0 < p < 1$
  (`expectedMissedA_and_expectedMissedB_eq_of_lt`, `expectedMissedA_eq_of_lt`,
  `expectedMissedB_eq_of_lt`).
- **Comparison of Strategy A and Strategy B**: non-strict and strict superiority
  $\mathsf{E}[X_A] \le \mathsf{E}[X_B]$ and $\mathsf{E}[X_A] < \mathsf{E}[X_B]$ via Bernoulli's
  inequality (`expectedMissedA_le_expectedMissedB_of_lt`,
  `expectedMissedA_lt_expectedMissedB_of_lt`), and closed/open unit-interval bounds on the
  per-threat efficiency gain $D = \mathsf{E}[X_B]/n - \mathsf{E}[X_A]/n$
  (`efficiencyGain_mem_Icc_of_lt`, `efficiencyGain_mem_Ioo_of_lt`).
- **Worked numerical benchmark ($p = 9/10$, $m = 18$, $n = 20$)**: exact rational evaluations and
  certified error bounds for $\mathsf{E}[X_A]/n = 0.190$, $\mathsf{E}[X_B]/n \approx 0.437$,
  $\mathsf{E}[X_A]/\mathsf{E}[X_B] \approx 43.53\%$, $D \approx 0.247$, and
  $\mathsf{E}[X_B]/\mathsf{E}[X_A] > 2$ (`example2_expectedMissedA_div`,
  `example2_expectedMissedB_div`, `example2_numerical_bounds`).
- **Global optimality and uniqueness of Strategy A**: characterization of balanced shot-count
  profiles when $m < n$ as injective (at-most-one-shot-per-threat) assignments
  (`isBalancedFin_shotCounts_iff_forall_le_one_of_lt`,
  `isBalancedFin_shotCounts_iff_injective_of_lt`), global optimality of Strategy A across all
  randomized and deterministic salvo strategies (`expectedMissedA_le_expectedMissed_of_lt`,
  `expectedMissedA_le_expectedMissed_pure_of_lt`, `isLeast_expectedMissed_of_lt`), and the
  equality rigidity criterion $\mathsf{E}[X_\sigma] = \mathsf{E}[X_A] \iff
  \forall \alpha \in \mathrm{supp}(\sigma),\, \mathrm{Injective}(\alpha)$
  (`expectedMissed_eq_expectedMissedA_iff_of_lt`).
- **Proof-step formalization note and intended-domain non-vacuity**: concrete counterexample and
  universal strict gap for the unscaled product display, repaired $m$-threat arithmetic–geometric
  mean bound (`unscaled_product_equality_counterexample`, `unscaled_product_lt_sum_of_ge_two`,
  `repaired_amgm_deficit_bound`), and joint non-vacuity witness
  (`exists_deficit_engagement_witness`).

## Main declarations

- `Papers.arxiv_2608_31143.expectedMissedA_eq_of_le`,
  `Papers.arxiv_2608_31143.expectedMissedA_and_expectedMissedB_eq_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_eq_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedB_eq_of_lt`.
- `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB_of_lt`,
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Icc_of_lt`,
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Ioo_of_lt`.
- `Papers.arxiv_2608_31143.example2_expectedMissedA_div`,
  `Papers.arxiv_2608_31143.example2_expectedMissedB_div`,
  `Papers.arxiv_2608_31143.example2_numerical_bounds`.
- `Papers.arxiv_2608_31143.isBalancedFin_shotCounts_iff_forall_le_one_of_lt`,
  `Papers.arxiv_2608_31143.isBalancedFin_shotCounts_iff_injective_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_pure_of_lt`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_lt`.
- `Papers.arxiv_2608_31143.unscaled_product_equality_counterexample`,
  `Papers.arxiv_2608_31143.unscaled_product_lt_sum_of_ge_two`,
  `Papers.arxiv_2608_31143.repaired_amgm_deficit_bound`,
  `Papers.arxiv_2608_31143.exists_deficit_engagement_witness`.

## Source correspondence

Source file: `DefenseMultipleTargets_v1.0.tex` (`arXiv:2608.31143v1`)

- Section 2.2, Theorem 2.3 (`thm:mean2`, Equation `(2)` `eq:mean2`, lines 266–287):
  `Papers.arxiv_2608_31143.expectedMissedA_eq_of_le`,
  `Papers.arxiv_2608_31143.expectedMissedA_and_expectedMissedB_eq_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_eq_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedB_eq_of_lt`.
- Section 2.2, Theorem 2.4 (unlabelled comparison theorem when $m < n$, lines 289–298):
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB_of_lt`,
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Icc_of_lt`,
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Ioo_of_lt`.
- Section 2.2, Example 2 (`fig:ex2`, lines 300–312):
  `Papers.arxiv_2608_31143.example2_expectedMissedA_div`,
  `Papers.arxiv_2608_31143.example2_expectedMissedB_div`,
  `Papers.arxiv_2608_31143.example2_numerical_bounds`,
  `Papers.arxiv_2608_31143.exists_deficit_engagement_witness`.
- Section 2.2, Theorem 2.5 (`thm:optimal2`, lines 315–341):
  `Papers.arxiv_2608_31143.isBalancedFin_shotCounts_iff_forall_le_one_of_lt`,
  `Papers.arxiv_2608_31143.isBalancedFin_shotCounts_iff_injective_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_pure_of_lt`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_lt`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_31143

/-! ### 1. Closed-Form Mean Formulas When $m < n$ -/

section MeanFormulasDeficit

/-- When $1 \le n$, $m \le n$, and $p \in [0, 1]$, spreading $m$ interceptors as evenly as possible
over $n$ threats yields $\mathsf{E}[X_A] = n - mp$. -/
theorem expectedMissedA_eq_of_le {m n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hmn : m ≤ n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedMissedA m n p = (n : ℝ) - (m : ℝ) * p := by
  rw [expectedMissedA_eq_div_mod hn hp0 hp1]
  rcases lt_or_eq_of_le hmn with hlt | rfl
  · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.cast_sub hlt.le, pow_zero, zero_add,
      pow_one]
    ring
  · rw [Nat.div_self hn, Nat.mod_self, Nat.sub_zero, pow_one, Nat.cast_zero, zero_mul, add_zero]
    ring

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, the expected number of missed threats
under Strategy A equals $n - mp$. -/
theorem expectedMissedA_eq_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m) (hmn : m < n)
    (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p = (n : ℝ) - (m : ℝ) * p :=
  expectedMissedA_eq_of_le (le_trans (by decide : 1 ≤ 2) (hm.trans hmn.le)) hmn.le hp0.le hp1.le

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, the expected number of missed threats
under Strategy B equals $n (1 - p / n)^m$. -/
theorem expectedMissedB_eq_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m) (hmn : m < n)
    (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedB m n p = (n : ℝ) * (1 - p / (n : ℝ)) ^ m :=
  expectedMissedB_eq (le_trans (by decide : 1 ≤ 2) (hm.trans hmn.le)) hp0.le hp1.le

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, the expected numbers of missed threats
under Strategy A and Strategy B satisfy $\mathsf{E}[X_A] = n - mp$ and
$\mathsf{E}[X_B] = n (1 - p / n)^m$. -/
theorem expectedMissedA_and_expectedMissedB_eq_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m)
    (hmn : m < n) (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p = (n : ℝ) - (m : ℝ) * p ∧
      expectedMissedB m n p = (n : ℝ) * (1 - p / (n : ℝ)) ^ m :=
  ⟨expectedMissedA_eq_of_lt hm hmn hp0 hp1, expectedMissedB_eq_of_lt hm hmn hp0 hp1⟩

end MeanFormulasDeficit

/-! ### 2. Comparison of Strategy A and Strategy B When $m < n$ -/

section StrategyComparisonDeficit

private lemma one_add_mul_lt_pow_of_ge_two {m : ℕ} {x : ℝ} (hm : 2 ≤ m) (hx_gt : -1 < x)
    (hx_ne : x ≠ 0) :
    1 + (m : ℝ) * x < (1 + x) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
    push_cast
    linarith [show (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 by ring]
  | succ k hk ih =>
    have hpos : 0 < 1 + x := by linarith
    have hmul : (1 + (k : ℝ) * x) * (1 + x) < (1 + x) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_lt_mul_of_pos_right ih hpos
    have hnonneg : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    have hid : (1 + (k : ℝ) * x) * (1 + x) = 1 + ((k + 1 : ℕ) : ℝ) * x + (k : ℝ) * x ^ 2 := by
      push_cast
      ring
    linarith

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, Strategy A strictly outperforms Strategy B
in expected missed threats: $\mathsf{E}[X_A] < \mathsf{E}[X_B]$. -/
theorem expectedMissedA_lt_expectedMissedB_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m) (hmn : m < n)
    (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p < expectedMissedB m n p := by
  have hn_gt_two : 2 < n := lt_of_le_of_lt hm hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hdiv_pos : 0 < p / (n : ℝ) := div_pos hp0 hn_pos
  have hdiv_lt_one : p / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (hp1.trans hn_gt_one)
  have hbern : 1 + (m : ℝ) * (-(p / (n : ℝ))) < (1 + -(p / (n : ℝ))) ^ m :=
    one_add_mul_lt_pow_of_ge_two hm (by linarith) (by linarith)
  have hmul : (n : ℝ) * (1 + (m : ℝ) * (-(p / (n : ℝ)))) <
      (n : ℝ) * (1 - p / (n : ℝ)) ^ m := by
    simpa only [sub_eq_add_neg] using mul_lt_mul_of_pos_left hbern hn_pos
  have hlhs : (n : ℝ) * (1 + (m : ℝ) * (-(p / (n : ℝ)))) = (n : ℝ) - (m : ℝ) * p := by
    field_simp [hn_pos.ne']
    ring
  rw [expectedMissedA_eq_of_lt hm hmn hp0 hp1, expectedMissedB_eq_of_lt hm hmn hp0 hp1, ← hlhs]
  exact hmul

/-- If $2 \le m < n$ and $0 < p < 1$, then $\mathsf{E}[X_A] \le \mathsf{E}[X_B]$. -/
theorem expectedMissedA_le_expectedMissedB_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m) (hmn : m < n)
    (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p ≤ expectedMissedB m n p :=
  (expectedMissedA_lt_expectedMissedB_of_lt hm hmn hp0 hp1).le

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, the per-threat efficiency gain
$D = \mathsf{E}[X_B]/n - \mathsf{E}[X_A]/n$ satisfies $0 < D < 1$. -/
theorem efficiencyGain_mem_Ioo_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m) (hmn : m < n)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < efficiencyGain m n p ∧ efficiencyGain m n p < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (by omega) hmn)
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two (hm.trans hmn.le)
  rw [efficiencyGain_def]
  refine ⟨sub_pos.mpr (div_lt_div_of_pos_right
    (expectedMissedA_lt_expectedMissedB_of_lt hm hmn hp0 hp1) hn_pos), ?_⟩
  have hA_pos : 0 < expectedMissedA m n p / (n : ℝ) := by
    rw [expectedMissedA_eq_of_lt hm hmn hp0 hp1]
    apply div_pos _ hn_pos
    have hmp : (m : ℝ) * p < (m : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hp1 (Nat.cast_pos.mpr (by omega))
    have hmn_real : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith
  have hB_lt_one : expectedMissedB m n p / (n : ℝ) < 1 := by
    rw [expectedMissedB_eq_of_lt hm hmn hp0 hp1, mul_div_cancel_left₀ _ hn_pos.ne']
    have hdiv_pos : 0 < p / (n : ℝ) := div_pos hp0 hn_pos
    have hdiv_lt_one : p / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (hp1.trans hn_gt_one)
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  linarith

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, the per-threat efficiency gain
$D = \mathsf{E}[X_B]/n - \mathsf{E}[X_A]/n$ lies in $[0, 1]$. -/
theorem efficiencyGain_mem_Icc_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m) (hmn : m < n)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ efficiencyGain m n p ∧ efficiencyGain m n p ≤ 1 := by
  obtain ⟨h0, h1⟩ := efficiencyGain_mem_Ioo_of_lt hm hmn hp0 hp1
  exact ⟨h0.le, h1.le⟩

end StrategyComparisonDeficit

/-! ### 3. Worked Numerical Benchmark ($p = 9 / 10$, $m = 18$, $n = 20$) -/

section WorkedExample2

/-- At $p = 9/10$, $m = 18$, and $n = 20$, the normalized mean number of missed threats per threat
under Strategy A is exactly $19/100 = 0.190$. -/
theorem example2_expectedMissedA_div :
    expectedMissedA 18 20 (9 / 10) / 20 = 19 / 100 := by
  have hA : expectedMissedA 18 20 (9 / 10) = (20 : ℝ) - (18 : ℝ) * (9 / 10) :=
    expectedMissedA_eq_of_lt (by decide) (by decide) (by norm_num) (by norm_num)
  rw [hA]
  norm_num

/-- At $p = 9/10$, $m = 18$, and $n = 20$, the normalized mean number of missed threats per threat
under Strategy B is $(191 / 200)^{18}$. -/
theorem example2_expectedMissedB_div :
    expectedMissedB 18 20 (9 / 10) / 20 = (191 / 200 : ℝ) ^ 18 := by
  have hB : expectedMissedB 18 20 (9 / 10) = (20 : ℝ) * (1 - (9 / 10 : ℝ) / (20 : ℝ)) ^ 18 :=
    expectedMissedB_eq_of_lt (by decide) (by decide) (by norm_num) (by norm_num)
  rw [hB]
  norm_num

/-- Certified numerical evaluations and error bounds at $p = 9/10$, $m = 18$, and $n = 20$:
$\mathsf{E}[X_A]/20 = 19/100$, $|\mathsf{E}[X_B]/20 - 0.437| < 5 \times 10^{-4}$,
$|\mathsf{E}[X_A]/\mathsf{E}[X_B] - 0.4353| < 10^{-4}$, $|D - 0.247| < 5 \times 10^{-4}$, and
$\mathsf{E}[X_B]/\mathsf{E}[X_A] > 2$. -/
theorem example2_numerical_bounds :
    expectedMissedA 18 20 (9 / 10) / 20 = 19 / 100 ∧
      |expectedMissedB 18 20 (9 / 10) / 20 - 437 / 1000| < 5 / 10000 ∧
      |expectedMissedA 18 20 (9 / 10) / expectedMissedB 18 20 (9 / 10) - 4353 / 10000| <
        1 / 10000 ∧
      |efficiencyGain 18 20 (9 / 10) - 247 / 1000| < 5 / 10000 ∧
      2 < expectedMissedB 18 20 (9 / 10) / expectedMissedA 18 20 (9 / 10) := by
  have hA : expectedMissedA 18 20 (9 / 10) = (19 / 5 : ℝ) := by
    linarith [example2_expectedMissedA_div]
  have hB : expectedMissedB 18 20 (9 / 10) = 20 * (191 / 200 : ℝ) ^ 18 := by
    linarith [example2_expectedMissedB_div]
  rw [efficiencyGain_def, hA, hB]
  norm_num

end WorkedExample2

/-! ### 4. Global Optimality and Uniqueness of Strategy A When $m < n$ -/

section OptimalityDeficit

/-- When $m < n$, a deterministic assignment $\alpha : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ has
balanced per-threat shot counts if and only if every threat receives at most one interceptor. -/
theorem isBalancedFin_shotCounts_iff_forall_le_one_of_lt {m n : ℕ} (hmn : m < n)
    (α : Fin m → Fin n) :
    IsBalancedFin (shotCounts α) ↔ ∀ i : Fin n, shotCounts α i ≤ 1 := by
  rw [isBalancedFin_iff_div_mod (Nat.zero_lt_of_lt hmn), sum_shotCounts, Nat.div_eq_of_lt hmn,
    zero_add]
  exact forall_congr' fun _ ↦ by omega

/-- When $m < n$, a deterministic assignment $\alpha : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ has
balanced per-threat shot counts if and only if $\alpha$ is injective (every interceptor targets a
distinct threat). -/
theorem isBalancedFin_shotCounts_iff_injective_of_lt {m n : ℕ} (hmn : m < n)
    (α : Fin m → Fin n) :
    IsBalancedFin (shotCounts α) ↔ Function.Injective α := by
  rw [isBalancedFin_shotCounts_iff_forall_le_one_of_lt hmn α]
  refine ⟨fun h j₁ j₂ hα ↦ ?_, fun hinj i ↦ ?_⟩
  · have hcard := h (α j₂)
    rw [shotCounts_apply, Finset.card_le_one_iff] at hcard
    exact hcard
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hα⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, rfl⟩)
  · rw [shotCounts_apply, Finset.card_le_one_iff]
    intro j₁ j₂ hj₁ hj₂
    exact hinj ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)

private lemma expectedMissedA_le_sum_shotCounts_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m)
    (hmn : m < n) (hp0 : 0 < p) (hp1 : p < 1) (α : Fin m → Fin n) :
    expectedMissedA m n p ≤ ∑ i : Fin n, (1 - p) ^ shotCounts α i := by
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (hm.trans hmn.le)
  rw [expectedMissedA_eq_sum_balancedFinTuple hn hp0.le hp1.le]
  exact (isDiscreteConvex_pow (sub_nonneg.mpr hp1.le)).sum_le_of_isBalancedFin
    (sum_shotCounts α) (sum_balancedFinTuple hn m) (isBalancedFin_balancedFinTuple n m)

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, Strategy A minimizes the expected number
of missed threats across all deterministic assignments $\alpha : \mathrm{Fin}\,m \to
\mathrm{Fin}\,n$. -/
theorem expectedMissedA_le_expectedMissed_pure_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m)
    (hmn : m < n) (hp0 : 0 < p) (hp1 : p < 1) (α : Fin m → Fin n) :
    expectedMissedA m n p ≤ expectedMissed (PMF.pure α) p := by
  rw [expectedMissed_pure α hp0.le hp1.le]
  exact expectedMissedA_le_sum_shotCounts_of_lt hm hmn hp0 hp1 α

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, Strategy A minimizes the expected number
of missed threats across all randomized or deterministic salvo strategies
$\sigma : \mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$. -/
theorem expectedMissedA_le_expectedMissed_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m)
    (hmn : m < n) (hp0 : 0 < p) (hp1 : p < 1) (σ : PMF (Fin m → Fin n)) :
    expectedMissedA m n p ≤ expectedMissed σ p := by
  rw [expectedMissed_eq_sum σ hp0.le hp1.le]
  calc
    expectedMissedA m n p
      = (∑ α : Fin m → Fin n, (σ α).toReal) * expectedMissedA m n p := by
          rw [σ.sum_toReal_eq_one, one_mul]
    _ = ∑ α : Fin m → Fin n, (σ α).toReal * expectedMissedA m n p := Finset.sum_mul _ _ _
    _ ≤ ∑ α : Fin m → Fin n, (σ α).toReal * ∑ i : Fin n, (1 - p) ^ shotCounts α i :=
          Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
            (expectedMissedA_le_sum_shotCounts_of_lt hm hmn hp0 hp1 α) ENNReal.toReal_nonneg

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, $\mathsf{E}[X_A]$ is the global minimum
(`IsLeast`) of `expectedMissed · p` over all salvo strategies $\sigma : \mathrm{PMF}(\mathrm{Fin}\,m
\to \mathrm{Fin}\,n)$. -/
theorem isLeast_expectedMissed_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m) (hmn : m < n)
    (hp0 : 0 < p) (hp1 : p < 1) :
    IsLeast (Set.range fun σ : PMF (Fin m → Fin n) ↦ expectedMissed σ p)
      (expectedMissedA m n p) := by
  let _ : NeZero n := ⟨(Nat.zero_lt_of_lt (lt_of_le_of_lt hm hmn)).ne'⟩
  refine ⟨⟨evenSalvoPMF m n, (expectedMissedA_eq_expectedMissed_evenSalvoPMF m n p).symm⟩, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact expectedMissedA_le_expectedMissed_of_lt hm hmn hp0 hp1 σ

/-- In the deficit regime $2 \le m < n$ with $0 < p < 1$, a salvo strategy
$\sigma : \mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$ attains the minimum expected number of
missed threats $\mathsf{E}[X_A]$ if and only if every assignment in the support of $\sigma$ is
injective (firing at most one interceptor at each threat). -/
theorem expectedMissed_eq_expectedMissedA_iff_of_lt {m n : ℕ} {p : ℝ} (hm : 2 ≤ m)
    (hmn : m < n) (hp0 : 0 < p) (hp1 : p < 1) (σ : PMF (Fin m → Fin n)) :
    expectedMissed σ p = expectedMissedA m n p ↔
      ∀ α ∈ σ.support, Function.Injective α := by
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 2) (hm.trans hmn.le)
  have hstrict : IsStrictDiscreteConvex (fun k : ℕ ↦ (1 - p) ^ k) :=
    isStrictDiscreteConvex_pow (sub_pos.mpr hp1) (by linarith)
  have hpure_eq : ∀ α : Fin m → Fin n,
      (∑ i : Fin n, (1 - p) ^ shotCounts α i) = expectedMissedA m n p ↔ Function.Injective α := by
    intro α
    rw [expectedMissedA_eq_sum_balancedFinTuple hn hp0.le hp1.le,
      hstrict.sum_eq_iff_isBalancedFin (sum_shotCounts α) (sum_balancedFinTuple hn m)
        (isBalancedFin_balancedFinTuple n m),
      isBalancedFin_shotCounts_iff_injective_of_lt hmn α]
  have hdiff : expectedMissed σ p - expectedMissedA m n p =
      ∑ α : Fin m → Fin n,
        (σ α).toReal * ((∑ i : Fin n, (1 - p) ^ shotCounts α i) - expectedMissedA m n p) := by
    rw [expectedMissed_eq_sum σ hp0.le hp1.le]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, σ.sum_toReal_eq_one, one_mul]
  have hnonneg : ∀ α ∈ (Finset.univ : Finset (Fin m → Fin n)),
      0 ≤ (σ α).toReal *
        ((∑ i : Fin n, (1 - p) ^ shotCounts α i) - expectedMissedA m n p) := fun α _ ↦
    mul_nonneg ENNReal.toReal_nonneg
      (sub_nonneg.mpr (expectedMissedA_le_sum_shotCounts_of_lt hm hmn hp0 hp1 α))
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h α hα ↦ ?_, fun h α _ ↦ ?_⟩
  · have hzero := mul_eq_zero.mp (h α (Finset.mem_univ α))
    have htoReal_ne : (σ α).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff σ α).mp hα, σ.apply_ne_top α⟩
    exact (hpure_eq α).mp (sub_eq_zero.mp (hzero.resolve_left htoReal_ne))
  · by_cases hα : α ∈ σ.support
    · rw [sub_eq_zero.mpr ((hpure_eq α).mpr (h α hα)), mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hα
      rw [hα, ENNReal.toReal_zero, zero_mul]

end OptimalityDeficit

/-! ### 5. Unscaled Product Discrepancy Counterexample and Repaired AM-GM Bound -/

section DiscrepancyAndRepairedAMGM

/-- Concrete standing-assumption-compliant counterexample at $m = 2$, $n = 3$, and $p = 1/2$:
the optimal assignment `evenAssignment 2 3` assigns one interceptor each to the first two threats
and zero to the third, so the two engaged threats have equal survival probabilities
$(1 - 1/2)^1 = 1/2$, yet $\mathsf{E}[X_A] = 2$ whereas the unscaled product expression
$(1 - 1/2)^1 (1 - 1/2)^1 + (3 - 2)$ equals $5/4 \ne 2$. -/
theorem unscaled_product_equality_counterexample :
    (2 : ℕ) ≤ 2 ∧ (2 : ℕ) < 3 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      shotCounts (evenAssignment 2 3) 0 = 1 ∧
      shotCounts (evenAssignment 2 3) 1 = 1 ∧
      shotCounts (evenAssignment 2 3) 2 = 0 ∧
      (1 - (1 / 2 : ℝ)) ^ shotCounts (evenAssignment 2 3) 0 =
        (1 - (1 / 2 : ℝ)) ^ shotCounts (evenAssignment 2 3) 1 ∧
      expectedMissed (PMF.pure (evenAssignment 2 3)) (1 / 2) = 2 ∧
      ((1 - (1 / 2 : ℝ)) ^ 1 * (1 - (1 / 2 : ℝ)) ^ 1) + ((3 : ℝ) - 2) = 5 / 4 ∧
      expectedMissed (PMF.pure (evenAssignment 2 3)) (1 / 2) ≠
        ((1 - (1 / 2 : ℝ)) ^ 1 * (1 - (1 / 2 : ℝ)) ^ 1) + ((3 : ℝ) - 2) := by
  have hsc0 : shotCounts (evenAssignment 2 3) 0 = 1 := by
    rw [shotCounts_evenAssignment, balancedFinTuple_apply]
    decide
  have hsc1 : shotCounts (evenAssignment 2 3) 1 = 1 := by
    rw [shotCounts_evenAssignment, balancedFinTuple_apply]
    decide
  have hsc2 : shotCounts (evenAssignment 2 3) 2 = 0 := by
    rw [shotCounts_evenAssignment, balancedFinTuple_apply]
    decide
  have hexp : expectedMissed (PMF.pure (evenAssignment 2 3)) (1 / 2) = 2 := by
    rw [expectedMissed_pure (evenAssignment 2 3) (by norm_num) (by norm_num), Fin.sum_univ_three,
      hsc0, hsc1, hsc2]
    norm_num
  refine ⟨by decide, by decide, by norm_num, by norm_num, hsc0, hsc1, hsc2,
    by rw [hsc0, hsc1], hexp, by norm_num, ?_⟩
  rw [hexp]
  norm_num

/-- For every $m \ge 2$, $0 < p < 1$, and $c : \mathrm{Fin}\,m \to \mathbb{N}$ with
$\sum_i c_i = m$, the unscaled product $\prod_{i=1}^m (1 - p)^{c_i}$ is strictly less than the sum
$\sum_{i=1}^m (1 - p)^{c_i}$; in particular, equality never holds on any valid parameter triple. -/
theorem unscaled_product_lt_sum_of_ge_two {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp0 : 0 < p)
    (hp1 : p < 1) {c : Fin m → ℕ} (hc : ∑ i : Fin m, c i = m) :
    ∏ i : Fin m, (1 - p) ^ c i < ∑ i : Fin m, (1 - p) ^ c i := by
  have hm_pos : 0 < m := by omega
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hprod : ∏ i : Fin m, (1 - p) ^ c i = (1 - p) ^ m := by
    rw [Finset.prod_pow_eq_pow_sum, hc]
  have hsum_lb : (m : ℝ) * (1 - p) ≤ ∑ i : Fin m, (1 - p) ^ c i := by
    have h := (isDiscreteConvex_pow hq0.le).nsmul_div_mod_le_sum hm_pos hc
    simpa only [Nat.div_self hm_pos, Nat.mod_self, Nat.sub_zero, pow_one, zero_smul, add_zero,
      nsmul_eq_mul] using h
  calc
    ∏ i : Fin m, (1 - p) ^ c i
      = (1 - p) ^ m := hprod
    _ ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    _ = 1 * (1 - p) := by ring
    _ < (m : ℝ) * (1 - p) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast lt_of_lt_of_le one_lt_two hm) hq0
    _ ≤ ∑ i : Fin m, (1 - p) ^ c i := hsum_lb

/-- Repaired arithmetic–geometric mean inequality on $m$ active threats in the deficit regime
$1 \le m < n$ with $0 < p < 1$ and $\sum_{i=1}^m c_i = m$:
(1) the properly scaled geometric-mean lower bound $m (\prod_{i=1}^m (1 - p)^{c_i})^{1/m} + (n - m)$
equals $n - mp$,
(2) $n - mp \le \sum_{i=1}^m (1 - p)^{c_i} + (n - m)$, and
(3) equality holds if and only if $c_i = 1$ for every $i \in \mathrm{Fin}\,m$. -/
theorem repaired_amgm_deficit_bound {m n : ℕ} {p : ℝ} (hm : 1 ≤ m) (hmn : m < n)
    (hp0 : 0 < p) (hp1 : p < 1) {c : Fin m → ℕ} (hc : ∑ i : Fin m, c i = m) :
    (m : ℝ) * (∏ i : Fin m, (1 - p) ^ c i) ^ (1 / (m : ℝ)) + ((n : ℝ) - (m : ℝ)) =
        (n : ℝ) - (m : ℝ) * p ∧
      (n : ℝ) - (m : ℝ) * p ≤ (∑ i : Fin m, (1 - p) ^ c i) + ((n : ℝ) - (m : ℝ)) ∧
      ((∑ i : Fin m, (1 - p) ^ c i) + ((n : ℝ) - (m : ℝ)) = (n : ℝ) - (m : ℝ) * p ↔
        ∀ i : Fin m, c i = 1) := by
  have hm_pos : 0 < m := hm
  have hn : 1 ≤ n := le_trans hm hmn.le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hprod_rpow : (∏ i : Fin m, (1 - p) ^ c i) ^ (1 / (m : ℝ)) = 1 - p := by
    rw [Finset.prod_pow_eq_pow_sum, hc, ← Real.rpow_natCast (1 - p) m, ← Real.rpow_mul hq0.le,
      mul_one_div_cancel hm_ne, Real.rpow_one]
  have hpart1 :
      (m : ℝ) * (∏ i : Fin m, (1 - p) ^ c i) ^ (1 / (m : ℝ)) + ((n : ℝ) - (m : ℝ)) =
        (n : ℝ) - (m : ℝ) * p := by
    rw [hprod_rpow]
    ring
  let v : Fin n → ℕ := fun j ↦ if hj : j.1 < m then c ⟨j.1, hj⟩ else 0
  have hv_sum : ∑ j : Fin n, v j = m := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < m) v]
    have hact : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), v j = m :=
      (Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, lt_trans i.2 hmn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun j hj ↦ by simp [v, (Finset.mem_filter.mp hj).2])).trans hc
    have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m), v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [v, (Finset.mem_filter.mp hj).2]
    rw [hact, hrest, add_zero]
  have hv_obj : ∑ j : Fin n, (1 - p) ^ v j =
      (∑ i : Fin m, (1 - p) ^ c i) + ((n : ℝ) - (m : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < m)
      (fun j ↦ (1 - p) ^ v j)]
    have hact : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), (1 - p) ^ v j =
        ∑ i : Fin m, (1 - p) ^ c i :=
      Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨⟨i.1, lt_trans i.2 hmn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun j hj ↦ by simp [v, (Finset.mem_filter.mp hj).2])
    have hcard_act : (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)).card = m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i _ ↦ ⟨⟨i.1, lt_trans i.2 hmn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    have hcompl : Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m) =
        (Finset.univ.filter (fun j : Fin n ↦ j.1 < m))ᶜ := by
      ext j
      simp
    have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m), (1 - p) ^ v j =
        (n : ℝ) - (m : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun j hj ↦ by
        simp [v, (Finset.mem_filter.mp hj).2],
        Finset.sum_const, hcompl, Finset.card_compl, Fintype.card_fin, hcard_act, nsmul_eq_mul,
        mul_one, Nat.cast_sub hmn.le]
    rw [hact, hrest]
  have hA : expectedMissedA m n p = (n : ℝ) - (m : ℝ) * p :=
    expectedMissedA_eq_of_le hn hmn.le hp0.le hp1.le
  have hpart2 : (n : ℝ) - (m : ℝ) * p ≤ (∑ i : Fin m, (1 - p) ^ c i) + ((n : ℝ) - (m : ℝ)) := by
    rw [← hA, ← hv_obj, expectedMissedA_eq_sum_balancedFinTuple hn hp0.le hp1.le]
    exact (isDiscreteConvex_pow hq0.le).sum_le_of_isBalancedFin
      hv_sum (sum_balancedFinTuple hn m) (isBalancedFin_balancedFinTuple n m)
  refine ⟨hpart1, hpart2, ?_⟩
  rw [← hA, ← hv_obj, expectedMissedA_eq_sum_balancedFinTuple hn hp0.le hp1.le,
    (isStrictDiscreteConvex_pow hq0 (by linarith)).sum_eq_iff_isBalancedFin
      hv_sum (sum_balancedFinTuple hn m) (isBalancedFin_balancedFinTuple n m)]
  refine ⟨fun hbal i ↦ ?_, fun hall ↦ isBalancedFin_iff.mpr fun j₁ j₂ ↦ ?_⟩
  · have hle_all : ∀ k : Fin m, c k ≤ 1 := by
      intro k
      have hk := isBalancedFin_iff.mp hbal ⟨k.1, lt_trans k.2 hmn⟩ ⟨m, hmn⟩
      simpa only [v, k.2, lt_irrefl, ↓reduceDIte, zero_add] using hk
    by_contra hne
    have hci_zero : c i = 0 := by
      have := hle_all i
      omega
    have hlt_sum : ∑ k : Fin m, c k < m := by
      calc
        ∑ k : Fin m, c k
          = c i + ∑ k ∈ Finset.univ.erase i, c k :=
              (Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)).symm
        _ ≤ 0 + ∑ _k ∈ Finset.univ.erase i, 1 := by
              rw [hci_zero]
              exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦ hle_all k) 0
        _ = m - 1 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        _ < m := Nat.sub_lt hm_pos zero_lt_one
    omega
  · dsimp only [v]
    split_ifs with hj₁ hj₂
    · rw [hall ⟨j₁.1, hj₁⟩, hall ⟨j₂.1, hj₂⟩]
      omega
    · rw [hall ⟨j₁.1, hj₁⟩]
    · omega
    · omega

end DiscrepancyAndRepairedAMGM

/-! ### 6. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-degenerate deficit combat engagement ($m = 18$ interceptors against $n = 20$
aerial threats with hit probability $p = 9/10$) simultaneously inhabiting all hypotheses and
conclusions of the deficit-regime mean, strict comparison, efficiency-gain, and global optimality
theorems. -/
theorem exists_deficit_engagement_witness :
    ∃ (m n : ℕ) (p : ℝ),
      2 ≤ m ∧ m < n ∧ 0 < p ∧ p < 1 ∧
        Nonempty (PMF (Fin m → Fin n)) ∧
        expectedMissedA m n p = (n : ℝ) - (m : ℝ) * p ∧
        expectedMissedB m n p = (n : ℝ) * (1 - p / (n : ℝ)) ^ m ∧
        expectedMissedA m n p < expectedMissedB m n p ∧
        0 < efficiencyGain m n p ∧ efficiencyGain m n p < 1 ∧
        IsLeast (Set.range fun σ : PMF (Fin m → Fin n) ↦ expectedMissed σ p)
          (expectedMissedA m n p) := by
  refine ⟨18, 20, 9 / 10, by decide, by decide, by norm_num, by norm_num,
    ⟨evenSalvoPMF 18 20⟩, ?_, ?_, ?_, ?_⟩
  · exact expectedMissedA_eq_of_lt (by decide) (by decide) (by norm_num) (by norm_num)
  · exact expectedMissedB_eq_of_lt (by decide) (by decide) (by norm_num) (by norm_num)
  · exact expectedMissedA_lt_expectedMissedB_of_lt
      (by decide) (by decide) (by norm_num) (by norm_num)
  · obtain ⟨hd0, hd1⟩ :=
      efficiencyGain_mem_Ioo_of_lt (m := 18) (n := 20) (p := 9 / 10)
        (by decide) (by decide) (by norm_num) (by norm_num)
    exact ⟨hd0, hd1,
      isLeast_expectedMissed_of_lt (by decide) (by decide) (by norm_num) (by norm_num)⟩

end NonVacuityWitness

end Papers.arxiv_2608_31143
