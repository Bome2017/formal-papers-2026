module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-!
# Lacunary Sequences, Logarithmic Counting Bounds, and $B_k$-Properties

Formalizes the elementary lacunarity properties from Section 1 (`lines 111–118`) and the
uniqueness of disjoint difference representations used in Lemma 1 of Shi-Qiang
Chen and Quan-Hui Yang, *On a problem of Erdős and Nathanson related to minimal asymptotic bases of
order $h$* (`arXiv:2609.08706`), under standard Lean axioms:

1. **Exponential growth and strict monotonicity**: if $b_{i+1} > k b_i$, then $b_i \ge k^i b_0$;
   if moreover $k \ge 2$ and $b_0 \ge 1$, then $b_i \ge 2^i > i$ and $b$ is strictly increasing
   (`pow_mul_le_of_lacunary`, `two_pow_le_of_lacunary_at`, `lt_of_lacunary_at`,
   `strictMono_of_lacunary`, `two_pow_le_of_lacunary`).
2. **Logarithmic counting bound and density zero**: for $b_0 \ge 1$ and $b_{i+1} > 2 b_i$,
   $B(x) \le \lfloor \log_2 \lfloor x \rfloor_+ \rfloor + 1$, whence $d(B) = 0$ and
   $(B(x) + 1)^m / x \to 0$ for every $m \in \mathbb{N}$
   (`prefixCount_le_log_of_lacunary`, `tendsto_prefixCount_pow_div_zero_of_lacunary`,
   `hasAsymptoticDensity_zero_of_lacunary`).
3. **$B_k$-sequence property**: if $b$ is strictly increasing and $b_{i+1} > k b_i$, then
   $\mathrm{range}(b)$ is a $B_k$-sequence (`isBkSequence_of_lacunary`,
   `isBkSequence_of_lacunary_of_le`).
4. **Uniqueness of disjoint difference representations**: if $b$ is strictly increasing and
   $b_{i+1} > (2h - 2) b_i$, then any two pairs of disjoint $(h - 1)$-tuples $(a_1, a_2)$ and
   $(a'_1, a'_2)$ in $\mathrm{range}(b)$ with the same signed sum difference
   $\sum a_2 - \sum a_1 = \sum a'_2 - \sum a'_1$ have identical sums
   $\sum a_1 = \sum a'_1$ and $\sum a_2 = \sum a'_2$ (and identical tuples when strictly
   increasing) (`unique_diff_of_lacunary`, `unique_diff_tuple_of_lacunary`,
   `subsingleton_disjoint_diff_of_lacunary`).

## Main declarations

* `Papers.arxiv_2609_08706.pow_mul_le_of_lacunary`,
  `Papers.arxiv_2609_08706.two_pow_le_of_lacunary_at`,
  `Papers.arxiv_2609_08706.lt_of_lacunary_at`,
  `Papers.arxiv_2609_08706.strictMono_of_lacunary`,
  `Papers.arxiv_2609_08706.two_pow_le_of_lacunary`.
* `Papers.arxiv_2609_08706.prefixCount_le_log_of_lacunary`,
  `Papers.arxiv_2609_08706.tendsto_prefixCount_pow_div_zero_of_lacunary`,
  `Papers.arxiv_2609_08706.hasAsymptoticDensity_zero_of_lacunary`.
* `Papers.arxiv_2609_08706.isBkSequence_of_lacunary`,
  `Papers.arxiv_2609_08706.isBkSequence_of_lacunary_of_le`.
* `Papers.arxiv_2609_08706.unique_diff_of_lacunary`,
  `Papers.arxiv_2609_08706.unique_diff_tuple_of_lacunary`,
  `Papers.arxiv_2609_08706.subsingleton_disjoint_diff_of_lacunary`.

## Source correspondence

Corresponds to Section 1 (`lines 111–118`) and the $B_{2h-2}$ / disjoint-difference uniqueness
ingredient of Section 2 (`\label{lem1}`, `lines 246–250`) of
`Chenyang20260908.tex` (`arXiv:2609.08706`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Exponential Growth and Strict Monotonicity -/

section Growth

/-- Exponential lower bound `k ^ i * b 0 ≤ b i` for a sequence satisfying
`k * b i < b (i + 1)`. -/
theorem pow_mul_le_of_lacunary {b : ℕ → ℕ} {k : ℕ}
    (hlac : ∀ i : ℕ, k * b i < b (i + 1)) (i : ℕ) :
    k ^ i * b 0 ≤ b i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc k ^ (i + 1) * b 0 = k * (k ^ i * b 0) := by rw [pow_succ', mul_assoc]
      _ ≤ k * b i := Nat.mul_le_mul_left k ih
      _ ≤ b (i + 1) := le_of_lt (hlac i)

/-- Binary exponential lower bound `2 ^ i ≤ b i` when `2 ≤ k`, `1 ≤ b 0`, and
`∀ i, k * b i < b (i + 1)`. -/
theorem two_pow_le_of_lacunary_at {b : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k) (hb0 : 1 ≤ b 0)
    (hlac : ∀ i : ℕ, k * b i < b (i + 1)) (i : ℕ) :
    2 ^ i ≤ b i := by
  calc 2 ^ i ≤ k ^ i := Nat.pow_le_pow_left hk i
    _ = k ^ i * 1 := (mul_one _).symm
    _ ≤ k ^ i * b 0 := Nat.mul_le_mul_left _ hb0
    _ ≤ b i := pow_mul_le_of_lacunary hlac i

/-- Strict index lower bound `i < b i` when `2 ≤ k`, `1 ≤ b 0`, and `∀ i, k * b i < b (i + 1)`. -/
theorem lt_of_lacunary_at {b : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k) (hb0 : 1 ≤ b 0)
    (hlac : ∀ i : ℕ, k * b i < b (i + 1)) (i : ℕ) :
    i < b i :=
  lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_le_of_lacunary_at hk hb0 hlac i)

/-- Strict monotonicity of `b` when `2 ≤ k`, `1 ≤ b 0`, and `∀ i, k * b i < b (i + 1)`. -/
theorem strictMono_of_lacunary {b : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k) (hb0 : 1 ≤ b 0)
    (hlac : ∀ i : ℕ, k * b i < b (i + 1)) :
    StrictMono b := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hbi : 1 ≤ b i := le_trans Nat.one_le_two_pow (two_pow_le_of_lacunary_at hk hb0 hlac i)
  have h1 : b i < k * b i := by nlinarith
  exact lt_trans h1 (hlac i)

/-- Combined growth and monotonicity properties for a lacunary sequence with `2 ≤ k` and
`1 ≤ b 0`. -/
theorem two_pow_le_of_lacunary {b : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k) (hb0 : 1 ≤ b 0)
    (hlac : ∀ i : ℕ, k * b i < b (i + 1)) :
    (∀ i : ℕ, 2 ^ i ≤ b i) ∧ (∀ i : ℕ, i < b i) ∧ StrictMono b :=
  ⟨two_pow_le_of_lacunary_at hk hb0 hlac, lt_of_lacunary_at hk hb0 hlac,
    strictMono_of_lacunary hk hb0 hlac⟩

end Growth

/-! ### 2. Logarithmic Counting Bound and Asymptotic Density Zero -/

section CountingBounds

/-- Logarithmic upper bound `B(x) ≤ Nat.log 2 ⌊x⌋₊ + 1` for a sequence `b : ℕ → ℕ` with `1 ≤ b 0`
and `∀ i, 2 * b i < b (i + 1)`. -/
theorem prefixCount_le_log_of_lacunary {b : ℕ → ℕ} (hb0 : 1 ≤ b 0)
    (hlac : ∀ i : ℕ, 2 * b i < b (i + 1)) (x : ℝ) :
    prefixCount (Set.range b) x ≤ Nat.log 2 ⌊x⌋₊ + 1 := by
  classical
  rw [prefixCount_def, Dynamics.prefixCardIcc_def]
  set N := ⌊x⌋₊
  by_cases hN : N = 0
  · rw [hN]
    have hemp : Set.range b ∩ Set.Icc 1 0 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h1 _
      omega
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  · let F : Finset ℕ := (Finset.range (Nat.log 2 N + 1)).image b
    have hsub : Set.range b ∩ Set.Icc 1 N ⊆ (F : Set ℕ) := by
      rintro y ⟨⟨i, rfl⟩, _, hiN⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩
      exact Nat.le_log_of_pow_le (by omega)
        ((two_pow_le_of_lacunary_at (by omega) hb0 hlac i).trans hiN)
    calc (Set.range b ∩ Set.Icc 1 N).ncard
        ≤ (F : Set ℕ).ncard := Set.ncard_le_ncard hsub F.finite_toSet
      _ = F.card := Set.ncard_coe_finset F
      _ ≤ (Finset.range (Nat.log 2 N + 1)).card := Finset.card_image_le
      _ = Nat.log 2 N + 1 := Finset.card_range _

private lemma one_sub_mul_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hxm : 0 ≤ (m : ℝ) * x * x := by positivity
    calc 1 - ((m + 1 : ℕ) : ℝ) * x
        ≤ 1 - (m : ℝ) * x - x + (m : ℝ) * x * x := by push_cast; linarith
      _ = (1 - (m : ℝ) * x) * (1 - x) := by ring
      _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (m + 1) := (pow_succ (1 - x) m).symm

private lemma add_three_pow_le_three_halves_mul (m n : ℕ) (hn : 3 * m ≤ n) :
    ((n + 3 : ℝ) ^ m) ≤ (3 / 2 : ℝ) * ((n + 2 : ℝ) ^ m) := by
  have hn3_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
  have hx0 : (0 : ℝ) ≤ 1 / (n + 3 : ℝ) := by positivity
  have hx1 : (1 : ℝ) / (n + 3 : ℝ) ≤ 1 := by
    rw [div_le_one hn3_pos]
    linarith
  have hbern : 1 - (m : ℝ) * (1 / (n + 3 : ℝ)) ≤ (1 - 1 / (n + 3 : ℝ)) ^ m :=
    one_sub_mul_le_pow hx0 hx1 m
  have htwo_thirds : (2 / 3 : ℝ) ≤ 1 - (m : ℝ) * (1 / (n + 3 : ℝ)) := by
    have hm_le : (m : ℝ) * 3 ≤ (n + 3 : ℝ) := by exact_mod_cast (by omega : m * 3 ≤ n + 3)
    have hm_div : (m : ℝ) * (1 / (n + 3 : ℝ)) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ hn3_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  have hratio : 1 - 1 / (n + 3 : ℝ) = (n + 2 : ℝ) / (n + 3 : ℝ) := by
    field_simp
    ring
  have hpow : (2 / 3 : ℝ) ≤ ((n + 2 : ℝ) / (n + 3 : ℝ)) ^ m := by
    rw [← hratio]
    exact htwo_thirds.trans hbern
  rw [div_pow] at hpow
  have hpow_pos : (0 : ℝ) < (n + 3 : ℝ) ^ m := pow_pos hn3_pos m
  rw [le_div_iff₀ hpow_pos] at hpow
  linarith

private lemma nat_add_two_pow_div_two_pow_le (m k : ℕ) :
    ((3 * m + k + 2 : ℝ) ^ m) / (2 : ℝ) ^ (3 * m + k) ≤
      (((3 * m + 2 : ℝ) ^ m) / (2 : ℝ) ^ (3 * m)) * ((3 / 4 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((3 * m + ((k + 1 : ℕ) : ℝ) + 2) ^ m) ≤
        (3 / 2 : ℝ) * ((3 * m + k + 2 : ℝ) ^ m) := by
      have heq : (3 * m + ((k + 1 : ℕ) : ℝ) + 2) = ((3 * m + k : ℕ) + 3 : ℝ) := by
        push_cast; ring
      have heq2 : (3 * m + k + 2 : ℝ) = ((3 * m + k : ℕ) + 2 : ℝ) := by
        push_cast; ring
      rw [heq, heq2]
      exact add_three_pow_le_three_halves_mul m (3 * m + k) (by omega)
    have hpow2 : (2 : ℝ) ^ (3 * m + (k + 1)) = 2 * (2 : ℝ) ^ (3 * m + k) := by
      rw [← add_assoc, pow_succ']
    calc ((3 * m + ((k + 1 : ℕ) : ℝ) + 2) ^ m) / (2 : ℝ) ^ (3 * m + (k + 1))
        ≤ ((3 / 2 : ℝ) * ((3 * m + k + 2 : ℝ) ^ m)) / (2 * (2 : ℝ) ^ (3 * m + k)) := by
          rw [hpow2]
          exact div_le_div_of_nonneg_right hstep (by positivity)
      _ = (3 / 4 : ℝ) * (((3 * m + k + 2 : ℝ) ^ m) / (2 : ℝ) ^ (3 * m + k)) := by ring
      _ ≤ (3 / 4 : ℝ) * ((((3 * m + 2 : ℝ) ^ m) / (2 : ℝ) ^ (3 * m)) * ((3 / 4 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (((3 * m + 2 : ℝ) ^ m) / (2 : ℝ) ^ (3 * m)) * ((3 / 4 : ℝ) ^ (k + 1)) := by
          rw [pow_succ']; ring

private lemma tendsto_nat_add_two_pow_div_two_pow (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) ^ m) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
  have hbase : Filter.Tendsto
      (fun k : ℕ ↦ (((3 * m + 2 : ℝ) ^ m) / (2 : ℝ) ^ (3 * m)) * ((3 / 4 : ℝ) ^ k))
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
      (((3 * m + 2 : ℝ) ^ m) / (2 : ℝ) ^ (3 * m))
  have hshift : Filter.Tendsto
      (fun k : ℕ ↦ ((3 * m + k + 2 : ℝ) ^ m) / (2 : ℝ) ^ (3 * m + k))
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase
      (fun k ↦ by positivity) (fun k ↦ ?_)
    simpa [Nat.cast_add, Nat.cast_mul] using nat_add_two_pow_div_two_pow_le m k
  rw [← tendsto_add_atTop_iff_nat (3 * m)]
  simpa [add_comm (3 * m), add_comm (3 * (m : ℝ))] using hshift

private lemma tendsto_log_floor_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Nat.log 2 ⌊x⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro K
  refine ⟨(2 ^ K : ℕ), fun x hx ↦ ?_⟩
  have hfl : 2 ^ K ≤ ⌊x⌋₊ := Nat.le_floor hx
  exact Nat.le_log_of_pow_le (by omega) hfl

/-- For every `m : ℕ`, `((prefixCount (Set.range b) x + 1 : ℝ) ^ m) / x → 0` as `x → ∞`
whenever `1 ≤ b 0` and `∀ i, 2 * b i < b (i + 1)`. -/
theorem tendsto_prefixCount_pow_div_zero_of_lacunary {b : ℕ → ℕ} (hb0 : 1 ≤ b 0)
    (hlac : ∀ i : ℕ, 2 * b i < b (i + 1)) (m : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ ((prefixCount (Set.range b) x + 1 : ℝ) ^ m) / x)
      Filter.atTop (𝓝 0) := by
  have hupper : Filter.Tendsto
      (fun x : ℝ ↦ ((Nat.log 2 ⌊x⌋₊ + 2 : ℝ) ^ m) / (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊))
      Filter.atTop (𝓝 0) :=
    (tendsto_nat_add_two_pow_div_two_pow m).comp tendsto_log_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hfl_pos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
    have hfl_ne : ⌊x⌋₊ ≠ 0 := by omega
    have hcnt : (prefixCount (Set.range b) x + 1 : ℝ) ≤ (Nat.log 2 ⌊x⌋₊ + 2 : ℝ) := by
      have hle := prefixCount_le_log_of_lacunary hb0 hlac x
      exact_mod_cast (by omega : prefixCount (Set.range b) x + 1 ≤ Nat.log 2 ⌊x⌋₊ + 2)
    have hpow_le_x : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hfl_ne
      exact h1.trans (Nat.floor_le (by linarith))
    calc ((prefixCount (Set.range b) x + 1 : ℝ) ^ m) / x
        ≤ ((Nat.log 2 ⌊x⌋₊ + 2 : ℝ) ^ m) / x := by
          gcongr
      _ ≤ ((Nat.log 2 ⌊x⌋₊ + 2 : ℝ) ^ m) / (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le_x

/-- Any lacunary sequence `b : ℕ → ℕ` with `1 ≤ b 0` and `∀ i, 2 * b i < b (i + 1)` has
asymptotic density `0`. -/
theorem hasAsymptoticDensity_zero_of_lacunary {b : ℕ → ℕ} (hb0 : 1 ≤ b 0)
    (hlac : ∀ i : ℕ, 2 * b i < b (i + 1)) :
    ProbabilityTheory.HasAsymptoticDensity (Set.range b) 0 := by
  rw [hasAsymptoticDensity_iff_tendsto_prefixCount_div]
  have h1 : Filter.Tendsto (fun x : ℝ ↦ ((prefixCount (Set.range b) x + 1 : ℝ) ^ 1) / x)
      Filter.atTop (𝓝 0) :=
    tendsto_prefixCount_pow_div_zero_of_lacunary hb0 hlac 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [pow_one]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hx)

end CountingBounds

/-! ### 3. $B_k$-Sequence Property and Uniqueness of Disjoint Differences -/

section BkAndDifference

private lemma multiset_max_mem_of_ne_zero {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ M ∈ s, ∀ x ∈ s, x ≤ M := by
  classical
  have hne : s.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hs
  refine ⟨s.toFinset.max' hne, Multiset.mem_toFinset.mp (Finset.max'_mem _ hne), fun x hx ↦ ?_⟩
  exact Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)

private lemma multiset_eq_of_card_le_of_sum_eq_of_lacunary {b : ℕ → ℕ} {k : ℕ}
    (hb : StrictMono b) (hlac : ∀ i : ℕ, k * b i < b (i + 1)) :
    ∀ {r : ℕ}, r ≤ k → ∀ {s₁ s₂ : Multiset ℕ},
      s₁.card = r → s₂.card = r →
      (∀ x ∈ s₁, x ∈ Set.range b) → (∀ x ∈ s₂, x ∈ Set.range b) →
      s₁.sum = s₂.sum → s₁ = s₂
  | 0, _, s₁, s₂, hc₁, hc₂, _, _, _ => by
    rw [Multiset.card_eq_zero.mp hc₁, Multiset.card_eq_zero.mp hc₂]
  | r + 1, hr, s₁, s₂, hc₁, hc₂, hm₁, hm₂, hsum => by
    have hs₁_ne : s₁ ≠ 0 := by intro h; simp [h] at hc₁
    have hs₂_ne : s₂ ≠ 0 := by intro h; simp [h] at hc₂
    obtain ⟨M₁, hM₁_mem, hM₁_max⟩ := multiset_max_mem_of_ne_zero hs₁_ne
    obtain ⟨M₂, hM₂_mem, hM₂_max⟩ := multiset_max_mem_of_ne_zero hs₂_ne
    obtain ⟨i₁, rfl⟩ := hm₁ M₁ hM₁_mem
    obtain ⟨i₂, rfl⟩ := hm₂ M₂ hM₂_mem
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : b (i₁ + 1) ≤ b i₂ := hb.monotone (Nat.succ_le_of_lt hlt)
        have hsum₁ : s₁.sum ≤ (r + 1) * b i₁ := by
          simpa [hc₁, smul_eq_mul] using Multiset.sum_le_card_nsmul s₁ (b i₁) hM₁_max
        have hsum₂ : b i₂ ≤ s₂.sum := by
          rw [← Multiset.cons_erase hM₂_mem, Multiset.sum_cons]
          exact Nat.le_add_right _ _
        have hmul : (r + 1) * b i₁ ≤ k * b i₁ := Nat.mul_le_mul_right (b i₁) hr
        have hstrict := hlac i₁
        omega
      · have hle : b (i₂ + 1) ≤ b i₁ := hb.monotone (Nat.succ_le_of_lt hgt)
        have hsum₂ : s₂.sum ≤ (r + 1) * b i₂ := by
          simpa [hc₂, smul_eq_mul] using Multiset.sum_le_card_nsmul s₂ (b i₂) hM₂_max
        have hsum₁ : b i₁ ≤ s₁.sum := by
          rw [← Multiset.cons_erase hM₁_mem, Multiset.sum_cons]
          exact Nat.le_add_right _ _
        have hmul : (r + 1) * b i₂ ≤ k * b i₂ := Nat.mul_le_mul_right (b i₂) hr
        have hstrict := hlac i₂
        omega
    subst hi_eq
    have herase_sum : (s₁.erase (b i₁)).sum = (s₂.erase (b i₁)).sum := by
      have h1 : b i₁ + (s₁.erase (b i₁)).sum = s₁.sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hM₁_mem]
      have h2 : b i₁ + (s₂.erase (b i₁)).sum = s₂.sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hM₂_mem]
      omega
    have herase_eq : s₁.erase (b i₁) = s₂.erase (b i₁) :=
      multiset_eq_of_card_le_of_sum_eq_of_lacunary (r := r) hb hlac (by omega)
        (by rw [Multiset.card_erase_of_mem hM₁_mem, hc₁, Nat.pred_succ])
        (by rw [Multiset.card_erase_of_mem hM₂_mem, hc₂, Nat.pred_succ])
        (fun x hx ↦ hm₁ x (Multiset.mem_of_mem_erase hx))
        (fun x hx ↦ hm₂ x (Multiset.mem_of_mem_erase hx))
        herase_sum
    rw [← Multiset.cons_erase hM₁_mem, ← Multiset.cons_erase hM₂_mem, herase_eq]

/-- If `StrictMono b` and `∀ i, k * b i < b (i + 1)`, then `Set.range b` is a $B_k$-sequence. -/
theorem isBkSequence_of_lacunary {b : ℕ → ℕ} {k : ℕ} (hb : StrictMono b)
    (hlac : ∀ i : ℕ, k * b i < b (i + 1)) :
    IsBkSequence k (Set.range b) := by
  intro p F hF
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  obtain ⟨hmem₁, hsum₁⟩ := hF m₁ hm₁
  obtain ⟨hmem₂, hsum₂⟩ := hF m₂ hm₂
  apply Subtype.ext
  exact multiset_eq_of_card_le_of_sum_eq_of_lacunary hb hlac le_rfl
    m₁.2 m₂.2 hmem₁ hmem₂ (hsum₁.trans hsum₂.symm)

/-- Monotonicity of the lacunary $B_k$-sequence conclusion to any order `k' ≤ k`. -/
theorem isBkSequence_of_lacunary_of_le {b : ℕ → ℕ} {k k' : ℕ} (hkk' : k' ≤ k)
    (hb : StrictMono b) (hlac : ∀ i : ℕ, k * b i < b (i + 1)) :
    IsBkSequence k' (Set.range b) :=
  isBkSequence_of_lacunary hb fun i ↦
    lt_of_le_of_lt (Nat.mul_le_mul_right (b i) hkk') (hlac i)

private lemma multiset_ofFn_eq_of_lacunary_diff {b : ℕ → ℕ} {h : ℕ} (hb : StrictMono b)
    (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1))
    {a₁ a₂ a₁' a₂' : Fin (h - 1) → ℕ}
    (ha₁ : ∀ i, a₁ i ∈ Set.range b) (ha₂ : ∀ i, a₂ i ∈ Set.range b)
    (ha₁' : ∀ i, a₁' i ∈ Set.range b) (ha₂' : ∀ i, a₂' i ∈ Set.range b)
    (hdisj : ∀ i j, a₁ i ≠ a₂ j)
    (hdiff : (∑ i, (a₂ i : ℤ)) - (∑ i, (a₁ i : ℤ)) =
      (∑ i, (a₂' i : ℤ)) - (∑ i, (a₁' i : ℤ))) :
    Multiset.ofList (List.ofFn a₁) = Multiset.ofList (List.ofFn a₁') ∧
      Multiset.ofList (List.ofFn a₂) = Multiset.ofList (List.ofFn a₂') := by
  let M₁ : Multiset ℕ := Multiset.ofList (List.ofFn a₁) + Multiset.ofList (List.ofFn a₂')
  let M₂ : Multiset ℕ := Multiset.ofList (List.ofFn a₂) + Multiset.ofList (List.ofFn a₁')
  have hM₁_card : M₁.card = 2 * h - 2 := by
    simp only [M₁, Multiset.card_add, Multiset.coe_card, List.length_ofFn]
    omega
  have hM₂_card : M₂.card = 2 * h - 2 := by
    simp only [M₂, Multiset.card_add, Multiset.coe_card, List.length_ofFn]
    omega
  have hM₁_mem : ∀ x ∈ M₁, x ∈ Set.range b := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [Multiset.mem_coe, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ha₁ i
    · rw [Multiset.mem_coe, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ha₂' i
  have hM₂_mem : ∀ x ∈ M₂, x ∈ Set.range b := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [Multiset.mem_coe, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ha₂ i
    · rw [Multiset.mem_coe, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ha₁' i
  have hsum_nat : (∑ i, a₁ i) + (∑ i, a₂' i) = (∑ i, a₂ i) + (∑ i, a₁' i) := by
    have hz : ((∑ i, a₁ i : ℕ) : ℤ) + ((∑ i, a₂' i : ℕ) : ℤ) =
        ((∑ i, a₂ i : ℕ) : ℤ) + ((∑ i, a₁' i : ℕ) : ℤ) := by
      push_cast at hdiff ⊢
      linarith
    exact_mod_cast hz
  have hM_sum : M₁.sum = M₂.sum := by
    simp only [M₁, M₂, Multiset.sum_add, Multiset.sum_coe, List.sum_ofFn, hsum_nat]
  have hM_eq : M₁ = M₂ :=
    multiset_eq_of_card_le_of_sum_eq_of_lacunary hb hlac le_rfl
      hM₁_card hM₂_card hM₁_mem hM₂_mem hM_sum
  have hdisj_ms : Disjoint (Multiset.ofList (List.ofFn a₁)) (Multiset.ofList (List.ofFn a₂)) := by
    rw [Multiset.disjoint_left]
    intro x hx₁ hx₂
    rw [Multiset.mem_coe, List.mem_ofFn] at hx₁ hx₂
    obtain ⟨i, rfl⟩ := hx₁
    obtain ⟨j, hji⟩ := hx₂
    exact hdisj i j hji.symm
  have hle_a₁ : Multiset.ofList (List.ofFn a₁) ≤ Multiset.ofList (List.ofFn a₁') := by
    have h1 : Multiset.ofList (List.ofFn a₁) ≤ M₂ := by
      rw [← hM_eq]
      exact Multiset.le_add_right _ _
    rw [Multiset.le_iff_count]
    intro x
    have hcnt : (Multiset.ofList (List.ofFn a₁)).count x ≤
        (Multiset.ofList (List.ofFn a₂) + Multiset.ofList (List.ofFn a₁')).count x :=
      Multiset.count_le_of_le x h1
    rw [Multiset.count_add] at hcnt
    by_cases hx : x ∈ Multiset.ofList (List.ofFn a₁)
    · have hx2 : x ∉ Multiset.ofList (List.ofFn a₂) :=
        Multiset.disjoint_left.mp hdisj_ms hx
      rw [Multiset.count_eq_zero_of_notMem hx2, zero_add] at hcnt
      exact hcnt
    · simp [Multiset.count_eq_zero_of_notMem hx]
  have heq_a₁ : Multiset.ofList (List.ofFn a₁) = Multiset.ofList (List.ofFn a₁') :=
    Multiset.eq_of_le_of_card_le hle_a₁ (by simp)
  have heq_a₂ : Multiset.ofList (List.ofFn a₂) = Multiset.ofList (List.ofFn a₂') := by
    have h1 : Multiset.ofList (List.ofFn a₁) + Multiset.ofList (List.ofFn a₂') =
        Multiset.ofList (List.ofFn a₁) + Multiset.ofList (List.ofFn a₂) := by
      calc Multiset.ofList (List.ofFn a₁) + Multiset.ofList (List.ofFn a₂')
          = M₁ := rfl
        _ = M₂ := hM_eq
        _ = Multiset.ofList (List.ofFn a₁') + Multiset.ofList (List.ofFn a₂) := add_comm _ _
        _ = Multiset.ofList (List.ofFn a₁) + Multiset.ofList (List.ofFn a₂) := by rw [heq_a₁]
    exact (add_left_cancel h1).symm
  exact ⟨heq_a₁, heq_a₂⟩

/-- Uniqueness of sums of disjoint `(h - 1)`-tuples in `Set.range b` with a prescribed signed
difference: if `StrictMono b` and `∀ i, (2 * h - 2) * b i < b (i + 1)`, then any two disjoint
`(h - 1)`-tuples `(a₁, a₂)` and `(a₁', a₂')` in `Set.range b` with equal difference
`∑ a₂ - ∑ a₁ = ∑ a₂' - ∑ a₁'` satisfy `∑ a₁ = ∑ a₁'` and `∑ a₂ = ∑ a₂'`. -/
theorem unique_diff_of_lacunary {b : ℕ → ℕ} {h : ℕ} (hb : StrictMono b)
    (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1))
    {a₁ a₂ a₁' a₂' : Fin (h - 1) → ℕ}
    (ha₁ : ∀ i, a₁ i ∈ Set.range b) (ha₂ : ∀ i, a₂ i ∈ Set.range b)
    (ha₁' : ∀ i, a₁' i ∈ Set.range b) (ha₂' : ∀ i, a₂' i ∈ Set.range b)
    (hdisj : ∀ i j, a₁ i ≠ a₂ j)
    (hdiff : (∑ i, (a₂ i : ℤ)) - (∑ i, (a₁ i : ℤ)) =
      (∑ i, (a₂' i : ℤ)) - (∑ i, (a₁' i : ℤ))) :
    (∑ i, a₁ i) = (∑ i, a₁' i) ∧ (∑ i, a₂ i) = (∑ i, a₂' i) := by
  obtain ⟨heq₁, heq₂⟩ :=
    multiset_ofFn_eq_of_lacunary_diff hb hlac ha₁ ha₂ ha₁' ha₂' hdisj hdiff
  refine ⟨?_, ?_⟩
  · simpa [Multiset.sum_coe, List.sum_ofFn] using congrArg Multiset.sum heq₁
  · simpa [Multiset.sum_coe, List.sum_ofFn] using congrArg Multiset.sum heq₂

/-- Tuple-level uniqueness of strictly increasing disjoint `(h - 1)`-tuples in `Set.range b` with
a prescribed signed difference. -/
theorem unique_diff_tuple_of_lacunary {b : ℕ → ℕ} {h : ℕ} (hh : 2 ≤ h) (hb : StrictMono b)
    (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1))
    {a₁ a₂ a₁' a₂' : Fin (h - 1) → ℕ}
    (ha₁_mono : StrictMono a₁) (ha₂_mono : StrictMono a₂)
    (ha₁'_mono : StrictMono a₁') (ha₂'_mono : StrictMono a₂')
    (ha₁ : ∀ i, a₁ i ∈ Set.range b) (ha₂ : ∀ i, a₂ i ∈ Set.range b)
    (ha₁' : ∀ i, a₁' i ∈ Set.range b) (ha₂' : ∀ i, a₂' i ∈ Set.range b)
    (hdisj : ∀ i j, a₁ i ≠ a₂ j)
    (hdiff : (∑ i, (a₂ i : ℤ)) - (∑ i, (a₁ i : ℤ)) =
      (∑ i, (a₂' i : ℤ)) - (∑ i, (a₁' i : ℤ))) :
    a₁ = a₁' ∧ a₂ = a₂' := by
  have hk : IsBkSequence (2 * h - 2) (Set.range b) :=
    isBkSequence_of_lacunary hb hlac
  have hk' : IsBkSequence (h - 1) (Set.range b) := by
    by_cases hh2 : h = 2
    · subst hh2
      intro p F hF
      refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
      apply Subtype.ext
      exact multiset_eq_of_card_le_of_sum_eq_of_lacunary hb hlac (by omega)
        m₁.2 m₂.2 (hF m₁ hm₁).1 (hF m₂ hm₂).1 ((hF m₁ hm₁).2.trans (hF m₂ hm₂).2.symm)
    · exact isBkSequence_of_lacunary_of_le (by omega) hb hlac
  obtain ⟨hsum₁, hsum₂⟩ := unique_diff_of_lacunary hb hlac ha₁ ha₂ ha₁' ha₂' hdisj hdiff
  exact ⟨hk'.eq_of_sum_eq ha₁_mono.monotone ha₁'_mono.monotone ha₁ ha₁' hsum₁,
    hk'.eq_of_sum_eq ha₂_mono.monotone ha₂'_mono.monotone ha₂ ha₂' hsum₂⟩

/-- Subsingleton property for the set of first sums `s = ∑ i, a₁ i` arising from disjoint
`(h - 1)`-tuples `(a₁, a₂)` in `Set.range b` with a fixed signed difference `d : ℤ`. -/
theorem subsingleton_disjoint_diff_of_lacunary {b : ℕ → ℕ} {h : ℕ}
    (hb : StrictMono b) (hlac : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1)) (d : ℤ) :
    {s : ℕ | ∃ a₁ a₂ : Fin (h - 1) → ℕ,
      (∀ i, a₁ i ∈ Set.range b) ∧ (∀ i, a₂ i ∈ Set.range b) ∧
      (∀ i j, a₁ i ≠ a₂ j) ∧ s = ∑ i, a₁ i ∧
      (∑ i, (a₂ i : ℤ)) - (∑ i, (a₁ i : ℤ)) = d}.Subsingleton := by
  rintro s₁ ⟨a₁, a₂, ha₁, ha₂, hdisj₁, rfl, hd₁⟩ s₂ ⟨a₁', a₂', ha₁', ha₂', _, rfl, hd₂⟩
  exact (unique_diff_of_lacunary hb hlac ha₁ ha₂ ha₁' ha₂' hdisj₁ (hd₁.trans hd₂.symm)).1

end BkAndDifference

end Papers.arxiv_2609_08706

end
