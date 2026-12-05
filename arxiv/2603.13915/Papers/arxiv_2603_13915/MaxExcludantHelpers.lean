module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.EulerProducts
public import Papers.arxiv_2603_13915.MockTheta
public import Papers.arxiv_2603_13915.Prelims

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Shared Analytic and Combinatorial Infrastructure for Section 4 (Maximal Excludants)

Provides reusable analytic bounds, power-series coefficient extraction, parity-filtered partition
Euler products, Fubini partition-decomposition summation, and small-$n$ evaluation over
$\mathcal{P}_{od}(n)$ shared by `MaxExcludant` and `MaxExcludantSum`.

## Main declarations

- `tendsto_sub_sum_range_div_pow`, `powerSeries_coeff_eq_unitDisk`: coefficient extraction and
  uniqueness for power series on $\|q\| < 1$.
- `oddEvenFilter`, `hasSum_oddEvenFilter`: Euler-product generating function for partitions with
  distinct odd parts in `O` and unrestricted even parts in `E`.
- `hasSum_shift_pow`, `hasSum_of_partition_decomp`, `card_filter_sub_multiset`: shifting and
  Fubini decomposition for partition generating functions.
- `sum_oddDistinct_eq_enumOdMax`: computable evaluation of sums over $\mathcal{P}_{od}(n)$ for
  small $n$.

## Source correspondence

Supporting infrastructure for Section 4 (`\label{sec4}`, Theorems `\label{thm_abarod}` and
`\label{thm_sigmabar}`) of `MexNew6.tex` (`arXiv:2603.13915v1`).
All results are proved under standard Lean axioms.
-/

public section

open Filter Finset Complex Multiset
open scoped Topology

namespace Papers.arxiv_2603_13915

/-! ### 1. Power-Series Coefficient Extraction and Tail Bounds -/

/-- Helper: `‖q‖ < r` holds eventually along `𝓝[≠] 0` for any `r > 0`. -/
lemma eventually_norm_lt_nhdsWithin {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < r := by
  have h : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ), ‖q‖ < r :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hr) fun _ hq ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hq
  exact h.filter_mono nhdsWithin_le_nhds

/-- Helper: if `‖f q m‖ ≤ C * ‖q‖ ^ (d + 1) * (1 / 2) ^ m` for `‖q‖ ≤ 1 / 4`, then
`(∑' m, f q m) / q ^ d → 0` along `𝓝[≠] 0`. -/
lemma tendsto_tsum_div_pow_zero {f : ℂ → ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hf : ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ∀ m : ℕ, ‖f q m‖ ≤ C * ‖q‖ ^ (d + 1) * (1 / 2 : ℝ) ^ m) :
    Tendsto (fun q : ℂ ↦ (∑' m : ℕ, f q m) / q ^ d) (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_norm_lt_nhdsWithin (by norm_num : (0 : ℝ) < 1 / 4),
    self_mem_nhdsWithin,
    eventually_norm_lt_nhdsWithin (by positivity : (0 : ℝ) < ε / (2 * C + 1))] with q hq14 hq0 hqe
  rw [dist_zero_right, norm_div, norm_pow]
  have hdom : Summable fun m : ℕ ↦ C * ‖q‖ ^ (d + 1) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsum : Summable fun m : ℕ ↦ ‖f q m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hf q hq14.le) hdom
  have hle : ‖∑' m : ℕ, f q m‖ ≤ 2 * C * ‖q‖ ^ (d + 1) := by
    calc ‖∑' m : ℕ, f q m‖ ≤ ∑' m : ℕ, ‖f q m‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' m : ℕ, C * ‖q‖ ^ (d + 1) * (1 / 2 : ℝ) ^ m := hsum.tsum_le_tsum (hf q hq14.le) hdom
      _ = 2 * C * ‖q‖ ^ (d + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring
  have hqd : 0 < ‖q‖ ^ d := pow_pos (norm_pos_iff.mpr hq0) d
  have hpos : 0 < 2 * C + 1 := by positivity
  calc ‖∑' m : ℕ, f q m‖ / ‖q‖ ^ d
      ≤ 2 * C * ‖q‖ ^ (d + 1) / ‖q‖ ^ d := div_le_div_of_nonneg_right hle hqd.le
    _ = 2 * C * ‖q‖ := by rw [pow_succ]; field_simp [hqd.ne']
    _ ≤ (2 * C + 1) * ‖q‖ := by nlinarith [norm_nonneg q]
    _ < (2 * C + 1) * (ε / (2 * C + 1)) := mul_lt_mul_of_pos_left hqe hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- For a power series converging on the open unit disk, subtracting the degree `< N` partial sum
and dividing by `q ^ N` tends to the `N`-th coefficient as `q → 0` along `𝓝[≠] 0`. -/
lemma tendsto_sub_sum_range_div_pow {a : ℕ → ℂ} {F : ℂ → ℂ} (N : ℕ)
    (hF : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ a n * q ^ n) (F q)) :
    Tendsto (fun q : ℂ ↦ (F q - ∑ n ∈ Finset.range N, a n * q ^ n) / q ^ N)
      (𝓝[≠] 0) (𝓝 (a N)) := by
  have hhalf : Summable fun n : ℕ ↦ a n * ((1 / 2 : ℂ) ^ n) :=
    (hF (1 / 2) (by norm_num)).summable
  have h0 : Tendsto (fun n : ℕ ↦ ‖a n * ((1 / 2 : ℂ) ^ n)‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hhalf.tendsto_cofinite_zero.norm
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
  let M : ℝ := max 1 ((Finset.range (M0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun n ↦ ‖a n * ((1 / 2 : ℂ) ^ n)‖)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ n : ℕ, ‖a n‖ ≤ M * 2 ^ n := by
    intro n
    have hle : ‖a n * ((1 / 2 : ℂ) ^ n)‖ ≤ M := by
      by_cases hn : n < M0 + 1
      · exact le_trans (Finset.le_sup' (f := fun k ↦ ‖a k * ((1 / 2 : ℂ) ^ k)‖)
          (Finset.mem_range.mpr hn)) (le_max_right _ _)
      · have hdist := hM0 n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        exact le_trans hdist.le (le_max_left _ _)
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hle
    calc ‖a n‖ = ‖a n‖ * (1 / 2) ^ n * 2 ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ M * 2 ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
  have htail_lim : Tendsto (fun q : ℂ ↦
      (∑' m : ℕ, a (N + 1 + m) * q ^ (N + 1 + m)) / q ^ N) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_tsum_div_pow_zero (C := M * 2 ^ (N + 1)) (by positivity) N fun q hq14 m ↦ ?_
    rw [norm_mul, norm_pow, pow_add]
    calc ‖a (N + 1 + m)‖ * (‖q‖ ^ (N + 1) * ‖q‖ ^ m)
        ≤ (M * 2 ^ (N + 1 + m)) * (‖q‖ ^ (N + 1) * (1 / 4 : ℝ) ^ m) := by
          gcongr; exact hbound (N + 1 + m)
      _ = M * 2 ^ (N + 1) * ‖q‖ ^ (N + 1) * (2 * (1 / 4 : ℝ)) ^ m := by
          rw [pow_add, mul_pow]; ring
      _ = M * 2 ^ (N + 1) * ‖q‖ ^ (N + 1) * (1 / 2 : ℝ) ^ m := by norm_num
  have hlim : Tendsto (fun q : ℂ ↦
      a N + (∑' m : ℕ, a (N + 1 + m) * q ^ (N + 1 + m)) / q ^ N) (𝓝[≠] 0) (𝓝 (a N + 0)) :=
    tendsto_const_nhds.add htail_lim
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_norm_lt_nhdsWithin (by norm_num : (0 : ℝ) < 1 / 4),
    self_mem_nhdsWithin] with q hq14 hq0
  have hhas := hF q (by linarith)
  have hsp := hhas.summable.sum_add_tsum_nat_add (N + 1)
  rw [hhas.tsum_eq, Finset.sum_range_succ] at hsp
  have hqN : q ^ N ≠ 0 := pow_ne_zero N hq0
  have hrew : (∑' m : ℕ, a (m + (N + 1)) * q ^ (m + (N + 1))) =
      ∑' m : ℕ, a (N + 1 + m) * q ^ (N + 1 + m) :=
    tsum_congr fun m ↦ by simp [add_comm]
  rw [hrew] at hsp
  field_simp [hqN]
  linear_combination hsp

/-- Uniqueness of power-series coefficients from identical `HasSum` values on `‖q‖ < 1`. -/
lemma powerSeries_coeff_eq_unitDisk {a b : ℕ → ℂ} {F : ℂ → ℂ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ a n * q ^ n) (F q))
    (hb : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ b n * q ^ n) (F q)) :
    ∀ n : ℕ, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hsum_eq : ∀ q : ℂ,
        ∑ k ∈ Finset.range n, a k * q ^ k = ∑ k ∈ Finset.range n, b k * q ^ k := fun q ↦
      Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
    have h1 := tendsto_sub_sum_range_div_pow n ha
    have h2 := tendsto_sub_sum_range_div_pow n hb
    simp_rw [← hsum_eq] at h2
    exact tendsto_nhds_unique h1 h2

/-! ### 2. Parity-Filtered Partition Euler Products and Fubini Decomposition -/

/-- Partitions of `n` whose odd parts `2j + 1` are distinct with `O j = true` and whose even parts
`2(j + 1)` have `E j = true`. -/
def oddEvenFilter (O E : ℕ → Bool) (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    ∀ i ∈ p.parts,
      if Odd i then O (i / 2) = true ∧ p.parts.count i ≤ 1
      else E (i / 2 - 1) = true

lemma oddEvenFilter_def (O E : ℕ → Bool) (n : ℕ) :
    oddEvenFilter O E n =
      Finset.univ.filter fun p ↦
        ∀ i ∈ p.parts,
          if Odd i then O (i / 2) = true ∧ p.parts.count i ≤ 1
          else E (i / 2 - 1) = true := by rfl

@[simp]
lemma mem_oddEvenFilter {O E : ℕ → Bool} {n : ℕ} {p : n.Partition} :
    p ∈ oddEvenFilter O E n ↔
      (∀ j : ℕ, 2 * j + 1 ∈ p.parts → O j = true ∧ p.parts.count (2 * j + 1) ≤ 1) ∧
      (∀ j : ℕ, 2 * (j + 1) ∈ p.parts → E j = true) := by
  rw [oddEvenFilter_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have := h (2 * j + 1) hj
      have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hodd).elim, show (2 * j + 1) / 2 = j by omega] at this
      exact this
    · have := h (2 * (j + 1)) hj
      have hnotodd : ¬ Odd (2 * (j + 1)) := by rw [Nat.not_odd_iff_even]; exact ⟨j + 1, by ring⟩
      rw [ite_eq_right_iff.mpr fun hc ↦ (hnotodd hc).elim,
        show 2 * (j + 1) / 2 - 1 = j by omega] at this
      exact this
  · rintro ⟨h1, h2⟩ i hi
    have hipos : 0 < i := p.parts_pos hi
    rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hnotodd : ¬ Odd i := by rw [Nat.not_odd_iff_even]; exact ⟨j, hj⟩
      rw [ite_eq_right_iff.mpr fun hc ↦ (hnotodd hc).elim, show i / 2 - 1 = j - 1 by omega]
      exact h2 (j - 1) (by convert hi using 1; omega)
    · subst hj
      have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hodd).elim, show (2 * j + 1) / 2 = j by omega]
      exact h1 j hi

/-- Analytic Euler-product generating function of `oddEvenFilter O E` on `‖q‖ < 1`. -/
theorem hasSum_oddEvenFilter (O E : ℕ → Bool) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((oddEvenFilter O E n).card : ℂ) * q ^ n)
      ((∏' k : ℕ, if O k then 1 + q ^ (2 * k + 1) else 1) *
       (∏' k : ℕ, if E k then (1 - q ^ (2 * k + 2))⁻¹ else 1)) := by
  classical
  let w : ℕ → ℕ → ℂ := fun i c ↦
    if Odd i then (if O (i / 2) && decide (c = 1) then 1 else 0)
    else (if E (i / 2 - 1) then 1 else 0)
  have hw : ∀ i ≥ 1, ∀ c ≥ 1, ‖w i c‖ ≤ (1 : ℝ) ^ c := by
    intro i _ c _; simp only [w, one_pow]; split_ifs <;> simp
  have hmain := hasSum_partition_parity_weight_eq_tprod w zero_le_one hq (by simpa using hq) hw
  have hcoeff : ∀ n : ℕ,
      (∑ p : n.Partition, p.parts.toFinsupp.prod w) = ((oddEvenFilter O E n).card : ℂ) := by
    intro n
    have hcard : ((oddEvenFilter O E n).card : ℂ) =
        ∑ p : n.Partition,
          if (∀ j : ℕ, 2 * j + 1 ∈ p.parts → O j = true ∧ p.parts.count (2 * j + 1) ≤ 1) ∧
            (∀ j : ℕ, 2 * (j + 1) ∈ p.parts → E j = true) then (1 : ℂ) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
      simp only [Nat.cast_one]
      congr 1; ext p; simp [mem_oddEvenFilter]
    rw [hcard]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp :
        (∀ j : ℕ, 2 * j + 1 ∈ p.parts → O j = true ∧ p.parts.count (2 * j + 1) ≤ 1) ∧
        (∀ j : ℕ, 2 * (j + 1) ∈ p.parts → E j = true)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, Finsupp.prod]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Multiset.toFinsupp_support, Multiset.mem_toFinset] at hi
      have hipos : 0 < i := p.parts_pos hi
      simp only [w, Multiset.toFinsupp_apply]
      rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hnotodd : ¬ Odd i := by rw [Nat.not_odd_iff_even]; exact ⟨j, hj⟩
        have hdiv : i / 2 - 1 = j - 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hnotodd h).elim, hdiv,
          hp.2 (j - 1) (by convert hi using 1; omega)]
        simp
      · subst hj
        have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
        have hdiv : (2 * j + 1) / 2 = j := by omega
        have hmem := hp.1 j hi
        have hcpos : 1 ≤ p.parts.count (2 * j + 1) := Multiset.count_pos.mpr hi
        have hc1 : p.parts.count (2 * j + 1) = 1 := by have := hmem.2; omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hodd).elim, hdiv, hmem.1, hc1]
        simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim, Finsupp.prod]
      push Not at hp
      have hex : ∃ i ∈ p.parts, w i (p.parts.count i) = 0 := by
        by_cases h1 : ∀ j : ℕ, 2 * j + 1 ∈ p.parts → O j = true ∧ p.parts.count (2 * j + 1) ≤ 1
        · obtain ⟨j, hjmem, hjnot⟩ := hp h1
          refine ⟨2 * (j + 1), hjmem, ?_⟩
          have hnotodd : ¬ Odd (2 * (j + 1)) := by
            rw [Nat.not_odd_iff_even]; exact ⟨j + 1, by ring⟩
          simp [w, hnotodd, hjnot]
        · push Not at h1
          obtain ⟨j, hjmem, hjbad⟩ := h1
          refine ⟨2 * j + 1, hjmem, ?_⟩
          have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
          have hdiv : (2 * j + 1) / 2 = j := by omega
          simp only [w, ite_eq_left_iff.mpr fun h ↦ (h hodd).elim, hdiv]
          have hnot : (O j && decide (p.parts.count (2 * j + 1) = 1)) = false := by
            cases hOj : O j
            · simp
            · have := hjbad hOj; simp; omega
          rw [hnot]; simp
      obtain ⟨i, himem, hi0⟩ := hex
      refine Finset.prod_eq_zero (i := i)
        (by rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]; exact himem)
        (by simpa [Multiset.toFinsupp_apply] using hi0)
  have hodd_fac : ∀ k : ℕ,
      1 + (∑' c : ℕ, w (2 * k + 1) (c + 1) * q ^ ((2 * k + 1) * (c + 1))) =
        if O k then 1 + q ^ (2 * k + 1) else 1 := by
    intro k
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    cases hk : O k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tsum_congr (g := fun _ ↦ (0 : ℂ)) fun c ↦ by simp [w, hodd, hdiv, hk],
        tsum_zero, add_zero]
    · simp only [↓reduceIte]
      rw [tsum_eq_single 0]
      · simp [w, hodd, hdiv, hk]
      · intro c hc; simp [w, hodd, hdiv, hk, hc]
  have heven_fac : ∀ k : ℕ,
      1 + (∑' c : ℕ, w (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))) =
        if E k then (1 - q ^ (2 * k + 2))⁻¹ else 1 := by
    intro k
    have hnotodd : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by ring⟩
    cases hk : E k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tsum_congr (g := fun _ ↦ (0 : ℂ)) fun c ↦ by simp [w, hnotodd, hk],
        tsum_zero, add_zero]
    · simp only [↓reduceIte]
      have htsum : (∑' c : ℕ, w (2 * k + 2) (c + 1) * q ^ ((2 * k + 2) * (c + 1))) =
          ∑' c : ℕ, q ^ ((2 * k + 2) * (c + 1)) :=
        tsum_congr fun c ↦ by simp [w, hnotodd, hk]
      rw [htsum]; exact one_add_tsum_pow_succ_eq_inv hq (by omega)
  simp_rw [hcoeff, hodd_fac, heven_fac] at hmain
  exact hmain

/-- Shifting a power series by `q ^ s`. -/
lemma hasSum_shift_pow {f : ℕ → ℂ} {S q : ℂ} (s : ℕ)
    (hf : HasSum (fun m : ℕ ↦ f m * q ^ m) S) :
    HasSum (fun n : ℕ ↦ (if s ≤ n then f (n - s) else 0) * q ^ n) (q ^ s * S) := by
  have h1 : HasSum (fun m : ℕ ↦ f m * q ^ (m + s)) (q ^ s * S) :=
    (hf.mul_left (q ^ s)).congr_fun fun m ↦ by rw [pow_add]; ring
  rw [← hasSum_nat_add_iff' s (f := fun n : ℕ ↦ (if s ≤ n then f (n - s) else 0) * q ^ n)]
  have hzero : (∑ n ∈ Finset.range s, (if s ≤ n then f (n - s) else 0) * q ^ n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by simp [not_le.mpr (Finset.mem_range.mp hn)]
  rw [hzero, sub_zero]
  refine h1.congr_fun fun m ↦ ?_
  have hle : s ≤ m + s := Nat.le_add_left s m
  simp [hle]

/-- Fubini summation lemma for nonnegative integer partition decompositions. -/
lemma hasSum_of_partition_decomp {ι : Type*} {a : ℕ → ℕ} {c : ι → ℕ → ℕ} {F : ι → ℂ} {q : ℂ}
    (hsum_a : Summable fun n : ℕ ↦ (a n : ℝ) * ‖q‖ ^ n)
    (hdecomp : ∀ n : ℕ, HasSum (fun i : ι ↦ (c i n : ℝ)) (a n : ℝ))
    (hF : ∀ i : ι, HasSum (fun n : ℕ ↦ (c i n : ℂ) * q ^ n) (F i)) :
    HasSum (fun n : ℕ ↦ (a n : ℂ) * q ^ n) (∑' i : ι, F i) ∧ Summable F := by
  let g : ℕ → ι → ℂ := fun n i ↦ (c i n : ℂ) * q ^ n
  have hnorm_row : ∀ n : ℕ, HasSum (fun i : ι ↦ ‖g n i‖) ((a n : ℝ) * ‖q‖ ^ n) := fun n ↦
    ((hdecomp n).mul_right (‖q‖ ^ n)).congr_fun fun i ↦ by
      simp only [g, norm_mul, norm_pow, Complex.norm_natCast]
  have hnorm_swap : Summable fun p : ℕ × ι ↦ ‖g p.1 p.2‖ :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun n ↦ (hnorm_row n).summable, hsum_a.congr fun n ↦ (hnorm_row n).tsum_eq.symm⟩
  have hswap : Summable fun p : ℕ × ι ↦ g p.1 p.2 := hnorm_swap.of_norm
  have hsig1 : Summable fun p : Σ _ : ℕ, ι ↦ g p.1 p.2 :=
    (Equiv.sigmaEquivProd ℕ ι).summable_iff.mpr hswap
  have hsig2 : Summable fun p : Σ _ : ι, ℕ ↦ g p.2 p.1 :=
    ((Equiv.sigmaEquivProd ι ℕ).trans (Equiv.prodComm ι ℕ)).summable_iff.mpr hswap
  have hcol_has : ∀ n : ℕ, HasSum (fun i : ι ↦ g n i) ((a n : ℂ) * q ^ n) := fun n ↦ by
    have h1 := (Complex.hasSum_ofReal.mpr (hdecomp n)).mul_right (q ^ n)
    simpa only [g, Complex.ofReal_natCast] using h1
  have ha_sig : HasSum (fun n : ℕ ↦ (a n : ℂ) * q ^ n) (∑' p : Σ _ : ℕ, ι, g p.1 p.2) :=
    hsig1.hasSum.sigma hcol_has
  have hF_sig : HasSum F (∑' p : Σ _ : ι, ℕ, g p.2 p.1) :=
    hsig2.hasSum.sigma hF
  have heq_sig : (∑' p : Σ _ : ℕ, ι, g p.1 p.2) = ∑' p : Σ _ : ι, ℕ, g p.2 p.1 :=
    Equiv.tsum_eq ((Equiv.sigmaEquivProd ℕ ι).trans
      ((Equiv.prodComm ℕ ι).trans (Equiv.sigmaEquivProd ι ℕ).symm))
      fun p : Σ _ : ι, ℕ ↦ g p.2 p.1
  rw [heq_sig, ← hF_sig.tsum_eq] at ha_sig
  exact ⟨ha_sig, hF_sig.summable⟩

/-- Absolute summability of `pOd n * ‖q‖ ^ n` on `‖q‖ < 1`. -/
lemma maxEx_summable_pOd_norm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (pOd n : ℝ) * ‖q‖ ^ n := by
  have h1 := (hasSum_pOd (q := (‖q‖ : ℂ)) (by simpa using hq)).summable.norm
  refine h1.congr fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg q)]

/-- Absolute summability of `n * pOd n * ‖q‖ ^ n` on `‖q‖ < 1`. -/
lemma summable_mul_pOd_norm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) * (pOd n : ℝ) * ‖q‖ ^ n := by
  set r : ℝ := (‖q‖ + 1) / 2 with hr_def
  have hr0 : 0 ≤ r := by rw [hr_def]; positivity
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hqr : ‖q‖ < r := by rw [hr_def]; linarith
  have hpOd_r : Summable fun n : ℕ ↦ (pOd n : ℝ) * r ^ n := by
    have h := maxEx_summable_pOd_norm (q := (r : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1)
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using h
  have hratio : ‖q‖ / r < 1 := (div_lt_one (by positivity)).mpr hqr
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) * (‖q‖ / r) ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by positivity) hratio
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun n ↦ (n : ℝ) * (‖q‖ / r) ^ n)
  have hC : ∀ n : ℕ, (n : ℝ) * (‖q‖ / r) ^ n ≤ C := fun n ↦ by
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_sup' (f := fun k : ℕ ↦ (k : ℝ) * (‖q‖ / r) ^ k)
        (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have hdist := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact le_trans hdist.le (le_max_left _ _)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hpOd_r.mul_left C)
  have hrpos : 0 < r := by positivity
  calc (n : ℝ) * (pOd n : ℝ) * ‖q‖ ^ n
      = ((n : ℝ) * (‖q‖ / r) ^ n) * ((pOd n : ℝ) * r ^ n) := by
        rw [div_pow]; field_simp [hrpos.ne']
    _ ≤ C * ((pOd n : ℝ) * r ^ n) := mul_le_mul_of_nonneg_right (hC n) (by positivity)

/-! ### 3. $q$-Pochhammer Bounds and Finite Product Identities -/

/-- Uniform upper bound on `‖qPochhammer a q m‖` for `‖q‖ < 1`. -/
lemma exists_norm_qPochhammer_le (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ‖TauCeti.qPochhammer a q m‖ ≤ C := by
  have ht : Tendsto (fun m : ℕ ↦ ‖TauCeti.qPochhammer a q m‖) atTop
      (𝓝 ‖TauCeti.qPochhammerInf a q‖) := (TauCeti.tendsto_qPochhammer hq a).norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  let C : ℝ := max (‖TauCeti.qPochhammerInf a q‖ + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun m ↦ ‖TauCeti.qPochhammer a q m‖)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun m ↦ ?_⟩
  by_cases hm : m < N + 1
  · exact le_trans (Finset.le_sup' (f := fun k ↦ ‖TauCeti.qPochhammer a q k‖)
      (Finset.mem_range.mpr hm)) (le_max_right _ _)
  · have hdist := hN m (by omega)
    rw [Real.dist_eq, abs_lt] at hdist
    exact le_trans (by linarith) (le_max_left _ _)

/-- Uniform positive lower bound on `‖qPochhammer a q m‖` when `‖a‖ < 1` and `‖q‖ < 1`. -/
lemma exists_norm_qPochhammer_ge {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖TauCeti.qPochhammer a q m‖ := by
  have hne_all : ∀ k : ℕ, a * q ^ k ≠ 1 := fun k h ↦ by
    have hn := congrArg norm h
    rw [norm_mul, norm_pow, norm_one] at hn
    have hle : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    nlinarith [norm_nonneg a]
  have hne : TauCeti.qPochhammerInf a q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq hne_all
  have hpos : 0 < ‖TauCeti.qPochhammerInf a q‖ := norm_pos_iff.mpr hne
  have ht : Tendsto (fun m : ℕ ↦ ‖TauCeti.qPochhammer a q m‖) atTop
      (𝓝 ‖TauCeti.qPochhammerInf a q‖) := (TauCeti.tendsto_qPochhammer hq a).norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (‖TauCeti.qPochhammerInf a q‖ / 2) (by positivity)
  have hne_fin : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let c : ℝ := min (‖TauCeti.qPochhammerInf a q‖ / 2)
    ((Finset.range (N + 1)).inf' hne_fin fun m ↦ ‖TauCeti.qPochhammer a q m‖)
  have hc_pos : 0 < c := by
    refine lt_min (by positivity) ?_
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' hne_fin fun m ↦ ‖TauCeti.qPochhammer a q m‖
    rw [hm]
    exact norm_pos_iff.mpr (TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hne_all k)
  refine ⟨c, hc_pos, fun m ↦ ?_⟩
  by_cases hm : m < N + 1
  · exact le_trans (min_le_right _ _)
      (Finset.inf'_le (f := fun k ↦ ‖TauCeti.qPochhammer a q k‖) (Finset.mem_range.mpr hm))
  · have hdist := hN m (by omega)
    rw [Real.dist_eq, abs_lt] at hdist
    exact le_trans (min_le_left _ _) (by linarith)

/-- Helper: `qPochhammer a q m ≠ 0` when `‖a‖ < 1` and `‖q‖ < 1`. -/
lemma maxEx_qPochhammer_ne_zero {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer a q m ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ h ↦ by
    have hn := congrArg norm h
    rw [norm_mul, norm_pow, norm_one] at hn
    have hle : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    nlinarith [norm_nonneg a]

/-- Finite product identity for `∏' k, if decide (k ∈ s) then f k else 1`. -/
lemma tprod_ite_mem_finset (s : Finset ℕ) (f : ℕ → ℂ) :
    (∏' k : ℕ, if decide (k ∈ s) then f k else 1) = ∏ k ∈ s, f k := by
  rw [tprod_eq_prod (s := s)]
  · exact Finset.prod_congr rfl fun k hk ↦ by simp [hk]
  · intro k hk; simp [hk]

/-- `qPochhammer (-q) (q^2) k = ∏ j ∈ range k, (1 + q^(2*j + 1))`. -/
lemma qPochhammer_neg_odd (q : ℂ) (k : ℕ) :
    TauCeti.qPochhammer (-q) (q ^ 2) k = ∏ j ∈ Finset.range k, (1 + q ^ (2 * j + 1)) := by
  rw [TauCeti.qPochhammer_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']

/-- `(qPochhammer (q^2) (q^2) k)⁻¹ = ∏ j ∈ range k, (1 - q^(2*j + 2))⁻¹`. -/
lemma inv_qPochhammer_even (q : ℂ) (k : ℕ) :
    (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)⁻¹ =
      ∏ j ∈ Finset.range k, (1 - q ^ (2 * j + 2))⁻¹ := by
  rw [TauCeti.qPochhammer_def (q ^ 2) (q ^ 2) k, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have : q ^ 2 * (q ^ 2) ^ j = q ^ (2 * j + 2) := by
    rw [← pow_mul q 2 j, ← pow_add q 2 (2 * j)]; congr 1; ring
  rw [this]

/-- `(qPochhammer (q^(2*k+2)) (q^2) r)⁻¹ = ∏ j ∈ Finset.Ico k (k + r), (1 - q^(2*j+2))⁻¹`. -/
lemma inv_qPochhammer_even_shift (q : ℂ) (k r : ℕ) :
    (TauCeti.qPochhammer (q ^ (2 * k + 2)) (q ^ 2) r)⁻¹ =
      ∏ j ∈ Finset.Ico k (k + r), (1 - q ^ (2 * j + 2))⁻¹ := by
  rw [TauCeti.qPochhammer_def (q ^ (2 * k + 2)) (q ^ 2) r, ← Finset.prod_inv_distrib]
  refine Finset.prod_nbij (s := Finset.range r) (t := Finset.Ico k (k + r)) (fun j ↦ k + j)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right k j, by rw [Finset.mem_range] at hj; omega⟩)
    (fun a _ b _ h ↦ by dsimp at h; omega)
    (fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨j - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
    (fun j _ ↦ ?_)
  have : q ^ (2 * k + 2) * (q ^ 2) ^ j = q ^ (2 * (k + j) + 2) := by
    rw [← pow_mul q 2 j, ← pow_add q (2 * k + 2) (2 * j)]; congr 1; ring
  rw [this]

/-- Uniform lower bound `1 / 2 ≤ ‖qPochhammer a q m‖` for `‖a‖ ≤ 1/4, ‖q‖ ≤ 1/2`. -/
lemma norm_qPochhammer_ge_half {a q : ℂ} (ha : ‖a‖ ≤ 1 / 4) (hq : ‖q‖ ≤ 1 / 2) (m : ℕ) :
    (1 / 2 : ℝ) ≤ ‖TauCeti.qPochhammer a q m‖ := by
  have h1 : ∀ k : ℕ, 1 - ‖a‖ * ‖q‖ ^ k ≤ ‖1 - a * q ^ k‖ := fun k ↦ by
    have := norm_sub_norm_le (1 : ℂ) (a * q ^ k)
    rwa [norm_one, norm_mul, norm_pow] at this
  have hprod : ∀ m : ℕ, 1 - (∑ k ∈ Finset.range m, ‖a‖ * ‖q‖ ^ k) ≤
      ∏ k ∈ Finset.range m, (1 - ‖a‖ * ‖q‖ ^ k) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hterm0 : 0 ≤ ‖a‖ * ‖q‖ ^ m := by positivity
      have hterm1 : ‖a‖ * ‖q‖ ^ m ≤ 1 := by
        have : ‖q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg q) (by linarith)
        nlinarith [norm_nonneg a]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, ‖a‖ * ‖q‖ ^ k :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith
  have hsum_le : (∑ k ∈ Finset.range m, ‖a‖ * ‖q‖ ^ k) ≤ 1 / 2 := by
    calc (∑ k ∈ Finset.range m, ‖a‖ * ‖q‖ ^ k)
        ≤ ∑ k ∈ Finset.range m, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by gcongr with k _
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
          gcongr
          exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).sum_le_tsum
            (Finset.range m) (fun _ _ ↦ by positivity)
      _ = 1 / 2 := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  have hprod_le : (∏ k ∈ Finset.range m, (1 - ‖a‖ * ‖q‖ ^ k)) ≤
      ‖TauCeti.qPochhammer a q m‖ := by
    rw [TauCeti.qPochhammer_def, norm_prod]
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ h1 k)
    have : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) (by linarith)
    nlinarith [norm_nonneg a]
  linarith [hprod m]

/-- Uniform upper bound `‖qPochhammer a q m‖ ≤ exp (1 / 2)` for `‖a‖ ≤ 1/4, ‖q‖ ≤ 1/2`. -/
lemma norm_qPochhammer_le_exp {a q : ℂ} (ha : ‖a‖ ≤ 1 / 4) (hq : ‖q‖ ≤ 1 / 2) (m : ℕ) :
    ‖TauCeti.qPochhammer a q m‖ ≤ Real.exp (1 / 2) := by
  rw [TauCeti.qPochhammer_def, norm_prod]
  calc ∏ k ∈ Finset.range m, ‖1 - a * q ^ k‖
      ≤ ∏ k ∈ Finset.range m, Real.exp (‖a‖ * ‖q‖ ^ k) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        calc ‖1 - a * q ^ k‖ ≤ 1 + ‖a‖ * ‖q‖ ^ k := by
              simpa [norm_mul, norm_pow] using norm_sub_le (1 : ℂ) (a * q ^ k)
          _ ≤ Real.exp (‖a‖ * ‖q‖ ^ k) := by linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ k)]
    _ = Real.exp (∑ k ∈ Finset.range m, ‖a‖ * ‖q‖ ^ k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / 2) := by
        apply Real.exp_le_exp.mpr
        calc (∑ k ∈ Finset.range m, ‖a‖ * ‖q‖ ^ k)
            ≤ ∑ k ∈ Finset.range m, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by gcongr with k _
          _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
          _ ≤ (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
              gcongr
              exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).sum_le_tsum
                (Finset.range m) (fun _ _ ↦ by positivity)
          _ = 1 / 2 := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

/-- Uniform bound `‖(qPochhammerInf x r)⁻¹ - 1‖ ≤ 4 * ‖x‖` for `‖x‖ ≤ 1/2` and `‖r‖ ≤ 1/4`. -/
lemma norm_inv_qPochhammerInf_sub_one_le {x r : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hr : ‖r‖ ≤ 1 / 4) :
    ‖(TauCeti.qPochhammerInf x r)⁻¹ - 1‖ ≤ 4 * ‖x‖ := by
  have hc := cauchy_qBinomial 0 (by linarith : ‖r‖ < 1) (by linarith : ‖x‖ < 1)
  simp only [TauCeti.qPochhammer_zero_left, zero_mul, TauCeti.qPochhammerInf_zero_left,
    one_div] at hc
  have hterm : ∀ k : ℕ, ‖(TauCeti.qPochhammer r r (k + 1))⁻¹ * x ^ (k + 1)‖ ≤
      2 * ‖x‖ * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [norm_mul, norm_inv, norm_pow, pow_succ']
    have hge := norm_qPochhammer_ge_half hr (by linarith : ‖r‖ ≤ 1 / 2) (k + 1)
    have hinv : ‖TauCeti.qPochhammer r r (k + 1)‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; exact hge
    calc ‖TauCeti.qPochhammer r r (k + 1)‖⁻¹ * (‖x‖ * ‖x‖ ^ k)
        ≤ 2 * (‖x‖ * (1 / 2 : ℝ) ^ k) := by gcongr
      _ = 2 * ‖x‖ * (1 / 2 : ℝ) ^ k := by ring
  have hdom : Summable fun k : ℕ ↦ 2 * ‖x‖ * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsum_tail := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
  have hsum_all : Summable fun k : ℕ ↦ (TauCeti.qPochhammer r r k)⁻¹ * x ^ k :=
    (summable_nat_add_iff 1).mp hsum_tail.of_norm
  have hsplit := hsum_all.tsum_eq_zero_add
  rw [hc, TauCeti.qPochhammer_zero, inv_one, pow_zero, mul_one] at hsplit
  have hsub : (TauCeti.qPochhammerInf x r)⁻¹ - 1 =
      ∑' k : ℕ, (TauCeti.qPochhammer r r (k + 1))⁻¹ * x ^ (k + 1) := by linear_combination hsplit
  rw [hsub]
  calc ‖∑' k : ℕ, (TauCeti.qPochhammer r r (k + 1))⁻¹ * x ^ (k + 1)‖
      ≤ ∑' k : ℕ, ‖(TauCeti.qPochhammer r r (k + 1))⁻¹ * x ^ (k + 1)‖ :=
        norm_tsum_le_tsum_norm hsum_tail
    _ ≤ ∑' k : ℕ, 2 * ‖x‖ * (1 / 2 : ℝ) ^ k := hsum_tail.tsum_le_tsum hterm hdom
    _ = 4 * ‖x‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring

/-- Uniform bound `‖qPochhammerInf x r - 1‖ ≤ 6 * exp 1 * ‖x‖` for `‖x‖ ≤ 1/2` and `‖r‖ ≤ 1/4`. -/
lemma norm_qPochhammerInf_sub_one_le {x r : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hr : ‖r‖ ≤ 1 / 4) :
    ‖TauCeti.qPochhammerInf x r - 1‖ ≤ 6 * Real.exp 1 * ‖x‖ := by
  have hr1 : ‖r‖ < 1 := by linarith
  have hx1 : ‖x‖ < 1 := by linarith
  have hne : TauCeti.qPochhammerInf x r ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr1 hx1
  have hle_inf : ‖TauCeti.qPochhammerInf x r‖ ≤ (3 / 2) * Real.exp 1 := by
    have h1 := TauCeti.norm_qPochhammerInf_le hr1 x
    have h1x : ‖1 - x‖ ≤ 3 / 2 := by
      calc ‖1 - x‖ ≤ ‖(1 : ℂ)‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
        _ = 3 / 2 := by norm_num
    have hexp_arg : ‖r‖ * ‖x‖ / (1 - ‖r‖) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg r, norm_nonneg x]
    calc ‖TauCeti.qPochhammerInf x r‖ ≤ ‖1 - x‖ * Real.exp (‖r‖ * ‖x‖ / (1 - ‖r‖)) := h1
      _ ≤ (3 / 2) * Real.exp 1 := by gcongr
  have heq : TauCeti.qPochhammerInf x r - 1 =
      -(TauCeti.qPochhammerInf x r * ((TauCeti.qPochhammerInf x r)⁻¹ - 1)) := by
    field_simp [hne]; ring
  rw [heq, norm_neg, norm_mul]
  calc ‖TauCeti.qPochhammerInf x r‖ * ‖(TauCeti.qPochhammerInf x r)⁻¹ - 1‖
      ≤ ((3 / 2) * Real.exp 1) * (4 * ‖x‖) := by
        gcongr; exact norm_inv_qPochhammerInf_sub_one_le hx hr
    _ = 6 * Real.exp 1 * ‖x‖ := by ring

/-! ### 4. Consecutive Multisets and Shifted Partition Bijection -/

/-- Consecutive-integer multiset `{a, a + 1, ..., a + m - 1}`. -/
def consecMultiset (a m : ℕ) : Multiset ℕ := (Finset.Ico a (a + m)).val

lemma consecMultiset_def (a m : ℕ) : consecMultiset a m = (Finset.Ico a (a + m)).val := by rfl

lemma mem_consecMultiset {a m x : ℕ} :
    x ∈ consecMultiset a m ↔ a ≤ x ∧ x < a + m := by
  simp [consecMultiset_def, Finset.mem_Ico]

lemma count_consecMultiset (a m x : ℕ) :
    (consecMultiset a m).count x = if a ≤ x ∧ x < a + m then 1 else 0 := by
  rw [consecMultiset_def, Multiset.count_eq_of_nodup (Finset.Ico a (a + m)).nodup]
  simp [Finset.mem_Ico]

lemma sum_consecMultiset (a m : ℕ) :
    2 * (consecMultiset a m).sum = m * (2 * a + m - 1) := by
  induction m with
  | zero => simp [consecMultiset_def]
  | succ m ih =>
    have hnot : a + m ∉ Finset.Ico a (a + m) := by simp
    have hsplit : Finset.Ico a (a + (m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hval : consecMultiset a (m + 1) = (a + m) ::ₘ consecMultiset a m := by
      simp only [consecMultiset_def, hsplit, Finset.insert_val_of_notMem hnot]
    rw [hval, Multiset.sum_cons, mul_add, ih]
    cases m with
    | zero => simp
    | succ m =>
      have : 2 * a + (m + 1) - 1 = 2 * a + m := by omega
      have : 2 * a + (m + 1 + 1) - 1 = 2 * a + m + 1 := by omega
      nlinarith

/-- Generic bijection subtracting a fixed mandatory multiset `B` from a filtered partition set. -/
lemma card_filter_sub_multiset {n : ℕ} (B : Multiset ℕ) (O E : ℕ → Bool)
    (P : n.Partition → Prop) [DecidablePred P]
    (hB_pos : ∀ x ∈ B, 0 < x)
    (hsub : ∀ p : n.Partition, P p → B ≤ p.parts)
    (hfwd : ∀ (p : n.Partition) (hp : P p),
      ({ parts := p.parts - B
         parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
         parts_sum := by
           have := congrArg Multiset.sum (Multiset.sub_add_cancel (hsub p hp))
           rw [Multiset.sum_add, p.parts_sum] at this; omega } : (n - B.sum).Partition) ∈
        oddEvenFilter O E (n - B.sum))
    (hbwd : ∀ (hle : B.sum ≤ n) (p' : (n - B.sum).Partition), p' ∈ oddEvenFilter O E (n - B.sum) →
      P { parts := p'.parts + B
          parts_pos := fun hx ↦ by
            rcases Multiset.mem_add.mp hx with h1 | h2
            · exact p'.parts_pos h1
            · exact hB_pos _ h2
          parts_sum := by rw [Multiset.sum_add, p'.parts_sum]; omega }) :
    (Finset.univ.filter P).card =
      if B.sum ≤ n then (oddEvenFilter O E (n - B.sum)).card else 0 := by
  by_cases hle : B.sum ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
    refine Finset.card_bij
      (fun (p : n.Partition) (hp : p ∈ Finset.univ.filter P) ↦
        ({ parts := p.parts - B
           parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
           parts_sum := by
             have := congrArg Multiset.sum
               (Multiset.sub_add_cancel (hsub p (Finset.mem_filter.mp hp).2))
             rw [Multiset.sum_add, p.parts_sum] at this; omega } : (n - B.sum).Partition))
      (fun p hp ↦ hfwd p (Finset.mem_filter.mp hp).2)
      (fun p1 hp1 p2 hp2 heq ↦ by
        have hparts : p1.parts - B = p2.parts - B := congrArg Nat.Partition.parts heq
        ext : 1
        rw [← Multiset.sub_add_cancel (hsub p1 (Finset.mem_filter.mp hp1).2),
            ← Multiset.sub_add_cancel (hsub p2 (Finset.mem_filter.mp hp2).2), hparts])
      (fun p' hp' ↦
        ⟨{ parts := p'.parts + B
           parts_pos := fun hx ↦ by
             rcases Multiset.mem_add.mp hx with h1 | h2
             · exact p'.parts_pos h1
             · exact hB_pos _ h2
           parts_sum := by rw [Multiset.sum_add, p'.parts_sum]; omega },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbwd hle p' hp'⟩,
         by ext : 1; exact Multiset.add_sub_cancel_right⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hp
    have := congrArg Multiset.sum (Multiset.sub_add_cancel (hsub p hp))
    rw [Multiset.sum_add, p.parts_sum] at this
    omega

/-! ### 5. Computable Small-$n$ Enumeration of $\mathcal{P}_{od}(n)$ -/

/-- Decidable list enumerator of odd-distinct partitions of `n` with parts `≤ b`. -/
@[expose] def enumOdMax : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | f + 1, n + 1, b + 1 =>
    (if b ≤ n then
        (enumOdMax f (n - b) (if (b + 1) % 2 = 1 then b else b + 1)).map ((b + 1) :: ·)
      else []) ++ enumOdMax f (n + 1) b

private def IsOdList (b n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ b) ∧ (∀ x, Odd x → l.count x ≤ 1) ∧ l.sum = n

private lemma enumOdMax_ok : ∀ (f n b : ℕ), n + b < f →
    (enumOdMax f n b).Nodup ∧ ∀ l, l ∈ enumOdMax f n b ↔ IsOdList b n l
  | 0, _, _, _ => by omega
  | _ + 1, 0, _, _ => ⟨by simp [enumOdMax], fun l ↦ by
      simp only [enumOdMax, List.mem_singleton, IsOdList]
      exact ⟨fun h ↦ by subst h; simp, fun ⟨_, hle, _, hs⟩ ↦ by
        cases l with | nil => rfl | cons a _ => have := (hle a (by simp)).1; simp at hs; omega⟩⟩
  | _ + 1, _ + 1, 0, _ => ⟨by simp [enumOdMax], fun l ↦ by
      simp only [enumOdMax, List.not_mem_nil, false_iff, IsOdList]; rintro ⟨_, hle, _, hs⟩
      cases l with | nil => simp at hs | cons a _ => have := hle a (by simp); omega⟩
  | f + 1, n + 1, b + 1, _ => by
    set b' := if (b + 1) % 2 = 1 then b else b + 1
    have ih2 := enumOdMax_ok f (n + 1) b (by omega)
    have ih1 : b ≤ n → _ := fun h ↦
      enumOdMax_ok f (n - b) b' (by dsimp [b']; split_ifs <;> omega)
    have hL : ∀ l, l ∈ (if b ≤ n then (enumOdMax f (n - b) b').map ((b + 1) :: ·) else []) ↔
        b ≤ n ∧ ∃ t, t ∈ enumOdMax f (n - b) b' ∧ l = (b + 1) :: t := fun l ↦ by
      split_ifs with h <;> simp [h, eq_comm]
    refine ⟨List.nodup_append.mpr ⟨(by
        by_cases h : b ≤ n
        · rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]; exact (ih1 h).1.map List.cons_injective
        · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]; exact .nil),
      ih2.1, fun l₁ hl₁ _ hl₂ h ↦ by
        subst h; rcases (hL l₁).mp hl₁ with ⟨_, _, _, rfl⟩
        have := ((ih2.2 _).mp hl₂).2.1 (b + 1) (by simp); omega⟩, fun l ↦ ?_⟩
    rw [enumOdMax, List.mem_append, hL, ih2.2]; refine ⟨?_, ?_⟩
    · rintro (⟨hbn, t, ht, rfl⟩ | hr)
      · have hr := ((ih1 hbn).2 t).mp ht
        have hb1 : ∀ x ∈ t, x ≤ b + 1 := fun x hx ↦ by
          have := (hr.2.1 x hx).2; dsimp [b'] at this; split_ifs at this <;> omega
        refine ⟨List.pairwise_cons.mpr ⟨hb1, hr.1⟩, fun x hx ↦ (List.mem_cons.mp hx).elim
          (by omega) fun h ↦ ⟨(hr.2.1 x h).1, hb1 x h⟩, fun x ho ↦ ?_,
          by simp only [List.sum_cons, hr.2.2.2]; omega⟩
        by_cases hxb : x = b + 1
        · subst hxb; have hm := Nat.odd_iff.mp ho
          rw [List.count_cons_self, List.count_eq_zero.mpr fun h ↦ by
            have := (hr.2.1 _ h).2; simp [b', hm] at this]
        · rw [List.count_cons_of_ne (Ne.symm hxb)]; exact hr.2.2.1 x ho
      · exact ⟨hr.1, fun x hx ↦ ⟨(hr.2.1 x hx).1, Nat.le_succ_of_le (hr.2.1 x hx).2⟩, hr.2.2⟩
    · rintro ⟨hpw, hbd, hod, hs⟩; cases l with
      | nil => simp at hs
      | cons a t =>
        have hh := hbd a (by simp); have hpw' := List.pairwise_cons.mp hpw
        by_cases hab : a = b + 1
        · subst hab; have hbn : b ≤ n := by simp only [List.sum_cons] at hs; omega
          left; refine ⟨hbn, t, ((ih1 hbn).2 t).mpr ⟨hpw'.2, fun x hx ↦
              ⟨(hbd x (by simp [hx])).1, ?_⟩,
            fun x ho ↦ le_trans (by rw [List.count_cons]; omega) (hod x ho),
            by simp only [List.sum_cons] at hs; omega⟩, rfl⟩
          dsimp [b']; split_ifs with hm
          · have hc := hod (b + 1) (Nat.odd_iff.mpr hm); rw [List.count_cons_self] at hc
            have : x ≠ b + 1 := fun h ↦ by have := List.count_pos_iff.mpr (h ▸ hx); omega
            have := hpw'.1 x hx; omega
          · exact hpw'.1 x hx
        · right; refine ⟨hpw, fun x hx ↦ ⟨(hbd x hx).1, ?_⟩, hod, hs⟩
          exact (List.mem_cons.mp hx).elim (by omega) fun hxt ↦ by have := hpw'.1 x hxt; omega

/-- Evaluates any statistic depending only on `p.parts` summed over `oddDistinct n` using
the computable list `enumOdMax (2 * n + 1) n n`. -/
lemma sum_oddDistinct_eq_enumOdMax (n : ℕ) (g : Multiset ℕ → ℕ) :
    (∑ p ∈ oddDistinct n, g p.parts) =
      ((enumOdMax (2 * n + 1) n n).map fun (l : List ℕ) ↦ g (l : Multiset ℕ)).sum := by
  have hs := enumOdMax_ok (2 * n + 1) n n (by omega)
  have hlist : ((enumOdMax (2 * n + 1) n n).map fun (l : List ℕ) ↦ g (l : Multiset ℕ)).sum =
      ∑ l ∈ (enumOdMax (2 * n + 1) n n).toFinset, g (l : Multiset ℕ) :=
    (List.sum_toFinset (fun l : List ℕ ↦ g (l : Multiset ℕ)) hs.1).symm
  rw [hlist]
  refine Finset.sum_nbij (fun p ↦ p.parts.sort (· ≥ ·))
    (fun p hp ↦ ?_)
    (fun p _ q _ h ↦ Nat.Partition.ext (by
      dsimp at h
      rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·), h]))
    (fun l hl ↦ ?_)
    (fun p _ ↦ by rw [Multiset.sort_eq])
  · rw [List.mem_toFinset, hs.2]
    have hst : ((p.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = p.parts :=
      Multiset.sort_eq p.parts (· ≥ ·)
    refine ⟨Multiset.pairwise_sort _ _, fun x hx ↦
      ⟨p.parts_pos (hst ▸ Multiset.mem_coe.mpr hx),
       Nat.Partition.le_of_mem_parts (hst ▸ Multiset.mem_coe.mpr hx)⟩,
      fun x ho ↦ ?_, by rw [← Multiset.sum_coe, hst, p.parts_sum]⟩
    rw [← Multiset.coe_count, hst]
    exact (mem_oddDistinct_iff_forall.mp hp) x ho
  · rw [Finset.mem_coe, List.mem_toFinset, hs.2] at hl
    let p : n.Partition :=
      ⟨(l : Multiset ℕ), fun hx ↦ (hl.2.1 _ (Multiset.mem_coe.mp hx)).1,
        by rw [Multiset.sum_coe, hl.2.2.2]⟩
    refine ⟨p, Finset.mem_coe.mpr (mem_oddDistinct_iff_forall.mpr fun x ho ↦ by
        simpa [p, Multiset.coe_count] using hl.2.2.1 x ho), ?_⟩
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq p.parts (· ≥ ·))).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort _ _) hl.1

end Papers.arxiv_2603_13915
