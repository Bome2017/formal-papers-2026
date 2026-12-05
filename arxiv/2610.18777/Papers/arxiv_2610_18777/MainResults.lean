module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.Models
public import Papers.arxiv_2610_18777.DeterministicUpper
public import Papers.arxiv_2610_18777.DeterministicLower
public import Papers.arxiv_2610_18777.DeterministicDemandOR
public import Papers.arxiv_2610_18777.RandUpperBound
public import Papers.arxiv_2610_18777.RandUpperBoundCorollaries
public import Papers.arxiv_2610_18777.RandLowerBound
public import Papers.arxiv_2610_18777.DemandOR
public import Papers.arxiv_2610_18777.DemandORCoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Headline Results of `arXiv:2610.18777`

This module assembles the headline introduction theorems (`intro.tex`) and the
deterministic-versus-randomised separation corollary (`cor:deterministic-randomised-separation`,
`deterministic.tex:658`) directly from the technical theorems proved across the other modules of
`Papers.arxiv_2610_18777`:

- `thm_intro_non_adaptive` (`intro.tex:40`, Theorem 1): tight 1-round `Θ(n^{(1-δ)/2})` tradeoff
  with `O(n^{1+δ})` demand queries for `δ ∈ [-1, 1]` (expectation, and prob `≥ 2/3` for `δ ≥ 0`).
- `thm_intro_few_rounds` (`intro.tex:54`, `thm:few-rounds`): `k ≤ log n` rounds with `O(n)` demand
  queries per round, comparing the `Ω(n^{1/(2k)} / k)` lower bound with the `O(n^{1/(k+1)} / k)`
  upper bound (both in expectation and with probability `≥ 2/3`).
- `thm_intro_const_approx` (`intro.tex:83`, `thm:const-approx`): `Θ(log n / log log n)` round
  complexity for constant-factor approximation with `O(n)` demand queries per round.
- `thm_intro_deterministic` (`intro.tex:103`, `thm:intro-deterministic`): deterministic
  infeasibility for `k q < n` and near-tight `O(n² log² n / (k² q))` /
  `Ω(n² / (k² q log(2 + k q / n)))` bounds for `k q ≥ n`.
- `thm_intro_dor_query` (`intro.tex:133`, `thm:intro-dor-query`): randomised Demand-OR upper bounds
  matching the demand-query round tradeoff up to polylogarithmic query overhead.
- `cor_deterministic_randomised_separation` (`deterministic.tex:658`): polynomial separation
  between deterministic `Θ̃(√n)` and randomised `O(log n / log log n)` round complexity for
  constant-factor approximation of maximum matching and minimum vertex cover with `Θ(n)` queries
  per round.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Elementary real-power helpers for headline theorems -/

private lemma nat_rpow_inv_succ_le_two {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) ≤ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1 : ℕ) := by
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    have hle : k ≤ 2 ^ (k + 1) := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      omega
    exact_mod_cast hle
  have h1 := Real.rpow_le_rpow hk_pos.le hpow (show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity)
  rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num)] at h1
  have hexp : ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (k + 1 : ℝ)) = 1 := by
    push_cast; field_simp
  rw [hexp, Real.rpow_one] at h1
  exact h1

private lemma nat_div_two_le_rpow_div_succ {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / 2 ≤ (k : ℝ) ^ ((k : ℝ) / (k + 1 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2 := nat_rpow_inv_succ_le_two hk
  have hsplit : (k : ℝ) =
      (k : ℝ) ^ ((k : ℝ) / (k + 1 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) := by
    rw [← Real.rpow_add hk_pos]
    have hexp : (k : ℝ) / (k + 1 : ℝ) + (1 : ℝ) / (k + 1 : ℝ) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left h2
    (Real.rpow_nonneg hk_pos.le ((k : ℝ) / (k + 1 : ℝ)))
  linarith

private lemma two_pow_le_of_le_log {n k : ℕ} (hn : 1 ≤ n) (hk : (k : ℝ) ≤ Real.log (n : ℝ)) :
    2 ^ k ≤ n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp (k : ℝ) := by
    push_cast
    calc
      (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2e k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have h2 : Real.exp (k : ℝ) ≤ (n : ℝ) := by
    calc
      Real.exp (k : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hk
      _ = (n : ℝ) := Real.exp_log hnpos
  exact_mod_cast h1.trans h2

private lemma min_n2_ceil_rpow_bounds {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ_lo : -1 ≤ δ) (hδ_hi : δ ≤ 1) :
    let q : ℕ := min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
    1 ≤ q ∧ q ≤ n ^ 2 ∧
      (n : ℝ) ^ (1 + δ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * (n : ℝ) ^ (1 + δ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + δ) := Real.one_le_rpow hn1 (by linarith)
  have hpow_le_n2 : (n : ℝ) ^ (1 + δ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 (show 1 + δ ≤ (2 : ℝ) by linarith)
    simpa [Real.rpow_two] using h
  set q : ℕ := min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
  have hq_cast : (q : ℝ) = min ((n ^ 2 : ℕ) : ℝ) (⌈(n : ℝ) ^ (1 + δ)⌉₊ : ℝ) := by
    dsimp only [q]; exact_mod_cast Nat.cast_min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
  have hq_ge : (n : ℝ) ^ (1 + δ) ≤ (q : ℝ) := by
    rw [hq_cast]; exact le_min hpow_le_n2 (Nat.le_ceil _)
  have hq_le : (q : ℝ) ≤ 2 * (n : ℝ) ^ (1 + δ) := by
    rw [hq_cast]
    have hceil_lt : (⌈(n : ℝ) ^ (1 + δ)⌉₊ : ℝ) < (n : ℝ) ^ (1 + δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    exact (min_le_right _ _).trans (by linarith)
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ (q : ℝ) := hpow_ge1.trans hq_ge
    exact_mod_cast this
  exact ⟨hq1, min_le_left _ _, hq_ge, hq_le⟩

/-! ### Theorem 1 (`intro.tex:40`): Non-adaptive / One-round tight tradeoff -/

/-- **Theorem 1 (Non-adaptive / One round)** (`intro.tex:40`):
For every `δ ∈ [-1, 1]`:
1. (Lower bound) For `n ≥ 100`, `c₀ ≥ 1`, and any randomised 1-round demand-query algorithm using
   at most `c₀ n^{1+δ}` queries, there exists an `n × n` bipartite graph `G` with `μ(G) ≥ n / 10`
   on which `E[W] ≤ (68 c₀ + 8) n^{(1+δ)/2}` (forcing expected-size approximation factor
   `Ω(n^{(1-δ)/2})`), and any `ρ`-approximation with probability `≥ 2/3` must satisfy
   `n^{(1-δ)/2} ≤ (1020 c₀ + 120) ρ`.
2. (Upper bound) For every `n ≥ 1`, setting `q := min (n²) ⌈n^{1+δ}⌉₊ ≤ 2 n^{1+δ}`, there is an
   always-valid randomised 1-round `q`-query algorithm achieving expected-size approximation factor
   at most `48 n^{(1-δ)/2}` on every graph `G`. Moreover, when `δ ≥ 0`, the same algorithm achieves
   approximation factor `128 n^{(1-δ)/2}` with probability at least `2/3` on every graph `G`. -/
theorem thm_intro_non_adaptive :
    (∀ {n q : ℕ} {Ω : Type*} [Fintype Ω], 100 ≤ n →
      ∀ {δ c₀ : ℝ}, -1 ≤ δ → δ ≤ 1 → 1 ≤ c₀ →
        (q : ℝ) ≤ c₀ * (n : ℝ) ^ (1 + δ) →
        ∀ (alg : RandDemandAlg n 1 q Ω (Finset (Fin n × Fin n))),
          ∃ G : BipartiteGraph n,
            (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) ∧
            alg.expectedMatchingSize G ≤ (68 * c₀ + 8) * (n : ℝ) ^ ((1 + δ) / 2) ∧
            ∀ ρ : ℝ, 0 < ρ →
              (2 / 3 : ℝ) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / ρ) →
              (n : ℝ) ^ ((1 - δ) / 2) ≤ (1020 * c₀ + 120) * ρ) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {δ : ℝ}, -1 ≤ δ → δ ≤ 1 →
      let q : ℕ := min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
      (q : ℝ) ≤ 2 * (n : ℝ) ^ (1 + δ) ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (alg : RandDemandAlg n 1 q Ω (Finset (Fin n × Fin n))),
        alg.AlwaysValid ∧
        (∀ G : BipartiteGraph n,
          (maxMatchingSize G : ℝ) ≤
            48 * (n : ℝ) ^ ((1 - δ) / 2) * alg.expectedMatchingSize G) ∧
        (0 ≤ δ → ∀ G : BipartiteGraph n,
          (2 / 3 : ℝ) ≤ alg.probMatchingGe G
            ((maxMatchingSize G : ℝ) / (128 * (n : ℝ) ^ ((1 - δ) / 2))))) := by
  refine ⟨fun {n q Ω} _ hn {δ c₀} hδ_lo hδ_hi hc₀ hq alg ↦
    cor_random_lb_consequences.{_, 0}.1 hn hδ_lo hδ_hi hc₀ hq alg, ?_⟩
  intro n hn δ hδ_lo hδ_hi
  dsimp only
  obtain ⟨hq1, _, hq_ge, hq_le⟩ := min_n2_ceil_rpow_bounds hn hδ_lo hδ_hi
  set q : ℕ := min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 - δ) / 2) := Real.one_le_rpow hn1 (by linarith)
  have hs_ge : (n : ℝ) ^ δ ≤ (q : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos, ← Real.rpow_add_one hnpos.ne', add_comm]
    exact hq_ge
  have halpha_le : max (1 : ℝ) ((n : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) + 1 : ℝ)) /
        (((1 : ℕ) : ℝ) * ((q : ℝ) / (n : ℝ))) ^ (((1 : ℕ) : ℝ) / ((1 : ℕ) + 1 : ℝ))) ≤
      (n : ℝ) ^ ((1 - δ) / 2) := by
    refine max_le hpow_ge1 ?_
    simp only [Nat.cast_one, one_mul]
    have h12 : (1 : ℝ) / (1 + 1 : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [h12]
    have hden : (n : ℝ) ^ (δ / 2) ≤ ((q : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hnpos.le δ) hs_ge
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hnpos.le] at h
      simpa [div_eq_mul_inv] using h
    calc
      (n : ℝ) ^ (1 / 2 : ℝ) / ((q : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (δ / 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hnpos.le _) (Real.rpow_pos_of_pos hnpos _)
              hden
      _ = (n : ℝ) ^ ((1 - δ) / 2) := by
            rw [← Real.rpow_sub hnpos]; congr 1; ring
  refine ⟨hq_le, ?_⟩
  by_cases hnq : n ≤ q
  · refine ⟨HighTape n 1 (q / n), inferInstance, indepNbrGreedyHigh (k := 1) hn hnq,
      indepNbrGreedyHigh_alwaysValid hn hnq, ?_, ?_⟩
    · intro G
      have hexp := indep_nbr_greedy_expected_size_high hn le_rfl hnq G
      have hfac := approx_factor_of_expected_size hn le_rfl hq1
        (Nat.cast_nonneg _) (by exact_mod_cast maxMatchingSize_le_n G) hexp
      dsimp only at hfac
      have hexp_nn : 0 ≤ (indepNbrGreedyHigh (k := 1) hn hnq).expectedMatchingSize G := by
        rw [RandDemandAlg.expectedMatchingSize_eq]
        exact pmfExpect_nonneg _ fun _ ↦ Nat.cast_nonneg _
      exact hfac.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left halpha_le (by norm_num)) hexp_nn)
    · intro _ G
      have hprob := indep_nbr_greedy_prob_high hn le_rfl hnq G
      dsimp only at hprob
      rw [RandDemandAlg.probMatchingGe_eq] at hprob ⊢
      refine hprob.trans (pmfProb_mono _ fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hmin : (maxMatchingSize G : ℝ) / (n : ℝ) ^ ((1 - δ) / 2) ≤
          min (maxMatchingSize G : ℝ)
            (((maxMatchingSize G : ℝ) * ((1 : ℕ) * ((q : ℝ) / (n : ℝ)))) ^
              (((1 : ℕ) : ℝ) / ((1 : ℕ) + 1 : ℝ))) := by
        refine le_min (div_le_self (Nat.cast_nonneg _) hpow_ge1) ?_
        simp only [Nat.cast_one, one_mul]
        have h12 : (1 : ℝ) / (1 + 1 : ℝ) = (1 / 2 : ℝ) := by norm_num
        rw [h12, Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
        set μ : ℝ := (maxMatchingSize G : ℝ)
        by_cases hμ0 : μ = 0
        · rw [hμ0, zero_div]; positivity
        have hμpos : 0 < μ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hμ0)
        have hμn : μ ≤ (n : ℝ) := by dsimp only [μ]; exact_mod_cast maxMatchingSize_le_n G
        have hμsplit : μ = μ ^ (1 / 2 : ℝ) * μ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hμpos]; norm_num
        have hμ12 : μ ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hμpos.le hμn (by norm_num)
        have hden : (n : ℝ) ^ (δ / 2) ≤ ((q : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := by
          have h := Real.rpow_le_rpow (Real.rpow_nonneg hnpos.le δ) hs_ge
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul hnpos.le] at h
          simpa [div_eq_mul_inv] using h
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hnpos _)]
        calc
          μ = μ ^ (1 / 2 : ℝ) * μ ^ (1 / 2 : ℝ) := hμsplit
          _ ≤ μ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hμ12 (by positivity)
          _ = μ ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ ((1 - δ) / 2)) := by
            congr 1; rw [← Real.rpow_add hnpos]; congr 1; ring
          _ ≤ μ ^ (1 / 2 : ℝ) * (((q : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 - δ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hden (Real.rpow_nonneg hnpos.le _)) (by positivity)
          _ = μ ^ (1 / 2 : ℝ) * ((q : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 - δ) / 2) := by
            ring
      have hdiv_eq : (maxMatchingSize G : ℝ) / (128 * (n : ℝ) ^ ((1 - δ) / 2)) =
          (1 / 128 : ℝ) * ((maxMatchingSize G : ℝ) / (n : ℝ) ^ ((1 - δ) / 2)) := by ring
      rw [hdiv_eq]
      exact (mul_le_mul_of_nonneg_left hmin (by norm_num)).trans hω
  · push Not at hnq
    refine ⟨LowTape n 1 q hq1, inferInstance, indepNbrGreedyLow (k := 1) hq1 hnq,
      indepNbrGreedyLow_alwaysValid hq1 hnq, ?_, ?_⟩
    · intro G
      have hexp := indep_nbr_greedy_expected_size_low le_rfl hq1 hnq G
      have hfac := approx_factor_of_expected_size hn le_rfl hq1
        (Nat.cast_nonneg _) (by exact_mod_cast maxMatchingSize_le_n G) hexp
      dsimp only at hfac
      have hexp_nn : 0 ≤ (indepNbrGreedyLow (k := 1) hq1 hnq).expectedMatchingSize G := by
        rw [RandDemandAlg.expectedMatchingSize_eq]
        exact pmfExpect_nonneg _ fun _ ↦ Nat.cast_nonneg _
      exact hfac.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left halpha_le (by norm_num)) hexp_nn)
    · intro hδ0
      exfalso
      have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hn_le_q : n ≤ q := by exact_mod_cast hn_le_pow.trans hq_ge
      omega

/-! ### Theorem `thm:few-rounds` (`intro.tex:54`): Few rounds, `O(n)` queries per round -/

/-- **Theorem `thm:few-rounds` (Few rounds, `O(n)` queries)** (`intro.tex:54`):
For `n ≥ 100` and `1 ≤ k` with `k ≤ log n`:
1. (Lower bound) For any `c₀ ≥ 1`, `q ≤ c₀ n`, and any randomised `k`-round `q`-query demand-query
   algorithm `alg`, there is an `n × n` bipartite graph `G` with `μ(G) ≥ n / 10` on which
   `E[W] ≤ (68 c₀ + 8) k n^{1 - 1/(2k)}` (forcing expected-size approximation factor
   `Ω(n^{1/(2k)} / k)`), and any `ρ`-approximation with probability `≥ 2/3` satisfies
   `max 1 (n^{1/(2k)} / k) ≤ (1020 c₀ + 120) ρ`.
2. (Upper bound) There is an always-valid randomised `k`-round `n`-query demand-query algorithm
   achieving approximation factor `96 max {1, n^{1/(k+1)} / k}` in expectation and
   `256 max {1, n^{1/(k+1)} / k}` with probability at least `2/3` on every `n × n` bipartite
   graph `G`. -/
theorem thm_intro_few_rounds :
    (∀ {n k q : ℕ} {Ω : Type*} [Fintype Ω], 100 ≤ n → 1 ≤ k → (k : ℝ) ≤ Real.log (n : ℝ) →
      ∀ {c₀ : ℝ}, 1 ≤ c₀ → (q : ℝ) ≤ c₀ * (n : ℝ) →
        ∀ (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))),
          ∃ G : BipartiteGraph n,
            (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) ∧
            alg.expectedMatchingSize G ≤
              (68 * c₀ + 8) * ((k : ℝ) * (n : ℝ) ^ (1 - 1 / (2 * (k : ℝ)))) ∧
            ∀ ρ : ℝ, 0 < ρ →
              (2 / 3 : ℝ) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / ρ) →
              max 1 ((n : ℝ) ^ (1 / (2 * (k : ℝ))) / (k : ℝ)) ≤ (1020 * c₀ + 120) * ρ) ∧
    (∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
      ∃ (Ω : Type) (_ : Fintype Ω) (alg : RandDemandAlg n k n Ω (Finset (Fin n × Fin n))),
        alg.AlwaysValid ∧
        (∀ G : BipartiteGraph n,
          (maxMatchingSize G : ℝ) ≤
            96 * max 1 ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ)) *
              alg.expectedMatchingSize G) ∧
        (∀ G : BipartiteGraph n,
          (2 / 3 : ℝ) ≤ alg.probMatchingGe G
            ((maxMatchingSize G : ℝ) /
              (256 * max 1 ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ)))))) := by
  constructor
  · intro n k q Ω _ hn hk hklog c₀ hc₀ hq alg
    have h2k : 2 ^ k ≤ n := two_pow_le_of_le_log (by omega) hklog
    have hq' : (q : ℝ) ≤ c₀ * (n : ℝ) ^ (1 + (0 : ℝ)) := by simpa using hq
    have h := thm_random_lb_expectation hn hk h2k (by norm_num : (-1 : ℝ) ≤ 0)
      (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ)) hc₀ hq' alg
    simpa only [zero_div, sub_zero] using h
  · intro n k hn hk
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) ^ ((k : ℝ) / (k + 1 : ℝ)) :=
      nat_div_two_le_rpow_div_succ hk
    have halpha_le : max (1 : ℝ) ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) /
          (((k : ℝ) * ((n : ℝ) / (n : ℝ))) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤
        2 * max (1 : ℝ) ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ)) := by
      rw [div_self hnpos.ne', mul_one]
      have hmax1 : (1 : ℝ) ≤ max (1 : ℝ) ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ)) :=
        le_max_left _ _
      refine max_le (by linarith) ?_
      have hdiv : (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ) ^ ((k : ℝ) / (k + 1 : ℝ)) ≤
          2 * ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ)) := by
        have hr : 2 * ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ)) =
            (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / ((k : ℝ) / 2) := by ring
        rw [hr]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hnpos.le _) (by positivity) hk_half
      exact hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    refine ⟨HighTape n k (n / n), inferInstance, indepNbrGreedyHigh (k := k) hn le_rfl,
      indepNbrGreedyHigh_alwaysValid hn le_rfl, ?_, ?_⟩
    · intro G
      have hexp := indep_nbr_greedy_expected_size_high hn hk le_rfl G
      have hfac := approx_factor_of_expected_size hn hk hn
        (Nat.cast_nonneg _) (by exact_mod_cast maxMatchingSize_le_n G) hexp
      dsimp only at hfac
      have hexp_nn : 0 ≤ (indepNbrGreedyHigh (k := k) hn le_rfl).expectedMatchingSize G := by
        rw [RandDemandAlg.expectedMatchingSize_eq]
        exact pmfExpect_nonneg _ fun _ ↦ Nat.cast_nonneg _
      have h96 : 48 * max (1 : ℝ) ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) /
            (((k : ℝ) * ((n : ℝ) / (n : ℝ))) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤
          96 * max (1 : ℝ) ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ)) := by linarith
      exact hfac.trans (mul_le_mul_of_nonneg_right h96 hexp_nn)
    · intro G
      have hprob := indep_nbr_greedy_prob_high hn hk le_rfl G
      dsimp only at hprob
      rw [RandDemandAlg.probMatchingGe_eq] at hprob ⊢
      refine hprob.trans (pmfProb_mono _ fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      set α := max (1 : ℝ) ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ))
      have hα_ge1 : 1 ≤ α := le_max_left _ _
      have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
      have hmin : (maxMatchingSize G : ℝ) / (2 * α) ≤
          min (maxMatchingSize G : ℝ)
            (((maxMatchingSize G : ℝ) * ((k : ℝ) * ((n : ℝ) / (n : ℝ)))) ^
              ((k : ℝ) / (k + 1 : ℝ))) := by
        rw [div_self hnpos.ne', mul_one]
        refine le_min (div_le_self (Nat.cast_nonneg _) (by linarith)) ?_
        set μ : ℝ := (maxMatchingSize G : ℝ)
        by_cases hμ0 : μ = 0
        · rw [hμ0, zero_div]; positivity
        have hμpos : 0 < μ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hμ0)
        have hμn : μ ≤ (n : ℝ) := by dsimp only [μ]; exact_mod_cast maxMatchingSize_le_n G
        rw [Real.mul_rpow hμpos.le hkpos.le, div_le_iff₀ (by positivity)]
        have hμsplit : μ = μ ^ ((k : ℝ) / (k + 1 : ℝ)) * μ ^ ((1 : ℝ) / (k + 1 : ℝ)) := by
          rw [← Real.rpow_add hμpos]
          have : (k : ℝ) / (k + 1 : ℝ) + (1 : ℝ) / (k + 1 : ℝ) = 1 := by field_simp
          rw [this, Real.rpow_one]
        have hμpow : μ ^ ((1 : ℝ) / (k + 1 : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
          Real.rpow_le_rpow hμpos.le hμn (by positivity)
        have hαk : (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) ≤ (k : ℝ) * α := by
          have h := (div_le_iff₀ hkpos).mp (le_max_right (1 : ℝ)
            ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) / (k : ℝ)))
          linarith
        calc
          μ = μ ^ ((k : ℝ) / (k + 1 : ℝ)) * μ ^ ((1 : ℝ) / (k + 1 : ℝ)) := hμsplit
          _ ≤ μ ^ ((k : ℝ) / (k + 1 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hμpow (by positivity)
          _ ≤ μ ^ ((k : ℝ) / (k + 1 : ℝ)) * ((k : ℝ) * α) :=
            mul_le_mul_of_nonneg_left hαk (by positivity)
          _ = μ ^ ((k : ℝ) / (k + 1 : ℝ)) * ((k : ℝ) / 2) * (2 * α) := by ring
          _ ≤ μ ^ ((k : ℝ) / (k + 1 : ℝ)) * (k : ℝ) ^ ((k : ℝ) / (k + 1 : ℝ)) * (2 * α) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_half (by positivity)) (by positivity)
      have hdiv_eq : (maxMatchingSize G : ℝ) / (256 * α) =
          (1 / 128 : ℝ) * ((maxMatchingSize G : ℝ) / (2 * α)) := by ring
      rw [hdiv_eq]
      exact (mul_le_mul_of_nonneg_left hmin (by norm_num)).trans hω

/-! ### Theorem `thm:const-approx` (`intro.tex:83`): Constant-approximation round complexity -/

/-- **Theorem `thm:const-approx` (Constant-approximation)** (`intro.tex:83`):
With `O(n)` demand queries per round:
1. (Lower bound) For every `c₀ ≥ 1` and constant approximation factor `ρ ≥ 1`, for all sufficiently
   large `n`, any randomised `k`-round algorithm using at most `c₀ n` queries per round with
   `1 ≤ k ≤ (1/4) log n / log log n` fails to achieve a `ρ`-approximation even with probability
   `1 / n` on some graph `G` with `μ(G) ≥ n / 10`.
2. (Upper bound) For every fixed `ε > 0` and `c > 0`, for all sufficiently large `n`, setting
   `k := ⌈2 log n / log log n⌉₊`, there is an always-valid randomised `k`-round `n`-query algorithm
   returning a `(2 + ε)`-approximate maximum matching with probability at least `1 - n ^ (-c)` on
   every graph `G`. -/
theorem thm_intro_const_approx :
    (∀ {c₀ ρ : ℝ}, 1 ≤ c₀ → 1 ≤ ρ →
      ∃ N₀ : ℕ, ∀ (n k q : ℕ), N₀ ≤ n → 1 ≤ k →
        (k : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) →
        (q : ℝ) ≤ c₀ * (n : ℝ) →
        ∀ {Ω : Type*} [Fintype Ω] (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))),
          ∃ G : BipartiteGraph n,
            (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) ∧
            alg.probMatchingGe G ((maxMatchingSize G : ℝ) / ρ) < (n : ℝ)⁻¹) ∧
    (∀ {ε c : ℝ}, 0 < ε → 0 < c →
      ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
        let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : RandDemandAlg n k n Ω (Finset (Fin n × Fin n))),
          alg.AlwaysValid ∧
          ∀ G : BipartiteGraph n,
            1 - (n : ℝ) ^ (-c) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / (2 + ε))) := by
  constructor
  · intro c₀ ρ hc₀ hρ
    obtain ⟨N₀, hN₀⟩ := cor_random_lb_consequences.{0, _}.2 (d := 1) zero_lt_one hc₀ hρ
    refine ⟨N₀, fun n k q hn hk hk_ub hq Ω _ alg ↦ ?_⟩
    obtain ⟨G, hμ, hlt⟩ := hN₀ n k q hn hk hk_ub hq alg
    refine ⟨G, hμ, ?_⟩
    simpa [Real.rpow_neg_one] using hlt
  · intro ε c hε hc
    obtain ⟨N₀, hN₀⟩ := indep_nbr_greedy_constant_approx hε hc
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    dsimp only
    set k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
    refine ⟨HighTape n k (n / n), inferInstance, indepNbrGreedyHigh (k := k) hn1 le_rfl,
      indepNbrGreedyHigh_alwaysValid hn1 le_rfl, fun G ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ n hnN hn1 G
    linarith

/-! ### Theorem `thm:intro-deterministic` (`intro.tex:103`): Deterministic algorithms -/

/-- **Theorem `thm:intro-deterministic` (Deterministic algorithms)** (`intro.tex:103`):
Let `q` be the number of demand queries allowed per round:
1. If `k q < n`, no always-valid deterministic `k`-round `q`-query algorithm guarantees any finite
   multiplicative approximation on every graph.
2. If `n ≥ 2`, `1 ≤ k`, `1 ≤ q ≤ n²`, and `k q ≥ n`, there is an always-valid deterministic
   `k`-round `q`-query algorithm achieving approximation factor
   `16384 max {1, n² D² / (k² q)}` where `D = depthParam n = ⌈log₂ n⌉₊ + 1 = O(log n)`.
3. Under the same parameters `n ≥ 2`, `1 ≤ k`, `1 ≤ q`, `k q ≥ n`, every always-valid deterministic
   `k`-round `q`-query algorithm has worst-case approximation factor at least
   `(1 / 1536) max {1, n² / (k² q log(2 + k q / n))}`. -/
theorem thm_intro_deterministic :
    (∀ {n k q : ℕ}, 1 ≤ n → k * q < n →
      ∀ (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q),
        (∀ G, IsMatching G (alg.eval G)) →
        ∃ G : BipartiteGraph n, maxMatchingSize G = 1 ∧ (alg.eval G).card = 0) ∧
    (∀ {n k q : ℕ}, 2 ≤ n → 1 ≤ k → 1 ≤ q → q ≤ n ^ 2 → n ≤ k * q →
      ∃ alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q,
        ∀ G : BipartiteGraph n,
          IsMatching G (alg.eval G) ∧
            (maxMatchingSize G : ℝ) ≤
              16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) *
                ((alg.eval G).card : ℝ)) ∧
    (∀ {n k q : ℕ}, 2 ≤ n → 1 ≤ k → 1 ≤ q → n ≤ k * q →
      ∀ (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q),
        (∀ G, IsMatching G (alg.eval G)) →
        ∃ G : BipartiteGraph n, 0 < maxMatchingSize G ∧
          (1 / 1536 : ℝ) *
              max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * Real.log (2 + (k * q : ℝ) / n))) *
            ((alg.eval G).card : ℝ) ≤ (maxMatchingSize G : ℝ)) := by
  refine ⟨fun hn hkq alg hvalid ↦ deterministic_tradeoff_infeasible hn hkq alg hvalid,
    fun hn hk hq1 hqn2 hkq ↦ deterministic_tradeoff_upper hn hk hq1 hqn2 hkq, ?_⟩
  intro n k q hn hk hq hkq alg hvalid
  obtain ⟨G, hpos, hlb⟩ := deterministic_tradeoff_lower hn hk hq hkq alg hvalid
  rw [lambdaParam_eq] at hlb
  exact ⟨G, hpos, hlb⟩

/-! ### Theorem `thm:intro-dor-query` (`intro.tex:133`): Demand-OR query upper bounds -/

/-- **Theorem `thm:intro-dor-query` (Demand-OR query upper bounds)** (`intro.tex:133`):
For `n ≥ 2`, `1 ≤ k`, and `δ ∈ [-1, 1]`:
1. (Expected size) Using `k` rounds and `Q ≤ 280 n^{1+δ} (log₂ n + 2)²` Demand-OR queries per round,
   there is an always-valid randomised algorithm with expected-size approximation factor at most
   `96 max {1, n^{(1 - k δ) / (k + 1)} / k}` on every graph `G`.
2. (Constant probability `2/3`, `δ ≥ 0`) Using `k` rounds and `Q ≤ 280 n^{1+δ} (log₂ n + 2)²`
   Demand-OR queries per round, there is an always-valid randomised algorithm achieving
   approximation factor `192 max {1, n^{(1 - k δ) / (k + 1)} / k}` with probability at least `2/3`
   on every graph `G`.
3. (Constant approximation whp) For every fixed `ε > 0` and `c > 0`, for all sufficiently large `n`,
   with `k = ⌈2 log n / log log n⌉₊` rounds and `Q ≤ 28 (c + 5) n (log₂ n + 2)³` Demand-OR queries
   per round, an always-valid randomised algorithm achieves a `(2 + ε)`-approximation with
   probability at least `1 - n ^ (-c)` on every graph `G`. -/
theorem thm_intro_dor_query :
    (∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → ∀ {δ : ℝ}, -1 ≤ δ → δ ≤ 1 →
      ∃ (Q : ℕ) (Ω : Type) (_ : Fintype Ω) (alg : RandDemandORAlg n k Q Ω (Finset (Fin n × Fin n))),
        (Q : ℝ) ≤ 280 * (n : ℝ) ^ (1 + δ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 ∧
        alg.AlwaysValid ∧
        ∀ G : BipartiteGraph n,
          (maxMatchingSize G : ℝ) ≤
            96 * max 1 ((n : ℝ) ^ ((1 - (k : ℝ) * δ) / (k + 1 : ℝ)) / (k : ℝ)) *
              alg.expectedMatchingSize G) ∧
    (∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      ∃ (Q : ℕ) (Ω : Type) (_ : Fintype Ω) (alg : RandDemandORAlg n k Q Ω (Finset (Fin n × Fin n))),
        (Q : ℝ) ≤ 280 * (n : ℝ) ^ (1 + δ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 ∧
        alg.AlwaysValid ∧
        ∀ G : BipartiteGraph n,
          (2 / 3 : ℝ) ≤ alg.probMatchingGe G
            ((maxMatchingSize G : ℝ) /
              (192 * max 1 ((n : ℝ) ^ ((1 - (k : ℝ) * δ) / (k + 1 : ℝ)) / (k : ℝ))))) ∧
    (∀ {ε c : ℝ}, 0 < ε → 0 < c →
      ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
        let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
        ∃ (Q : ℕ) (Ω : Type) (_ : Fintype Ω)
            (alg : RandDemandORAlg n k Q Ω (Finset (Fin n × Fin n))),
          (Q : ℝ) ≤ 28 * (c + 5) * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 3 ∧
          alg.AlwaysValid ∧
          ∀ G : BipartiteGraph n,
            1 - (n : ℝ) ^ (-c) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / (2 + ε))) := by
  have hfactor : ∀ {n k q : ℕ} {δ : ℝ}, 1 ≤ n → 1 ≤ k → (n : ℝ) ^ (1 + δ) ≤ (q : ℝ) →
      max (1 : ℝ) ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ)))) ≤
        2 * max (1 : ℝ) ((n : ℝ) ^ ((1 - (k : ℝ) * δ) / (k + 1 : ℝ)) / (k : ℝ)) := by
    intro n k q δ hn hk hq_ge
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hnpos _) hq_ge
    have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) ^ ((k : ℝ) / (k + 1 : ℝ)) :=
      nat_div_two_le_rpow_div_succ hk
    have hmax1 : (1 : ℝ) ≤ max (1 : ℝ) ((n : ℝ) ^ ((1 - (k : ℝ) * δ) / (k + 1 : ℝ)) / (k : ℝ)) :=
      le_max_left _ _
    refine max_le (by linarith) ?_
    have hden : (k : ℝ) / 2 * (n : ℝ) ^ ((1 + δ) * ((k : ℝ) / (k + 1 : ℝ))) ≤
        ((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ)) := by
      rw [Real.mul_rpow hkpos.le hqpos.le]
      have hqp : (n : ℝ) ^ ((1 + δ) * ((k : ℝ) / (k + 1 : ℝ))) ≤
          (q : ℝ) ^ ((k : ℝ) / (k + 1 : ℝ)) := by
        rw [Real.rpow_mul hnpos.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hnpos.le _) hq_ge (by positivity)
      exact mul_le_mul hk_half hqp (Real.rpow_nonneg hnpos.le _) (by positivity)
    have hdiv : (n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ))) ≤
        2 * ((n : ℝ) ^ ((1 - (k : ℝ) * δ) / (k + 1 : ℝ)) / (k : ℝ)) := by
      calc
        (n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ)))
            ≤ (n : ℝ) / ((k : ℝ) / 2 * (n : ℝ) ^ ((1 + δ) * ((k : ℝ) / (k + 1 : ℝ)))) :=
              div_le_div_of_nonneg_left hnpos.le (by positivity) hden
        _ = 2 * ((n : ℝ) ^ ((1 : ℝ) - (1 + δ) * ((k : ℝ) / (k + 1 : ℝ))) / (k : ℝ)) := by
              rw [Real.rpow_sub hnpos, Real.rpow_one]
              field_simp
        _ = 2 * ((n : ℝ) ^ ((1 - (k : ℝ) * δ) / (k + 1 : ℝ)) / (k : ℝ)) := by
              congr 3; field_simp; ring
    exact hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · intro n k hn hk δ hδ_lo hδ_hi
    have hn1 : 1 ≤ n := by omega
    obtain ⟨hq1, hqn2, hq_ge, hq_le⟩ := min_n2_ceil_rpow_bounds hn1 hδ_lo hδ_hi
    set q : ℕ := min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
    obtain ⟨Q, Ω, hfin, alg, hQ, hval, hexp⟩ := thm_demand_or_upper.1 hn hk hq1 hqn2
    have hQ2 : (Q : ℝ) ≤ 280 * (n : ℝ) ^ (1 + δ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := by
      have hsq_nn : 0 ≤ (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := sq_nonneg _
      have h140 := mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 140)
      have h1 := mul_le_mul_of_nonneg_right h140 hsq_nn
      linarith
    refine ⟨Q, Ω, hfin, alg, hQ2, hval, fun G ↦ ?_⟩
    have hf := hfactor hn1 hk hq_ge
    have he_nn : 0 ≤ alg.expectedMatchingSize G := by
      rw [RandDemandORAlg.expectedMatchingSize_eq]
      exact pmfExpect_nonneg _ fun _ ↦ Nat.cast_nonneg _
    exact (hexp G).trans (mul_le_mul_of_nonneg_right (by linarith) he_nn)
  · intro n k hn hk δ hδ0 hδ_hi
    have hn1 : 1 ≤ n := by omega
    obtain ⟨_, hqn2, hq_ge, hq_le⟩ := min_n2_ceil_rpow_bounds hn1 (by linarith) hδ_hi
    set q : ℕ := min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
    have hnq : n ≤ q := by
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      exact_mod_cast h1.trans hq_ge
    obtain ⟨Q, Ω, hfin, alg, hQ, hval, hprob⟩ := thm_demand_or_upper.2.1 hn hk hnq hqn2
    have hQ2 : (Q : ℝ) ≤ 280 * (n : ℝ) ^ (1 + δ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := by
      have hsq_nn : 0 ≤ (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := sq_nonneg _
      have h140 := mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 140)
      have h1 := mul_le_mul_of_nonneg_right h140 hsq_nn
      linarith
    refine ⟨Q, Ω, hfin, alg, hQ2, hval, fun G ↦ ?_⟩
    have hf := hfactor hn1 hk hq_ge
    have hpg := hprob G
    rw [RandDemandORAlg.probMatchingGe_eq] at hpg ⊢
    refine hpg.trans (pmfProb_mono _ fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hle : (maxMatchingSize G : ℝ) /
          (192 * max (1 : ℝ) ((n : ℝ) ^ ((1 - (k : ℝ) * δ) / (k + 1 : ℝ)) / (k : ℝ))) ≤
        (maxMatchingSize G : ℝ) /
          (96 * max (1 : ℝ) ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ))))) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      · have : (1 : ℝ) ≤ max 1 ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ)))) :=
          le_max_left _ _
        linarith
      · linarith
    exact hle.trans hω
  · intro ε c hε hc
    obtain ⟨N₀, hN₀⟩ := thm_demand_or_upper.2.2 hε hc
    refine ⟨N₀, fun n hn ↦ ?_⟩
    dsimp only
    obtain ⟨hQ, Ω, hfin, alg, hval, hprob⟩ := hN₀ n hn
    exact ⟨_, Ω, hfin, alg, hQ, hval, hprob⟩

/-! ### Corollary `cor:deterministic-randomised-separation` (`deterministic.tex:658`) -/

/-- Helper: deterministic round-complexity lower bound for `α`-approximate minimum vertex cover
(parallel to `deterministic_round_complexity_lower`), derived from
`deterministic_certificates_lower_vertexCover`. -/
theorem deterministic_round_complexity_lower_vertexCover {n k q : ℕ} {α : ℝ} (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hnq : n ≤ q) (hqn2 : q ≤ n ^ 2) (hα : 1 ≤ α)
    (alg : DetDemandAlg n (VertexCover (Fin n) (Fin n)) k q)
    (hvalid : ∀ G, IsVertexCover G (alg.eval G))
    (happrox : ∀ G, ((alg.eval G).size : ℝ) ≤ α * (minVertexCoverSize G : ℝ)) :
    (n : ℝ) / Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) ≤ (k : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  by_cases hkn : n < k
  · have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hlog1 : (1 : ℝ) ≤ Real.log (2 + (n : ℝ) ^ 2) := by
        have h6 : (6 : ℝ) ≤ 2 + (n : ℝ) ^ 2 := by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        have he6 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
        calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (2 + (n : ℝ) ^ 2) := Real.log_le_log (Real.exp_pos 1) (he6.trans h6)
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      have h1 : (1 : ℝ) ≤ 1536 * α * (q : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlog1 (by positivity : (0 : ℝ) ≤ 1536 * α * (q : ℝ))]
    calc
      (n : ℝ) / Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2))
          ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hsqrt_ge
      _ = (n : ℝ) := div_one _
      _ ≤ (k : ℝ) := by exact_mod_cast hkn.le
  · push Not at hkn
    have hkq : n ≤ k * q := hnq.trans (Nat.le_mul_of_pos_left q hk)
    obtain ⟨G, hlb⟩ := deterministic_certificates_lower_vertexCover hn hk (by omega) hkq alg hvalid
    have happ := happrox G
    have hlam_le : lambdaParam n k q ≤ Real.log (2 + (n : ℝ) ^ 2) := by
      rw [lambdaParam_eq]
      apply Real.log_le_log (by positivity)
      have hkq_le : ((k * q : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ 2 := by
        have h1 : k * q ≤ n * n ^ 2 := Nat.mul_le_mul hkn hqn2
        exact_mod_cast h1
      have hdiv : (k * q : ℝ) / n ≤ (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
        have : (k * q : ℝ) = ((k * q : ℕ) : ℝ) := by push_cast; rfl
        linarith
      linarith
    have hlam_pos : 0 < lambdaParam n k q := lambdaParam_pos (by omega)
    have hlog_pos : 0 < Real.log (2 + (n : ℝ) ^ 2) := lt_of_lt_of_le hlam_pos hlam_le
    -- Distinguish `minVertexCoverSize G = 0` vs `> 0`.
    by_cases hτ0 : minVertexCoverSize G = 0
    · -- If `minVertexCoverSize G = 0`, inspect `n² / (64 k q)` directly.
      by_cases hθ : 1 ≤ n ^ 2 / (64 * k * q)
      · obtain ⟨G_small, G_large, heq, hmu_large, T, hTcov, hTcard⟩ :=
          deterministic_completions hn hk (by omega) hkq hθ alg
        have hC_ge : n / 2 ≤ (alg.eval G_small).size := by
          rw [heq]
          have h1 := minVertexCoverSize_le_of_isVertexCover (hvalid G_large)
          rw [← maxMatchingSize_eq_minVertexCoverSize] at h1
          exact hmu_large.trans h1
        have htau_le_T : minVertexCoverSize G_small ≤ T.card := by
          simpa [VertexCover.size] using minVertexCoverSize_le_of_isVertexCover hTcov
        have hC_ge_r : (n : ℝ) / 3 ≤ ((alg.eval G_small).size : ℝ) := by
          have h1 : n ≤ 3 * (n / 2) := by omega
          have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
          have h3 : ((n / 2 : ℕ) : ℝ) ≤ ((alg.eval G_small).size : ℝ) := by exact_mod_cast hC_ge
          linarith
        have htau_r : (minVertexCoverSize G_small : ℝ) ≤
            512 * ((k : ℝ) ^ 2 * q / n) * lambdaParam n k q :=
          (Nat.cast_le.mpr htau_le_T).trans hTcard
        have happ_s := happrox G_small
        have hnsq : (n : ℝ) ^ 2 ≤ 1536 * α * (k : ℝ) ^ 2 * q * Real.log (2 + (n : ℝ) ^ 2) := by
          have h1 : (n : ℝ) / 3 ≤
              α * (512 * ((k : ℝ) ^ 2 * q / n) * Real.log (2 + (n : ℝ) ^ 2)) := by
            have h2 : (minVertexCoverSize G_small : ℝ) ≤
                512 * ((k : ℝ) ^ 2 * q / n) * Real.log (2 + (n : ℝ) ^ 2) :=
              htau_r.trans (mul_le_mul_of_nonneg_left hlam_le (by positivity))
            have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ α)
            linarith
          have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * (n : ℝ) by positivity)
          have hL : 3 * (n : ℝ) * ((n : ℝ) / 3) = (n : ℝ) ^ 2 := by ring
          have hR : 3 * (n : ℝ) * (α * (512 * ((k : ℝ) ^ 2 * q / n) *
              Real.log (2 + (n : ℝ) ^ 2))) =
              1536 * α * (k : ℝ) ^ 2 * q * Real.log (2 + (n : ℝ) ^ 2) := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp; ring
          linarith
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hsq : (n : ℝ) ^ 2 ≤ ((k : ℝ) *
            Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
        have hr_nn : 0 ≤ (k : ℝ) * Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) :=
          mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
        nlinarith
      · push Not at hθ
        have hlt_n2 : n ^ 2 < 64 * k * q := by
          by_contra hge; push Not at hge
          have hpos : 0 < 64 * k * q := Nat.mul_pos (Nat.mul_pos (by norm_num) hk) (by omega)
          have := Nat.div_pos hge hpos; omega
        have hlog1 : (1 : ℝ) ≤ Real.log (2 + (n : ℝ) ^ 2) := by
          have h6 : (6 : ℝ) ≤ 2 + (n : ℝ) ^ 2 := by
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith
          have he6 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
          calc
            (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (2 + (n : ℝ) ^ 2) := Real.log_le_log (Real.exp_pos 1) (he6.trans h6)
        have hnsq : (n : ℝ) ^ 2 ≤ 1536 * α * (k : ℝ) ^ 2 * q * Real.log (2 + (n : ℝ) ^ 2) := by
          have h1 : (n : ℝ) ^ 2 ≤ 64 * (k : ℝ) * q := by exact_mod_cast hlt_n2.le
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h2 : (k : ℝ) * q ≤ (k : ℝ) ^ 2 * q := by nlinarith
          have h3 : 64 * (k : ℝ) ^ 2 * q ≤ 1536 * α * (k : ℝ) ^ 2 * q := by nlinarith
          have h4 := mul_le_mul_of_nonneg_left hlog1
            (by positivity : 0 ≤ 1536 * α * (k : ℝ) ^ 2 * q)
          linarith
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hsq : (n : ℝ) ^ 2 ≤ ((k : ℝ) *
            Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
        have hr_nn : 0 ≤ (k : ℝ) * Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) :=
          mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
        nlinarith
    · have hτpos : (0 : ℝ) < (minVertexCoverSize G : ℝ) := by
        have : 0 < minVertexCoverSize G := Nat.pos_of_ne_zero hτ0
        exact_mod_cast this
      have hfac : (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) ≤ α := by
        have h1 : (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) *
            (minVertexCoverSize G : ℝ) ≤ α * (minVertexCoverSize G : ℝ) := by
          have hle := (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
            hτpos.le).trans hlb
          exact hle.trans happ
        exact le_of_mul_le_mul_right h1 hτpos
      have hnsq : (n : ℝ) ^ 2 ≤ 1536 * α * (k : ℝ) ^ 2 * q * Real.log (2 + (n : ℝ) ^ 2) := by
        have h1 : (n : ℝ) ^ 2 / (1536 * ((k : ℝ) ^ 2 * q * lambdaParam n k q)) ≤ α := by
          have heq : (n : ℝ) ^ 2 / (1536 * ((k : ℝ) ^ 2 * q * lambdaParam n k q)) =
              (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) := by ring
          rwa [heq]
        have h2 := (div_le_iff₀ (by positivity)).mp h1
        have h3 := mul_le_mul_of_nonneg_left hlam_le
          (by positivity : 0 ≤ 1536 * α * (k : ℝ) ^ 2 * q)
        linarith
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsq : (n : ℝ) ^ 2 ≤ ((k : ℝ) *
          Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      have hr_nn : 0 ≤ (k : ℝ) * Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) :=
        mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
      nlinarith

/-- **Corollary `cor:deterministic-randomised-separation` (Deterministic versus randomised rounds)**
(`deterministic.tex:658`):
With `Θ(n)` demand queries per round:
1. (Deterministic upper bound) For every `n ≥ 2` and `q = n`, there is a deterministic `k`-round
   `n`-query algorithm with `k ≤ D * (2 √2 √n + 2) = O(√n log n)` that simultaneously outputs a
   2-approximate maximum matching and a 2-approximate minimum vertex cover on every graph `G`.
2. (Deterministic lower bound) For `2 ≤ n ≤ q ≤ n²` and any constant `α ≥ 1`, every always-valid
   deterministic `k`-round `q`-query algorithm achieving an `α`-approximation for maximum matching
   (or for minimum vertex cover) requires `k ≥ n / √(1536 α q log(2 + n²))` rounds
   (i.e. `Ω(√n / √log n)` rounds when `q = Θ(n)`).
3. (Randomised upper bound) For every fixed `ε > 0` and `c > 0`, for all sufficiently large `n`,
   `k = ⌈2 log n / log log n⌉₊` rounds (matching) and `k + 1` rounds (vertex cover) with `n` demand
   queries per round suffice for a `(2 + ε)`-approximation with probability `≥ 1 - n ^ (-c)`.
4. (Randomised matching lower bound) For matching construction with `q ≤ c₀ n` queries per round,
   `Ω(log n / log log n)` rounds are necessary even at success probability `1 / n`. -/
theorem cor_deterministic_randomised_separation :
    (∀ {n : ℕ}, 2 ≤ n →
      ∃ (k : ℕ) (alg : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) k n),
        (k : ℝ) ≤ (depthParam n : ℝ) * (2 * Real.sqrt 2 * Real.sqrt (n : ℝ) + 2) ∧
        ∀ G : BipartiteGraph n,
          let res := alg.eval G
          IsMatching G res.1 ∧ maxMatchingSize G ≤ 2 * res.1.card ∧
          IsVertexCover G res.2 ∧ res.2.size ≤ 2 * minVertexCoverSize G) ∧
    (∀ {n k q : ℕ} {α : ℝ}, 2 ≤ n → 1 ≤ k → n ≤ q → q ≤ n ^ 2 → 1 ≤ α →
      (∀ (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q),
        (∀ G, IsMatching G (alg.eval G)) →
        (∀ G, (maxMatchingSize G : ℝ) ≤ α * ((alg.eval G).card : ℝ)) →
        (n : ℝ) / Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) ≤ (k : ℝ)) ∧
      (∀ (alg : DetDemandAlg n (VertexCover (Fin n) (Fin n)) k q),
        (∀ G, IsVertexCover G (alg.eval G)) →
        (∀ G, ((alg.eval G).size : ℝ) ≤ α * (minVertexCoverSize G : ℝ)) →
        (n : ℝ) / Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) ≤ (k : ℝ))) ∧
    (∀ {ε c : ℝ}, 0 < ε → 0 < c →
      ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
        let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
        (∃ (Ω : Type) (_ : Fintype Ω) (alg : RandDemandAlg n k n Ω (Finset (Fin n × Fin n))),
          alg.AlwaysValid ∧
          ∀ G : BipartiteGraph n,
            1 - (n : ℝ) ^ (-c) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / (2 + ε))) ∧
        (∃ (Ω : Type) (_ : Fintype Ω)
            (alg : RandDemandAlg n (k + 1) n Ω (VertexCover (Fin n) (Fin n))),
          (∀ G : BipartiteGraph n, ∀ ω : Ω, IsVertexCover G ((alg.alg ω).eval G)) ∧
          ∀ G : BipartiteGraph n,
            1 - (n : ℝ) ^ (-c) ≤
              pmfProb alg.dist
                {ω | (((alg.alg ω).eval G).size : ℝ) ≤
                  (2 + ε) * (minVertexCoverSize G : ℝ)})) ∧
    (∀ {c₀ ρ : ℝ}, 1 ≤ c₀ → 1 ≤ ρ →
      ∃ N₀ : ℕ, ∀ (n k q : ℕ), N₀ ≤ n → 1 ≤ k →
        (k : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) →
        (q : ℝ) ≤ c₀ * (n : ℝ) →
        ∀ {Ω : Type*} [Fintype Ω] (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))),
          ∃ G : BipartiteGraph n,
            (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) ∧
            alg.probMatchingGe G ((maxMatchingSize G : ℝ) / ρ) < (n : ℝ)⁻¹) := by
  refine ⟨?_, ?_, ?_, thm_intro_const_approx.1⟩
  · intro n hn
    obtain ⟨k, algOR, hk, halg⟩ := deterministic_round_complexity_upper hn le_rfl
    let toPair : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n) :=
      fun M ↦ (M, ⟨M.image Prod.fst, M.image Prod.snd⟩)
    refine ⟨k, (algOR.map toPair).toDemandAlg, ?_, fun G ↦ ?_⟩
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hdiv : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hnpos).ne', Real.mul_self_sqrt hnpos.le]
      have hrew : 2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (n : ℝ) =
          2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        rw [mul_div_assoc, hdiv]
      rwa [hrew] at hk
    · dsimp only
      rw [DetDemandORAlg.eval_toDemandAlg, DetDemandORAlg.eval_map]
      obtain ⟨hmax, hmu⟩ := halg G
      set M := algOR.eval G
      obtain ⟨hM, hmax_cov⟩ := isMaximalMatching_iff.mp hmax
      have hcov : IsVertexCover G ⟨M.image Prod.fst, M.image Prod.snd⟩ := by
        intro u v huv
        rcases hmax_cov u v huv with ⟨w, hw⟩ | ⟨w, hw⟩
        · exact Or.inl (Finset.mem_image.mpr ⟨(u, w), hw, rfl⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨(w, v), hw, rfl⟩)
      have hsize : (VertexCover.mk (M.image Prod.fst) (M.image Prod.snd)).size ≤
          2 * minVertexCoverSize G := by
        have h1 : (M.image Prod.fst).card ≤ M.card := Finset.card_image_le
        have h2 : (M.image Prod.snd).card ≤ M.card := Finset.card_image_le
        have h3 : M.card ≤ maxMatchingSize G := card_le_maxMatchingSize_of_isMatching hM
        rw [maxMatchingSize_eq_minVertexCoverSize] at h3
        change (M.image Prod.fst).card + (M.image Prod.snd).card ≤ 2 * minVertexCoverSize G
        omega
      exact ⟨hM, hmu, hcov, hsize⟩
  · intro n k q α hn hk hnq hqn2 hα
    exact ⟨fun alg hval happ ↦ deterministic_round_complexity_lower hn hk hnq hqn2 hα alg hval happ,
      fun alg hval happ ↦
        deterministic_round_complexity_lower_vertexCover hn hk hnq hqn2 hα alg hval happ⟩
  · intro ε c hε hc
    obtain ⟨N₁, hN₁⟩ := thm_intro_const_approx.{0}.2 hε hc
    obtain ⟨N₂, hN₂⟩ := rand_vertex_cover_approx hε hc
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    exact ⟨hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)⟩

/-! ### Intended-domain non-vacuity checks -/

private example :
    ∃ (G : BipartiteGraph 2) (alg : DetDemandAlg 2 (Finset (Fin 2 × Fin 2)) 1 2),
      IsMatching G (alg.eval G) ∧ maxMatchingSize G = 1 ∧ (alg.eval G).card = 1 := by
  let G : BipartiteGraph 2 := singleEdgeGraph 2 0 0
  let alg : DetDemandAlg 2 (Finset (Fin 2 × Fin 2)) 1 2 :=
    (DetDemandAlg.done {(0, 0)}).padRounds 1
  have heval : alg.eval G = {(0, 0)} := by
    dsimp only [alg]; rw [DetDemandAlg.eval_padRounds, DetDemandAlg.eval_done]
  refine ⟨G, alg, ?_, maxMatchingSize_singleEdgeGraph 0 0, by rw [heval]; simp⟩
  rw [heval]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have : e = (0, 0) := Finset.mem_singleton.mp he
    subst this; simp [G]
  · intro u v₁ v₂ h1 h2
    have hv1 : v₁ = 0 := congrArg Prod.snd (Finset.mem_singleton.mp h1)
    have hv2 : v₂ = 0 := congrArg Prod.snd (Finset.mem_singleton.mp h2)
    rw [hv1, hv2]
  · intro u₁ u₂ v h1 h2
    have hu1 : u₁ = 0 := congrArg Prod.fst (Finset.mem_singleton.mp h1)
    have hu2 : u₂ = 0 := congrArg Prod.fst (Finset.mem_singleton.mp h2)
    rw [hu1, hu2]

private example :
    ∃ (alg : DetDemandAlg 2 (Finset (Fin 2 × Fin 2)) 1 2),
      ∀ G : BipartiteGraph 2,
        IsMatching G (alg.eval G) ∧
          (maxMatchingSize G : ℝ) ≤
            16384 * max (1 : ℝ) ((2 : ℝ) ^ 2 * (depthParam 2 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 * 2)) *
              ((alg.eval G).card : ℝ) := by
  simpa using thm_intro_deterministic.2.1 (n := 2) (k := 1) (q := 2) (by omega) le_rfl (by omega)
    (by norm_num) (by omega)

end Papers.arxiv_2610_18777
