module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Gałązka and Hanna Wdowicka, "Total Path
   Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations",
   arXiv:2610.00614 (v1), https://arxiv.org/abs/2610.00614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00614.BinarySearchTree
public import Papers.arxiv_2610_00614.Expectation
public import Papers.arxiv_2610_00614.LimitTheorem

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.GeneratingFunction

/-!
# Exact Second-Order Analysis for Young-Age Preference and BST Comparison

This module formalizes the exact second-order fluctuation analysis for the young-age preferential
recursive tree ($\alpha = 1$, with deterministic linear weights $w_i = i$ and Bernoulli parameters
$p_j = 2 / (j + 1)$) and its local-versus-global comparison with uniform random binary search trees
from Section 8 and Section 8.1 of Gałązka and Wdowicka, *Total Path Length in Power-Weight Recursive
Trees: Martingale Limits and Global Fluctuations* (`arXiv:2610.00614v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2610.00614».integral_zpow_youngAge_vertexDepth`,
  `Papers.«arxiv-2610.00614».integral_youngAge_vertexDepth`,
  `Papers.«arxiv-2610.00614».variance_youngAge_vertexDepth`,
  `Papers.«arxiv-2610.00614».tendsto_variance_youngAge_vertexDepth_sub`:
  exact probability-generating function, mean $2 (H_n - 1)$, variance $2 (H_n + 1) - 4 H_n^{(2)}$,
  and asymptotic constant term of the insertion depth $D_n$ at $\alpha = 1$.
* `Papers.«arxiv-2610.00614».youngAge_innovationVar_succ`,
  `Papers.«arxiv-2610.00614».youngAge_innovationVar_eq`,
  `Papers.«arxiv-2610.00614».youngAge_innovationVar_three`,
  `Papers.«arxiv-2610.00614».youngAge_innovationVar_sub_eq`,
  `Papers.«arxiv-2610.00614».youngAge_innovationVar_sub_isBigO`,
  `Papers.«arxiv-2610.00614».tendsto_youngAge_innovationVar_sub`:
  specialized innovation-variance recurrence, exact rational-harmonic closed form for $v_n$,
  first nontrivial value $v_3 = 2 / 9$, exact remainder identity, $O((\log n) / n)$ error bound,
  and asymptotic expansion $v_n = 2 H_n - 6 + o(1)$.
* `Papers.«arxiv-2610.00614».youngAge_totalPathLength_sub_integral_eq_sum`,
  `Papers.«arxiv-2610.00614».variance_youngAge_totalPathLength_eq`,
  `Papers.«arxiv-2610.00614».variance_youngAge_totalPathLength_closed_sum`:
  exact centered path-length innovation representation and exact finite-$n$ path-length variance
  sum at $\alpha = 1$.
* `Papers.«arxiv-2610.00614».youngAge_sum_attachmentProb_sq_mul_innovationVar`,
  `Papers.«arxiv-2610.00614».hasSum_youngAge_attachmentProb_sq_mul_innovationVar`,
  `Papers.«arxiv-2610.00614».powerAsymptoticVarCoeff_one`,
  `Papers.«arxiv-2610.00614».powerAsymptoticVarCoeff_one_pos`,
  `Papers.«arxiv-2610.00614».youngAge_asymptoticVarCoeff_bounds`,
  `Papers.«arxiv-2610.00614».variance_youngAge_limitRandomVar`,
  `Papers.«arxiv-2610.00614».tendsto_variance_youngAge_totalPathLength_div_sq`,
  `Papers.«arxiv-2610.00614».variance_youngAge_totalPathLength_isEquivalent`:
  evaluation of the limiting variance constant $\sigma_1^2 = 8 - 2 \pi^2 / 3$, strict positivity
  and ten-digit enclosure $1.4202637326 < \sigma_1^2 < 1.4202637327$, variance of the martingale
  limit $Z_1$, and asymptotic equivalence $\mathrm{Var}(T_n) \sim (8 - 2 \pi^2 / 3) n^2$.
* `Papers.«arxiv-2610.00614».map_youngAge_vertexDepth_eq_bstLastInsertionDepth`,
  `Papers.«arxiv-2610.00614».integral_youngAge_vertexDepth_eq_bstLastInsertionDepth`,
  `Papers.«arxiv-2610.00614».variance_youngAge_vertexDepth_eq_bstLastInsertionDepth`,
  `Papers.«arxiv-2610.00614».integral_youngAge_totalPathLength_eq_bst`,
  `Papers.«arxiv-2610.00614».tendsto_variance_youngAge_sub_bst_div_sq`,
  `Papers.«arxiv-2610.00614».variance_youngAge_sub_bst_isEquivalent`:
  exact equality of insertion-depth marginal distributions and expected total path lengths between
  the young-age tree and a uniform random binary search tree, together with the quadratic global
  variance separation $(\mathrm{Var}(T_n) - \mathrm{Var}(P_n^{\mathrm{BST}})) / n^2 \to 1$.

## Source correspondence

* Section 8 (`sec:youngage`, `eq:young-depth-var`):
  `integral_zpow_youngAge_vertexDepth`, `integral_youngAge_vertexDepth`,
  `variance_youngAge_vertexDepth`, `tendsto_variance_youngAge_vertexDepth_sub`,
  `map_youngAge_vertexDepth_eq_bstLastInsertionDepth`.
* Section 8, Proposition 8.1 (`prop:young-v`, `eq:young-v`):
  `youngAge_innovationVar_succ`, `youngAge_innovationVar_eq`, `youngAge_innovationVar_three`,
  `youngAge_innovationVar_sub_eq`, `youngAge_innovationVar_sub_isBigO`,
  `tendsto_youngAge_innovationVar_sub`.
* Section 8, Theorem 8.2 (`thm:young-var`, `eq:young-var-exact`, `eq:young-var-asym`):
  `youngAge_totalPathLength_sub_integral_eq_sum`, `variance_youngAge_totalPathLength_eq`,
  `variance_youngAge_totalPathLength_closed_sum`,
  `youngAge_sum_attachmentProb_sq_mul_innovationVar`,
  `hasSum_youngAge_attachmentProb_sq_mul_innovationVar`, `powerAsymptoticVarCoeff_one`,
  `powerAsymptoticVarCoeff_one_pos`, `youngAge_asymptoticVarCoeff_bounds`,
  `variance_youngAge_limitRandomVar`, `tendsto_variance_youngAge_totalPathLength_div_sq`,
  `variance_youngAge_totalPathLength_isEquivalent`.
* Section 8.1, Corollary 8.3 (`cor:bst`, `eq:bst-mean`, `eq:bst-var`):
  `map_youngAge_vertexDepth_eq_bstLastInsertionDepth`,
  `integral_youngAge_vertexDepth_eq_bstLastInsertionDepth`,
  `variance_youngAge_vertexDepth_eq_bstLastInsertionDepth`,
  `integral_youngAge_totalPathLength_eq_bst`,
  `tendsto_variance_youngAge_sub_bst_div_sq`,
  `variance_youngAge_sub_bst_isEquivalent`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2610_00614

/-! ### Harmonic and Summation Helpers -/

private theorem sum_Icc_two_eq_sum_range_youngAge {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 2 m, f j = ∑ k ∈ Finset.range (m - 1), f (k + 2) := by
  rcases lt_or_ge m 1 with hm | hm
  · interval_cases m; simp
  · have h : Finset.Icc 2 m = Finset.Ico 2 (m + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [h, Finset.sum_Ico_eq_sum_range, show m + 1 - 2 = m - 1 by omega]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]

private theorem tendsto_log_div_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) Filter.atTop (nhds 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop

private theorem tendsto_harmonic_div_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) - Real.log n) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    Real.tendsto_harmonic_sub_log.div_atTop tendsto_natCast_atTop_atTop
  have hsum := hsub.add tendsto_log_div_natCast_atTop
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]; ring

/-! ### Young-Age Insertion-Depth Law Moments -/

/-- Exact probability-generating function
$\mathbb{E}[z^{D_n}] = \prod_{j=1}^{n-1} (1 - \frac{2}{j + 1} + \frac{2}{j + 1} z)$ of the
insertion depth in the young-age preferential tree ($\alpha = 1$) for every $n \ge 1$. -/
theorem integral_zpow_youngAge_vertexDepth {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    (∫ ω, z ^ vertexDepth n ω ∂powerTreeMeasure 1) =
      ∏ j ∈ Finset.Icc 1 (n - 1), (1 - 2 / (j + 1 : ℝ) + (2 / (j + 1 : ℝ)) * z) := by
  rw [powerTreeMeasure_def, integral_zpow_vertexDepth (powerWeight_pos 1) hn z]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [← powerAttachmentProb_def, powerAttachmentProb_one (Finset.mem_Icc.mp hj).1]

/-- Exact expected insertion depth $\mathbb{E}[D_n] = 2 (H_n - 1)$ in the young-age preferential
tree ($\alpha = 1$) for every $n \ge 1$. -/
theorem integral_youngAge_vertexDepth {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, (vertexDepth n ω : ℝ) ∂powerTreeMeasure 1) = 2 * ((harmonic n : ℝ) - 1) := by
  rw [powerTreeMeasure_def]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [integral_vertexDepth_eq (powerWeight_pos 1) le_rfl]
    simp
  | succ m hm ih =>
    rw [integral_vertexDepth_eq (powerWeight_pos 1) (by omega : 1 ≤ m + 1)]
    rw [integral_vertexDepth_eq (powerWeight_pos 1) hm] at ih
    simp only [Nat.add_sub_cancel]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ← powerAttachmentProb_def, powerAttachmentProb_one hm,
      ih, harmonic_succ m, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1_ne]; ring

/-- Exact insertion-depth variance $\mathrm{Var}(D_n) = 2 (H_n + 1) - 4 H_n^{(2)}$ in the
young-age preferential tree ($\alpha = 1$) for every $n \ge 1$. -/
theorem variance_youngAge_vertexDepth {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.variance (fun ω ↦ (vertexDepth n ω : ℝ)) (powerTreeMeasure 1) =
      2 * ((harmonic n : ℝ) + 1) - 4 * secondHarmonic n := by
  rw [powerTreeMeasure_def]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [variance_vertexDepth_eq (powerWeight_pos 1) le_rfl]
    have hs1 : secondHarmonic 1 = 1 := by
      simpa [secondHarmonic_zero] using secondHarmonic_succ 0
    simp [hs1]; ring
  | succ m hm ih =>
    rw [variance_vertexDepth_eq (powerWeight_pos 1) (by omega : 1 ≤ m + 1)]
    rw [variance_vertexDepth_eq (powerWeight_pos 1) hm] at ih
    simp only [Nat.add_sub_cancel]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ← powerAttachmentProb_def, powerAttachmentProb_one hm,
      ih, harmonic_succ m, secondHarmonic_succ m, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1_ne]; ring

/-- Asymptotic expansion $\mathrm{Var}(D_n) - (2 H_n + 2 - 2 \pi^2 / 3) \to 0$ for the young-age
insertion-depth variance as $n \to \infty$. -/
theorem tendsto_variance_youngAge_vertexDepth_sub :
    Filter.Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.variance (fun ω ↦ (vertexDepth n ω : ℝ)) (powerTreeMeasure 1) -
          (2 * (harmonic n : ℝ) + 2 - 2 * Real.pi ^ 2 / 3))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ 2 * Real.pi ^ 2 / 3 - 4 * secondHarmonic n) Filter.atTop (nhds 0) := by
    have h4 := tendsto_secondHarmonic.const_mul 4
    have hsub := (tendsto_const_nhds (x := 2 * Real.pi ^ 2 / 3)).sub h4
    have hval : 2 * Real.pi ^ 2 / 3 - 4 * (Real.pi ^ 2 / 6) = 0 := by ring
    rwa [hval] at hsub
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [variance_youngAge_vertexDepth hn]; ring

/-! ### Exact Young-Age Innovation Variance and Asymptotics -/

/-- Specialized first-order recurrence
$v_{n+1} = (1 - \frac{4}{(n + 1)^2}) v_n + \frac{2 (n - 1)}{(n + 1)^2}$ for the young-age
innovation variances ($\alpha = 1$) when $n \ge 2$. -/
theorem youngAge_innovationVar_succ {n : ℕ} (hn : 2 ≤ n) :
    innovationVar (powerWeight 1) (powerWeight_pos 1) (n + 1) =
      (1 - 4 / (n + 1 : ℝ) ^ 2) * innovationVar (powerWeight 1) (powerWeight_pos 1) n +
        2 * ((n : ℝ) - 1) / (n + 1 : ℝ) ^ 2 := by
  rw [innovationVar_succ (powerWeight_pos 1) hn, ← powerAttachmentProb_def,
    powerAttachmentProb_one (by omega : 1 ≤ n)]
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1_ne]; ring

/-- Exact closed form
$v_n = \frac{2 (n + 1) (n + 2)}{n (n - 1)} (H_n - 3 + \frac{6}{n + 2})$ for the young-age
innovation variance ($\alpha = 1$) for every $n \ge 2$. -/
theorem youngAge_innovationVar_eq {n : ℕ} (hn : 2 ≤ n) :
    innovationVar (powerWeight 1) (powerWeight_pos 1) n =
      (2 * (n + 1 : ℝ) * (n + 2 : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) *
        ((harmonic n : ℝ) - 3 + 6 / (n + 2 : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [innovationVar_two]
    norm_num [harmonic_succ, harmonic_zero]
  | succ m hm ih =>
    rw [youngAge_innovationVar_succ hm, ih, harmonic_succ m, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hm1_sub_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm1_add_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2_add_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3_add_ne : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
    push_cast
    field_simp [hm_ne, hm1_sub_ne, hm1_add_ne, hm2_add_ne, hm3_add_ne]
    ring

/-- First nontrivial young-age innovation variance $v_3 = 2 / 9$. -/
theorem youngAge_innovationVar_three :
    innovationVar (powerWeight 1) (powerWeight_pos 1) 3 = 2 / 9 := by
  rw [youngAge_innovationVar_eq (by decide : 2 ≤ 3)]
  norm_num [harmonic_succ, harmonic_zero]

/-- Exact finite-$n$ remainder identity
$v_n - (2 H_n - 6) = \frac{8 n + 4}{n - 1} \frac{H_n}{n} - \frac{12}{n - 1}$ for the young-age
innovation variance when $n \ge 2$. -/
theorem youngAge_innovationVar_sub_eq {n : ℕ} (hn : 2 ≤ n) :
    innovationVar (powerWeight 1) (powerWeight_pos 1) n - (2 * (harmonic n : ℝ) - 6) =
      ((8 * (n : ℝ) + 4) / ((n : ℝ) - 1)) * ((harmonic n : ℝ) / (n : ℝ)) -
        12 / ((n : ℝ) - 1) := by
  rw [youngAge_innovationVar_eq hn]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn_ne, hn1_ne, hn2_ne]; ring

/-- Quantitative asymptotic rate $v_n - (2 H_n - 6) = O((\log n) / n)$ for the young-age innovation
variance as $n \to \infty$. -/
theorem youngAge_innovationVar_sub_isBigO :
    (fun n : ℕ ↦
      innovationVar (powerWeight 1) (powerWeight_pos 1) n - (2 * (harmonic n : ℝ) - 6))
        =O[Filter.atTop] (fun n : ℕ ↦ Real.log n / (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Asymptotics.IsBigO.of_bound (20 * (1 / Real.log 2 + 1) + 24 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn2
  have hone_le_log : 1 ≤ (1 / Real.log 2) * Real.log n := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog_ge
  have hH_nn : 0 ≤ (harmonic n : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ harmonic n by rw [harmonic_eq_sum_Icc]; positivity)
  have hcoeff_ub : (8 * (n : ℝ) + 4) / ((n : ℝ) - 1) ≤ 20 := by
    rw [div_le_iff₀ hn1_pos]; linarith
  have hharm_ub : (harmonic n : ℝ) / (n : ℝ) ≤
      (1 / Real.log 2 + 1) * (Real.log n / (n : ℝ)) := by
    calc
      (harmonic n : ℝ) / (n : ℝ) ≤ (1 + Real.log n) / (n : ℝ) :=
        div_le_div_of_nonneg_right (harmonic_le_one_add_log n) hn_pos.le
      _ ≤ ((1 / Real.log 2) * Real.log n + Real.log n) / (n : ℝ) := by gcongr
      _ = (1 / Real.log 2 + 1) * (Real.log n / (n : ℝ)) := by ring
  have hinv_ub : 12 / ((n : ℝ) - 1) ≤ (24 / Real.log 2) * (Real.log n / (n : ℝ)) := by
    calc
      12 / ((n : ℝ) - 1) ≤ 24 / (n : ℝ) := by
        rw [div_le_div_iff₀ hn1_pos hn_pos]; linarith
      _ = 24 * (1 / (n : ℝ)) := by ring
      _ ≤ 24 * (((1 / Real.log 2) * Real.log n) / (n : ℝ)) := by gcongr
      _ = (24 / Real.log 2) * (Real.log n / (n : ℝ)) := by ring
  rw [youngAge_innovationVar_sub_eq hn, Real.norm_eq_abs,
    Real.norm_of_nonneg (div_nonneg (by linarith) hn_pos.le)]
  have htri := abs_sub (((8 * (n : ℝ) + 4) / ((n : ℝ) - 1)) * ((harmonic n : ℝ) / (n : ℝ)))
    (12 / ((n : ℝ) - 1))
  have ha1 : |((8 * (n : ℝ) + 4) / ((n : ℝ) - 1)) * ((harmonic n : ℝ) / (n : ℝ))| ≤
      20 * ((1 / Real.log 2 + 1) * (Real.log n / (n : ℝ))) := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) hn1_pos.le)
      (div_nonneg hH_nn hn_pos.le))]
    exact mul_le_mul hcoeff_ub hharm_ub (div_nonneg hH_nn hn_pos.le) (by norm_num)
  have ha2 : |12 / ((n : ℝ) - 1)| ≤ (24 / Real.log 2) * (Real.log n / (n : ℝ)) := by
    rw [abs_of_nonneg (div_nonneg (by norm_num) hn1_pos.le)]; exact hinv_ub
  linarith

/-- Asymptotic expansion $v_n = 2 H_n - 6 + o(1)$ for the young-age innovation variance
($\alpha = 1$) as $n \to \infty$. -/
theorem tendsto_youngAge_innovationVar_sub :
    Filter.Tendsto
      (fun n : ℕ ↦
        innovationVar (powerWeight 1) (powerWeight_pos 1) n - (2 * (harmonic n : ℝ) - 6))
      Filter.atTop (nhds 0) := by
  have hsub1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) Filter.atTop (nhds 0) := by
    refine (tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_natCast_atTop_atTop)).congr fun n ↦
        ?_
    simp [sub_eq_add_neg]
  have hcoeff : Filter.Tendsto (fun n : ℕ ↦ (8 * (n : ℝ) + 4) / ((n : ℝ) - 1))
      Filter.atTop (nhds 8) := by
    have h8 : Filter.Tendsto (fun n : ℕ ↦ (8 : ℝ) + 12 * ((n : ℝ) - 1)⁻¹)
        Filter.atTop (nhds 8) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := (8 : ℝ))).add (hsub1.const_mul 12)
    refine h8.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn1_ne]; ring
  have h12 : Filter.Tendsto (fun n : ℕ ↦ 12 / ((n : ℝ) - 1)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using hsub1.const_mul 12
  have hcomb := (hcoeff.mul tendsto_harmonic_div_natCast_atTop).sub h12
  rw [mul_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (youngAge_innovationVar_sub_eq hn).symm

/-! ### Young-Age Total Path-Length Variance and Limiting Constant -/

/-- Exact innovation representation
$T_n - \mathbb{E}[T_n] = \sum_{j=2}^n \frac{2 n - j + 1}{j + 1} \xi_j$ of the centered total path
length in the young-age preferential tree ($\alpha = 1$) for every $n \ge 1$. -/
theorem youngAge_totalPathLength_sub_integral_eq_sum {n : ℕ} (hn : 1 ≤ n)
    (ω : TreeSampleSpace) :
    totalPathLength n ω - (∫ ω', totalPathLength n ω' ∂powerTreeMeasure 1) =
      ∑ j ∈ Finset.Icc 2 n,
        ((2 * (n : ℝ) - (j : ℝ) + 1) / ((j : ℝ) + 1)) *
          innovation (powerWeight 1) (powerWeight_pos 1) j ω := by
  rw [powerTreeMeasure_def, totalPathLength_sub_integral_eq_sum (powerWeight_pos 1) hn ω]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
  rw [← powerAttachmentProb_def, powerAttachmentProb_one (by omega : 1 ≤ j), Nat.cast_sub hjn]
  have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj1_ne]; ring

/-- Exact total-path-length variance formula
$\mathrm{Var}(T_n) = \sum_{j=2}^n \left(\frac{2 n - j + 1}{j + 1}\right)^2 v_j$ for the young-age
preferential tree ($\alpha = 1$) and every $n \ge 1$. -/
theorem variance_youngAge_totalPathLength_eq {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 1) =
      ∑ j ∈ Finset.Icc 2 n,
        ((2 * (n : ℝ) - (j : ℝ) + 1) / ((j : ℝ) + 1)) ^ 2 *
          innovationVar (powerWeight 1) (powerWeight_pos 1) j := by
  rw [powerTreeMeasure_def, variance_totalPathLength_eq_sum (powerWeight_pos 1) hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
  rw [← powerAttachmentProb_def, powerAttachmentProb_one (by omega : 1 ≤ j), Nat.cast_sub hjn]
  have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  congr 1; congr 1
  field_simp [hj1_ne]; ring

/-- Exact closed-sum formula for the young-age total-path-length variance obtained by substituting
the rational-harmonic expression for $v_j$ into `variance_youngAge_totalPathLength_eq`. -/
theorem variance_youngAge_totalPathLength_closed_sum {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 1) =
      ∑ j ∈ Finset.Icc 2 n,
        ((2 * (n : ℝ) - (j : ℝ) + 1) / ((j : ℝ) + 1)) ^ 2 *
          ((2 * (j + 1 : ℝ) * (j + 2 : ℝ) / ((j : ℝ) * (j - 1 : ℝ))) *
            ((harmonic j : ℝ) - 3 + 6 / (j + 2 : ℝ))) := by
  rw [variance_youngAge_totalPathLength_eq hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [youngAge_innovationVar_eq (Finset.mem_Icc.mp hj).1]

/-- Finite-$n$ partial-sum identity
$\sum_{j=2}^{n-1} p_j^2 v_j = 2 (H_n + 1) - 4 H_n^{(2)} - v_n$ for the young-age weighted
innovation-variance series when $n \ge 2$. -/
theorem youngAge_sum_attachmentProb_sq_mul_innovationVar {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 2 (n - 1),
        (powerAttachmentProb 1 j) ^ 2 * innovationVar (powerWeight 1) (powerWeight_pos 1) j =
      2 * ((harmonic n : ℝ) + 1) - 4 * secondHarmonic n -
        innovationVar (powerWeight 1) (powerWeight_pos 1) n := by
  have hv := innovationVar_eq_variance_vertexDepth_sub (powerWeight_pos 1) hn
  have hVD := variance_youngAge_vertexDepth (by omega : 1 ≤ n)
  rw [powerTreeMeasure_def] at hVD
  have hsum : ∑ j ∈ Finset.Icc 2 (n - 1),
        (powerAttachmentProb 1 j) ^ 2 * innovationVar (powerWeight 1) (powerWeight_pos 1) j =
      ∑ j ∈ Finset.Icc 2 (n - 1),
        (attachmentProb (powerWeight 1) j) ^ 2 *
          innovationVar (powerWeight 1) (powerWeight_pos 1) j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [powerAttachmentProb_def]
  linarith

/-- Exact summation $\sum_{k=0}^\infty p_{k+2}^2 v_{k+2} = 8 - 2 \pi^2 / 3$ of the young-age
weighted innovation-variance series. -/
theorem hasSum_youngAge_attachmentProb_sq_mul_innovationVar :
    HasSum
      (fun k : ℕ ↦
        (powerAttachmentProb 1 (k + 2)) ^ 2 *
          innovationVar (powerWeight 1) (powerWeight_pos 1) (k + 2))
      (8 - 2 * Real.pi ^ 2 / 3) := by
  have hp_big : (fun n : ℕ ↦ attachmentProb (powerWeight 1) n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    simpa only [powerAttachmentProb_def] using powerAttachmentProb_isBigO_inv 1
  have hsum : Summable (fun k : ℕ ↦
      (powerAttachmentProb 1 (k + 2)) ^ 2 *
        innovationVar (powerWeight 1) (powerWeight_pos 1) (k + 2)) := by
    simpa only [powerAttachmentProb_def] using
      summable_attachmentProb_sq_mul_innovationVar (powerWeight_pos 1) hp_big
  have hshift : Filter.Tendsto (fun n : ℕ ↦ n - 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun n hn ↦ by omega⟩
  have hpart_tsum : Filter.Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 2 (n - 1),
        (powerAttachmentProb 1 j) ^ 2 * innovationVar (powerWeight 1) (powerWeight_pos 1) j)
      Filter.atTop
      (nhds (∑' k : ℕ, (powerAttachmentProb 1 (k + 2)) ^ 2 *
        innovationVar (powerWeight 1) (powerWeight_pos 1) (k + 2))) := by
    refine (hsum.hasSum.tendsto_sum_nat.comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Function.comp_apply, sum_Icc_two_eq_sum_range_youngAge (n - 1)]
    rw [show n - 1 - 1 = n - 2 by omega]
  have hpart_val : Filter.Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 2 (n - 1),
        (powerAttachmentProb 1 j) ^ 2 * innovationVar (powerWeight 1) (powerWeight_pos 1) j)
      Filter.atTop (nhds (8 - 2 * Real.pi ^ 2 / 3)) := by
    have hbase : Filter.Tendsto
        (fun n : ℕ ↦ (8 - 4 * secondHarmonic n) -
          (innovationVar (powerWeight 1) (powerWeight_pos 1) n - (2 * (harmonic n : ℝ) - 6)))
        Filter.atTop (nhds (8 - 2 * Real.pi ^ 2 / 3)) := by
      have h1 := (tendsto_const_nhds (x := (8 : ℝ))).sub (tendsto_secondHarmonic.const_mul 4)
      have h2 := h1.sub tendsto_youngAge_innovationVar_sub
      have hval : 8 - 4 * (Real.pi ^ 2 / 6) - 0 = 8 - 2 * Real.pi ^ 2 / 3 := by ring
      rwa [hval] at h2
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [youngAge_sum_attachmentProb_sq_mul_innovationVar hn]; ring
  have heq := tendsto_nhds_unique hpart_tsum hpart_val
  exact heq ▸ hsum.hasSum

/-- Explicit limiting variance constant $\sigma_1^2 = 8 - 2 \pi^2 / 3$ for the young-age
preferential tree ($\alpha = 1$). -/
theorem powerAsymptoticVarCoeff_one :
    powerAsymptoticVarCoeff 1 = 8 - 2 * Real.pi ^ 2 / 3 := by
  rw [powerAsymptoticVarCoeff_eq_tsum 1,
    hasSum_youngAge_attachmentProb_sq_mul_innovationVar.tsum_eq]

/-- Strict positivity $8 - 2 \pi^2 / 3 > 0$ of the young-age limiting variance constant. -/
theorem powerAsymptoticVarCoeff_one_pos : 0 < 8 - 2 * Real.pi ^ 2 / 3 := by
  rw [← powerAsymptoticVarCoeff_one]
  exact powerAsymptoticVarCoeff_pos 1

/-- Ten-decimal-place numerical enclosure
$1.4202637326 < 8 - 2 \pi^2 / 3 < 1.4202637327$ of the young-age limiting variance constant. -/
theorem youngAge_asymptoticVarCoeff_bounds :
    1.4202637326 < 8 - 2 * Real.pi ^ 2 / 3 ∧ 8 - 2 * Real.pi ^ 2 / 3 < 1.4202637327 := by
  have hlo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hhi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact variance $\mathrm{Var}(Z_1) = 8 - 2 \pi^2 / 3$ of the young-age rescaled path-length
martingale limit random variable. -/
theorem variance_youngAge_limitRandomVar :
    ProbabilityTheory.variance (powerLimitRandomVar 1) (powerTreeMeasure 1) =
      8 - 2 * Real.pi ^ 2 / 3 := by
  rw [variance_powerLimitRandomVar_eq 1, powerAsymptoticVarCoeff_one]

/-- Normalized variance convergence $\mathrm{Var}(T_n) / n^2 \to 8 - 2 \pi^2 / 3$ for the young-age
preferential tree ($\alpha = 1$) as $n \to \infty$. -/
theorem tendsto_variance_youngAge_totalPathLength_div_sq :
    Filter.Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 1) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (8 - 2 * Real.pi ^ 2 / 3)) := by
  simpa only [powerAsymptoticVarCoeff_one] using tendsto_variance_powerTotalPathLength_div_sq 1

/-- Asymptotic total-path-length variance $\mathrm{Var}(T_n) \sim (8 - 2 \pi^2 / 3) n^2$ for the
young-age preferential tree ($\alpha = 1$) as $n \to \infty$. -/
theorem variance_youngAge_totalPathLength_isEquivalent :
    (fun n : ℕ ↦ ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 1))
      ~[Filter.atTop] (fun n : ℕ ↦ (8 - 2 * Real.pi ^ 2 / 3) * (n : ℝ) ^ 2) := by
  simpa only [powerAsymptoticVarCoeff_one] using variance_powerTotalPathLength_isEquivalent 1

/-! ### Local Marginal Equality and Global Fluctuation Separation Versus Random BSTs -/

/-- Exact marginal law identity: for every $n \ge 1$, the insertion depth $D_n$ in the young-age
preferential tree ($\alpha = 1$) has the exact same distribution as the last insertion depth in a
uniform random binary search tree on $n$ keys. -/
theorem map_youngAge_vertexDepth_eq_bstLastInsertionDepth {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.Measure.map (vertexDepth n) (powerTreeMeasure 1) =
      MeasureTheory.Measure.map (bstLastInsertionDepth n) (bstPermMeasure n) := by
  let _ : IsFiniteMeasure ((powerTreeMeasure 1).map (vertexDepth n)) :=
    (powerTreeMeasure 1).isFiniteMeasure_map (vertexDepth n)
  let _ : IsFiniteMeasure ((bstPermMeasure n).map (bstLastInsertionDepth n)) :=
    (bstPermMeasure n).isFiniteMeasure_map (bstLastInsertionDepth n)
  have hm_bst : Measurable (bstLastInsertionDepth n) := Measurable.of_discrete
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn
  intro z _
  rw [TauCeti.Probability.pgf_map (measurable_vertexDepth n).aemeasurable,
    TauCeti.Probability.pgf_map hm_bst.aemeasurable,
    TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def,
    integral_zpow_youngAge_vertexDepth hn z, integral_zpow_bstLastInsertionDepth hn z]

private theorem map_natCast_youngAge_vertexDepth_eq_bstLastInsertionDepth (n : ℕ) :
    MeasureTheory.Measure.map (fun ω ↦ (vertexDepth n ω : ℝ)) (powerTreeMeasure 1) =
      MeasureTheory.Measure.map (fun σ ↦ (bstLastInsertionDepth n σ : ℝ)) (bstPermMeasure n) := by
  rcases eq_zero_or_pos n with rfl | hn
  · have hL : (fun ω : TreeSampleSpace ↦ (vertexDepth 0 ω : ℝ)) = fun _ ↦ 0 := by ext; simp
    have hR : (fun σ : Equiv.Perm (Fin 0) ↦ (bstLastInsertionDepth 0 σ : ℝ)) = fun _ ↦ 0 := by
      ext; simp
    rw [hL, hR, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  · have hm_bst : Measurable (bstLastInsertionDepth n) := Measurable.of_discrete
    have h1 : (powerTreeMeasure 1).map (fun ω ↦ (vertexDepth n ω : ℝ)) =
        ((powerTreeMeasure 1).map (vertexDepth n)).map (Nat.cast : ℕ → ℝ) :=
      (Measure.map_map measurable_from_nat (measurable_vertexDepth n)).symm
    have h2 : (bstPermMeasure n).map (fun σ ↦ (bstLastInsertionDepth n σ : ℝ)) =
        ((bstPermMeasure n).map (bstLastInsertionDepth n)).map (Nat.cast : ℕ → ℝ) :=
      (Measure.map_map measurable_from_nat hm_bst).symm
    rw [h1, h2, map_youngAge_vertexDepth_eq_bstLastInsertionDepth hn]

/-- For every $n \in \mathbb{N}$, the expected insertion depth in the young-age tree equals the
expected last insertion depth in a uniform random binary search tree. -/
theorem integral_youngAge_vertexDepth_eq_bstLastInsertionDepth (n : ℕ) :
    (∫ ω, (vertexDepth n ω : ℝ) ∂powerTreeMeasure 1) =
      ∫ σ, (bstLastInsertionDepth n σ : ℝ) ∂bstPermMeasure n := by
  have hm_tree : Measurable (fun ω ↦ (vertexDepth n ω : ℝ)) :=
    measurable_from_nat.comp (measurable_vertexDepth n)
  have hm_bst : Measurable (fun σ ↦ (bstLastInsertionDepth n σ : ℝ)) := Measurable.of_discrete
  calc
    (∫ ω, (vertexDepth n ω : ℝ) ∂powerTreeMeasure 1)
      = ∫ x : ℝ, x ∂((powerTreeMeasure 1).map (fun ω ↦ (vertexDepth n ω : ℝ))) :=
        (integral_map hm_tree.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x : ℝ, x ∂((bstPermMeasure n).map (fun σ ↦ (bstLastInsertionDepth n σ : ℝ))) := by
        rw [map_natCast_youngAge_vertexDepth_eq_bstLastInsertionDepth n]
    _ = ∫ σ, (bstLastInsertionDepth n σ : ℝ) ∂bstPermMeasure n :=
        integral_map hm_bst.aemeasurable aestronglyMeasurable_id

/-- For every $n \in \mathbb{N}$, the insertion-depth variance in the young-age tree equals the
last insertion-depth variance in a uniform random binary search tree. -/
theorem variance_youngAge_vertexDepth_eq_bstLastInsertionDepth (n : ℕ) :
    ProbabilityTheory.variance (fun ω ↦ (vertexDepth n ω : ℝ)) (powerTreeMeasure 1) =
      ProbabilityTheory.variance (fun σ ↦ (bstLastInsertionDepth n σ : ℝ)) (bstPermMeasure n) := by
  have hm_tree : Measurable (fun ω ↦ (vertexDepth n ω : ℝ)) :=
    measurable_from_nat.comp (measurable_vertexDepth n)
  have hm_bst : Measurable (fun σ ↦ (bstLastInsertionDepth n σ : ℝ)) := Measurable.of_discrete
  rw [← variance_id_map hm_tree.aemeasurable,
    map_natCast_youngAge_vertexDepth_eq_bstLastInsertionDepth n,
    variance_id_map hm_bst.aemeasurable]

/-- Local first-moment equality: for every $n \in \mathbb{N}$, the expected total path length of
the young-age preferential tree ($\alpha = 1$) equals the expected internal path length of a
uniform random binary search tree on $n$ keys. -/
theorem integral_youngAge_totalPathLength_eq_bst (n : ℕ) :
    (∫ ω, totalPathLength n ω ∂powerTreeMeasure 1) =
      ∫ σ, bstInternalPathLength n σ ∂bstPermMeasure n := by
  rw [integral_youngAge_totalPathLength, integral_bstInternalPathLength]

/-- Global second-moment separation: the normalized total-path-length variance gap between the
young-age preferential tree ($\alpha = 1$) and a uniform random binary search tree converges to $1$,
$\mathrm{Var}(T_n) / n^2 - \mathrm{Var}(P_n^{\mathrm{BST}}) / n^2 \to 1$ as $n \to \infty$. -/
theorem tendsto_variance_youngAge_sub_bst_div_sq :
    Filter.Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 1) / (n : ℝ) ^ 2 -
          ProbabilityTheory.variance (bstInternalPathLength n) (bstPermMeasure n) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  have hsub :=
    tendsto_variance_youngAge_totalPathLength_div_sq.sub
      tendsto_variance_bstInternalPathLength_div_sq
  have hval : (8 - 2 * Real.pi ^ 2 / 3) - (7 - 2 * Real.pi ^ 2 / 3) = 1 := by ring
  rwa [hval] at hsub

/-- Asymptotic equivalence $\mathrm{Var}(T_n) - \mathrm{Var}(P_n^{\mathrm{BST}}) \sim n^2$ for the
quadratic global fluctuation gap between the young-age preferential tree and a uniform random
binary search tree. -/
theorem variance_youngAge_sub_bst_isEquivalent :
    (fun n : ℕ ↦
      ProbabilityTheory.variance (totalPathLength n) (powerTreeMeasure 1) -
        ProbabilityTheory.variance (bstInternalPathLength n) (bstPermMeasure n))
      ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine tendsto_variance_youngAge_sub_bst_div_sq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp only [Pi.div_apply, sub_div]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))

end Papers.arxiv_2610_00614
