module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadsaber Bahadori, Seyed Pooya
   Shariatpanahi, Behnam Bahrak, "TopRank-Based Delivery Rate Optimization for Coded Caching
   under Non-Uniform Demands", arXiv:2603.07292, https://arxiv.org/abs/2603.07292. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2603_07292.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_07292.OracleMonotonicity

/-!
# Step-Size Threshold Analysis (Lemma 2), Disproofs, and Sharp Repairs

This module analyzes Lemma 2 (`\label{stepsneed}`, `main.tex:254-261`) and its Appendix B
derivation (`main.tex:339-381`).

In Appendix B (`main.tex:354, 363`), truncating `(1 - M / N₂)^h` to `1 - h M / N₂` omits the
quadratic term `h (h - 1) / 2 * (M / N₂)^2`. Because the prefactor `(N₂ - M) / M = N₂ / M - 1`
amplifies this quadratic remainder by `N₂ / M`, it contributes a leading-order savings term
`h (h - 1) / 2 * (M / N₂)` of the exact same order `Θ(M / N₂)` as the retained term. Thus:
- The paper's necessary condition `S_i < (N₂ / h) * i` (`main.tex:258, 260`) is **false** even on
  the paper's own Appendix C example (`N₂ = 177, h = 3, i = 2, S₂ = 257 > 118`, where
  `R(434, 5) < R(177, 3)`) and in the exact asymptotic limit `N₂ / (M (h + i)) → ∞`.
- The **sharp asymptotic threshold** is `S_i < (i (2 h + i + 1) / (h (h + 1))) * N₂`, which is at
  least twice the paper's threshold for every `h ≥ 1, i ≥ 1`.
- Conversely, the paper's inequality `0 ≤ S_i ≤ (N₂ / h) * i` is **unconditionally sufficient**
  to guarantee `R_total(N₂ + S_i, M, h + i, Nₑ) < R_total(N₂, M, h, Nₑ)` for all `N₂ > M > 0`
  without requiring `N₂ ≫ M h`.

## Main results

- `savings_le_leading`, `leading_sub_quadratic_le_savings`: exact two-sided polynomial bounds on
  caching savings `Nₑ - totalDeliveryRate N₂ M h Nₑ`.
- `lemma_stepsneed_counterexample_appendixC`, `lemma_stepsneed_counterexample_asymptotic`:
  counterexamples refuting the necessity claim of Lemma 2.
- `lemma_stepsneed_sufficient`: sharp repair proving `0 ≤ S ≤ (N₂ / h) * i` unconditionally
  implies strict delivery-rate improvement (`R^{(2)} < R^{(1)}`).
- `groupDeliveryRate_all_requested_strictAnti`: full-history degeneracy of Method 1
  (`main.tex:184`): when all files are requested, the rate is strictly decreasing in `N₂` and
  uniquely minimized by classifying all `N` files as popular.
- `tendsto_scaled_rate_diff`, `eventually_rate_lt_of_ratio_lt`,
  `eventually_rate_gt_of_ratio_gt`: exact second-order asymptotic limit and sharp threshold
  `S_i / N₂ < i (2 h + i + 1) / (h (h + 1))`.
- `lemma_stepsneed_necessary_exact`, `lemma_stepsneed_sufficient_second_order`: explicit
  non-asymptotic necessary and sufficient bounds.
- `linearizedDeliveryRate_lt_iff`: exact algebraic equivalence for the Appendix B linearized
  surrogate (`main.tex:358-380`).
-/

public section

namespace Papers.arxiv_2603_07292

open Finset Filter

/-! ### Exact two-sided polynomial bounds on caching savings -/

/-- Upper quadratic bound `(1 - u)^k ≤ 1 - k u + k (k - 1) / 2 * u^2` for `u ∈ [0, 1]`. -/
theorem one_sub_pow_le_quadratic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    (1 - u) ^ k ≤ 1 - (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1mu : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hmul : (1 - u) ^ (n + 1) ≤
        (1 - (n : ℝ) * u + (n : ℝ) * ((n : ℝ) - 1) / 2 * u ^ 2) * (1 - u) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih h1mu
    have hcub : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * u ^ 3 := by
      cases n with
      | zero => simp
      | succ m =>
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hsucc : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hsucc]
        positivity
    have halg : (1 - (n : ℝ) * u + (n : ℝ) * ((n : ℝ) - 1) / 2 * u ^ 2) * (1 - u) =
        1 - ((n + 1 : ℕ) : ℝ) * u +
          ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * u ^ 2 -
          (n : ℝ) * ((n : ℝ) - 1) / 2 * u ^ 3 := by
      push_cast
      ring
    linarith

/-- Lower linear (Bernoulli) bound `1 - k u ≤ (1 - u)^k` for `u ≤ 1`. -/
theorem one_sub_mul_le_one_sub_pow {u : ℝ} (hu1 : u ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  have h := one_add_mul_le_pow (a := -u) (by linarith) k
  simpa [sub_eq_add_neg, mul_neg] using h

private lemma sum_Icc_cast (h : ℕ) :
    ∑ k ∈ Finset.Icc 1 h, (k : ℝ) = (h : ℝ) * ((h : ℝ) + 1) / 2 := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

private lemma sum_Icc_mul_pred_div_two (h : ℕ) :
    ∑ k ∈ Finset.Icc 1 h, (k : ℝ) * ((k : ℝ) - 1) / 2 =
      (h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) - 1) / 6 := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

/-- Upper bound on caching savings:
`Nₑ - totalDeliveryRate N₂ M h Nₑ ≤ h (h + 1) / 2 * (M / N₂)` for `0 < M < N₂`. -/
theorem savings_le_leading {N₂ M : ℝ} (hM : 0 < M) (hMN : M < N₂) (h Nₑ : ℕ) :
    (Nₑ : ℝ) - totalDeliveryRate N₂ M h Nₑ ≤
      (h : ℝ) * ((h : ℝ) + 1) / 2 * (M / N₂) := by
  have hN₂ : 0 < N₂ := lt_trans hM hMN
  rw [totalDeliveryRate_eq_sub_sum (ne_of_gt hN₂) (ne_of_gt hM)]
  have hu1 : M / N₂ ≤ 1 := (div_le_one hN₂).mpr (le_of_lt hMN)
  have hsum : ∑ k ∈ Finset.Icc 1 h, (1 - (1 - M / N₂) ^ k) ≤
      ∑ k ∈ Finset.Icc 1 h, (k : ℝ) * (M / N₂) := by
    apply Finset.sum_le_sum
    intro k _
    linarith [one_sub_mul_le_one_sub_pow hu1 k]
  rw [← Finset.sum_mul, sum_Icc_cast] at hsum
  linarith

/-- Lower bound on caching savings:
`h (h + 1) / 2 * (M / N₂) - h (h + 1) (h - 1) / 6 * (M / N₂)^2 ≤ Nₑ - totalDeliveryRate N₂ M h Nₑ`
for `0 < M < N₂`. -/
theorem leading_sub_quadratic_le_savings {N₂ M : ℝ} (hM : 0 < M) (hMN : M < N₂) (h Nₑ : ℕ) :
    (h : ℝ) * ((h : ℝ) + 1) / 2 * (M / N₂) -
        (h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) - 1) / 6 * (M / N₂) ^ 2 ≤
      (Nₑ : ℝ) - totalDeliveryRate N₂ M h Nₑ := by
  have hN₂ : 0 < N₂ := lt_trans hM hMN
  rw [totalDeliveryRate_eq_sub_sum (ne_of_gt hN₂) (ne_of_gt hM)]
  have hu0 : 0 ≤ M / N₂ := div_nonneg (le_of_lt hM) (le_of_lt hN₂)
  have hu1 : M / N₂ ≤ 1 := (div_le_one hN₂).mpr (le_of_lt hMN)
  have hsum : ∑ k ∈ Finset.Icc 1 h,
        ((k : ℝ) * (M / N₂) - (k : ℝ) * ((k : ℝ) - 1) / 2 * (M / N₂) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 h, (1 - (1 - M / N₂) ^ k) := by
    apply Finset.sum_le_sum
    intro k _
    linarith [one_sub_pow_le_quadratic hu0 hu1 k]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_Icc_cast, sum_Icc_mul_pred_div_two] at hsum
  linarith

/-! ### Exact second-order asymptotic limit and sharp threshold -/

/-- Exact leading-order scaling limit for caching savings:
`lim_{N₂ → ∞} (N₂ / M) * (Nₑ - totalDeliveryRate N₂ M h Nₑ) = h (h + 1) / 2`. -/
theorem tendsto_scaled_savings {M : ℝ} (hM : 0 < M) (h Nₑ : ℕ) :
    Tendsto (fun N₂ : ℝ ↦ (N₂ / M) * ((Nₑ : ℝ) - totalDeliveryRate N₂ M h Nₑ))
      atTop (nhds ((h : ℝ) * ((h : ℝ) + 1) / 2)) := by
  have hlow_lim : Tendsto
      (fun N₂ : ℝ ↦ (h : ℝ) * ((h : ℝ) + 1) / 2 -
        (h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) - 1) / 6 * (M / N₂))
      atTop (nhds ((h : ℝ) * ((h : ℝ) + 1) / 2)) := by
    have hdiv : Tendsto (fun N₂ : ℝ ↦ M / N₂) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul M)
    have hsub := (tendsto_const_nhds (x := (h : ℝ) * ((h : ℝ) + 1) / 2)).sub
      (hdiv.const_mul ((h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) - 1) / 6))
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop M] with N₂ hMN
    have hN₂ : 0 < N₂ := lt_trans hM hMN
    have hlow := leading_sub_quadratic_le_savings hM hMN h Nₑ
    have hmul := mul_le_mul_of_nonneg_left hlow (div_nonneg (le_of_lt hN₂) (le_of_lt hM))
    have hsim : (N₂ / M) * ((h : ℝ) * ((h : ℝ) + 1) / 2 * (M / N₂) -
        (h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) - 1) / 6 * (M / N₂) ^ 2) =
        (h : ℝ) * ((h : ℝ) + 1) / 2 -
        (h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) - 1) / 6 * (M / N₂) := by
      field_simp [ne_of_gt hM, ne_of_gt hN₂]
    linarith
  · filter_upwards [eventually_gt_atTop M] with N₂ hMN
    have hN₂ : 0 < N₂ := lt_trans hM hMN
    have hup := savings_le_leading hM hMN h Nₑ
    have hmul := mul_le_mul_of_nonneg_left hup (div_nonneg (le_of_lt hN₂) (le_of_lt hM))
    have hsim : (N₂ / M) * ((h : ℝ) * ((h : ℝ) + 1) / 2 * (M / N₂)) =
        (h : ℝ) * ((h : ℝ) + 1) / 2 := by
      field_simp [ne_of_gt hM, ne_of_gt hN₂]
    linarith

/-- **Sharp asymptotic rate-difference limit (repair of Lemma 2)**:
for fixed `M > 0`, `h, i : ℕ`, and step ratio `s = S_i / N₂ ≥ 0`,
`lim_{N₂ → ∞} (N₂ / M) * (R_total(N₂ + s N₂, M, h + i, Nₑ) - R_total(N₂, M, h, Nₑ))`
`= (h (h + 1) - (h + i) (h + i + 1) / (1 + s)) / 2`. -/
theorem tendsto_scaled_rate_diff {M s : ℝ} (hM : 0 < M) (hs : 0 ≤ s) (h i Nₑ : ℕ) :
    Tendsto
      (fun N₂ : ℝ ↦ (N₂ / M) *
        (totalDeliveryRate (N₂ + s * N₂) M (h + i) Nₑ - totalDeliveryRate N₂ M h Nₑ))
      atTop
      (nhds (((h : ℝ) * ((h : ℝ) + 1) -
        ((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / (1 + s)) / 2)) := by
  have h1ps : 0 < 1 + s := by linarith
  have hlim1 := tendsto_scaled_savings hM h Nₑ
  have hscale : Tendsto (fun N₂ : ℝ ↦ (1 + s) * N₂) atTop atTop :=
    Filter.Tendsto.const_mul_atTop h1ps tendsto_id
  have hlim2 := ((tendsto_scaled_savings hM (h + i) Nₑ).comp hscale).const_mul (1 / (1 + s))
  have hsub := hlim1.sub hlim2
  have htarget : ((h : ℝ) * ((h : ℝ) + 1) / 2 -
      1 / (1 + s) * (((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / 2)) =
      ((h : ℝ) * ((h : ℝ) + 1) -
        ((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / (1 + s)) / 2 := by
    field_simp [ne_of_gt h1ps]
  rw [htarget] at hsub
  refine hsub.congr fun N₂ ↦ ?_
  have harg : N₂ + s * N₂ = (1 + s) * N₂ := by ring
  dsimp only [Function.comp_apply]
  rw [harg]
  field_simp [ne_of_gt h1ps, ne_of_gt hM]
  ring

/-- Sign characterization of the sharp asymptotic limit:
the limit is strictly negative iff `s < i (2 h + i + 1) / (h (h + 1))`. -/
theorem asymptotic_threshold_lt_zero_iff {h i : ℕ} (hh : 1 ≤ h) {s : ℝ} (hs : 0 ≤ s) :
    (((h : ℝ) * ((h : ℝ) + 1) -
      ((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / (1 + s)) / 2 < 0) ↔
    s < ((i : ℝ) * (2 * (h : ℝ) + (i : ℝ) + 1)) / ((h : ℝ) * ((h : ℝ) + 1)) := by
  have h1ps : 0 < 1 + s := by linarith
  have hHpos : (0 : ℝ) < (h : ℝ) * ((h : ℝ) + 1) := by
    have : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul, sub_lt_zero,
    lt_div_iff₀ h1ps, lt_div_iff₀ hHpos]
  push_cast
  constructor <;> intro hlt <;> nlinarith

/-- If `s < i (2 h + i + 1) / (h (h + 1))`, then for all sufficiently large `N₂`, advancing by
`S_i = s N₂` strictly reduces the delivery rate. -/
theorem eventually_rate_lt_of_ratio_lt {M s : ℝ} (hM : 0 < M) (hs : 0 ≤ s) {h i : ℕ}
    (hh : 1 ≤ h) (Nₑ : ℕ)
    (hlt : s < ((i : ℝ) * (2 * (h : ℝ) + (i : ℝ) + 1)) / ((h : ℝ) * ((h : ℝ) + 1))) :
    ∀ᶠ N₂ : ℝ in atTop,
      totalDeliveryRate (N₂ + s * N₂) M (h + i) Nₑ < totalDeliveryRate N₂ M h Nₑ := by
  have hlim := tendsto_scaled_rate_diff hM hs h i Nₑ
  have hneg := (asymptotic_threshold_lt_zero_iff hh hs).mpr hlt
  have hev := (tendsto_order.mp hlim).2 0 hneg
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with N₂ hdiff hN₂
  have hpos : 0 < N₂ / M := div_pos hN₂ hM
  have : totalDeliveryRate (N₂ + s * N₂) M (h + i) Nₑ - totalDeliveryRate N₂ M h Nₑ < 0 :=
    (mul_neg_iff.mp hdiff).resolve_right (by intro ⟨h1, _⟩; linarith) |>.2
  linarith

/-- If `s > i (2 h + i + 1) / (h (h + 1))`, then for all sufficiently large `N₂`, advancing by
`S_i = s N₂` strictly increases the delivery rate. -/
theorem eventually_rate_gt_of_ratio_gt {M s : ℝ} (hM : 0 < M) {h i : ℕ}
    (hh : 1 ≤ h) (Nₑ : ℕ)
    (hgt : ((i : ℝ) * (2 * (h : ℝ) + (i : ℝ) + 1)) / ((h : ℝ) * ((h : ℝ) + 1)) < s) :
    ∀ᶠ N₂ : ℝ in atTop,
      totalDeliveryRate N₂ M h Nₑ < totalDeliveryRate (N₂ + s * N₂) M (h + i) Nₑ := by
  have hs : 0 ≤ s := by
    have hnonneg : 0 ≤ ((i : ℝ) * (2 * (h : ℝ) + (i : ℝ) + 1)) / ((h : ℝ) * ((h : ℝ) + 1)) := by
      positivity
    linarith
  have hlim := tendsto_scaled_rate_diff hM hs h i Nₑ
  have h1ps : 0 < 1 + s := by linarith
  have hHpos : (0 : ℝ) < (h : ℝ) * ((h : ℝ) + 1) := by
    have : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hpos_lim : 0 < (((h : ℝ) * ((h : ℝ) + 1) -
      ((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / (1 + s)) / 2) := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul, sub_pos, div_lt_iff₀ h1ps]
    rw [div_lt_iff₀ hHpos] at hgt
    push_cast
    nlinarith
  have hev := (tendsto_order.mp hlim).1 0 hpos_lim
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with N₂ hdiff hN₂
  have hpos : 0 < N₂ / M := div_pos hN₂ hM
  have : 0 < totalDeliveryRate (N₂ + s * N₂) M (h + i) Nₑ - totalDeliveryRate N₂ M h Nₑ :=
    (mul_pos_iff.mp hdiff).resolve_right (by intro ⟨h1, _⟩; linarith) |>.2
  linarith

/-! ### Disproofs of Lemma 2's necessity claim (`\label{stepsneed}`, `main.tex:254-261`) -/

/-- The true asymptotic threshold `i (2 h + i + 1) / (h (h + 1))` is at least twice the threshold
`i / h` stated in Lemma 2 (`main.tex:258`) for all `h ≥ 1, i ≥ 1`. -/
theorem paper_threshold_le_half_true_threshold {h i : ℕ} (hh : 1 ≤ h) (hi : 1 ≤ i) :
    2 * ((i : ℝ) / (h : ℝ)) ≤
      ((i : ℝ) * (2 * (h : ℝ) + (i : ℝ) + 1)) / ((h : ℝ) * ((h : ℝ) + 1)) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hipos : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  rw [mul_div_assoc', div_le_div_iff₀ hhpos (by positivity)]
  have hdiff : (i : ℝ) * (2 * (h : ℝ) + (i : ℝ) + 1) * (h : ℝ) -
      2 * (i : ℝ) * ((h : ℝ) * ((h : ℝ) + 1)) = (i : ℝ) * (h : ℝ) * ((i : ℝ) - 1) := by ring
  have hnonneg : 0 ≤ (i : ℝ) * (h : ℝ) * ((i : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (le_of_lt hhpos)) (sub_nonneg.mpr hipos)
  linarith [hdiff, hnonneg]

/-- **Concrete counterexample to Lemma 2 (`\label{stepsneed}`, `main.tex:254-261`) taken directly
from Appendix C (`main.tex:393, 395`)**:
with `M = 1`, `N₂ = 177`, `h = 3`, `i = 2`, `S₂ = 257` (`N₂ + S₂ = 434`), we have
`N₂ > M`, `S₂ ≥ i`, and `S₂ = 257 > 118 = (177 / 3) * 2`, yet the delivery rate strictly
decreases (`totalDeliveryRate 434 1 5 5 < totalDeliveryRate 177 1 3 5`). -/
theorem lemma_stepsneed_counterexample_appendixC :
    (1 : ℝ) < (177 : ℝ) ∧
    (2 : ℕ) ≤ 257 ∧
    ((177 : ℝ) / (3 : ℝ)) * (2 : ℝ) < (257 : ℝ) ∧
    totalDeliveryRate ((177 : ℝ) + (257 : ℝ)) 1 (3 + 2) 5 <
      totalDeliveryRate 177 1 3 5 := by
  refine ⟨by norm_num, by omega, by norm_num, ?_⟩
  have hord := appendixC_rates_order.1
  have hsum : (177 : ℝ) + (257 : ℝ) = 434 := by norm_num
  rw [hsum]
  exact hord

/-- **Universal asymptotic counterexample to Lemma 2 (`\label{stepsneed}`, `main.tex:254-261`)**:
for any cache size `M > 0`, any `h ≥ 1`, any `i ≥ 1`, any `Nₑ`, and any asymptotic separation
factor `B : ℝ` (modeling `N₂ ≫ M (h + i)` at arbitrary strength), there exist `N₂, S : ℕ` with
`M < N₂`, `B * M * (h + i) < N₂`, `i ≤ S`, and `(N₂ / h) * i < S` (in fact
`S = (3 / 2) * (N₂ / h) * i`) such that adding `S` files and `i` requests strictly decreases the
delivery rate. -/
theorem lemma_stepsneed_counterexample_asymptotic {M : ℝ} (hM : 0 < M) {h i : ℕ}
    (hh : 1 ≤ h) (hi : 1 ≤ i) (Nₑ : ℕ) (B : ℝ) :
    ∃ N₂ S : ℕ,
      M < (N₂ : ℝ) ∧
      B * M * ((h + i : ℕ) : ℝ) < (N₂ : ℝ) ∧
      i ≤ S ∧
      ((N₂ : ℝ) / (h : ℝ)) * (i : ℝ) < (S : ℝ) ∧
      totalDeliveryRate ((N₂ : ℝ) + (S : ℝ)) M (h + i) Nₑ <
        totalDeliveryRate (N₂ : ℝ) M h Nₑ := by
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  set s : ℝ := (3 / 2 : ℝ) * ((i : ℝ) / (h : ℝ)) with hs_def
  have hs0 : 0 ≤ s := by positivity
  have hslt : s < ((i : ℝ) * (2 * (h : ℝ) + (i : ℝ) + 1)) / ((h : ℝ) * ((h : ℝ) + 1)) := by
    have h2 := paper_threshold_le_half_true_threshold hh hi
    have hpos : 0 < (i : ℝ) / (h : ℝ) := div_pos hipos hhpos
    linarith
  have hev := eventually_rate_lt_of_ratio_lt hM hs0 hh Nₑ hslt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  set T : ℝ := max (max R M) (max (B * M * ((h + i : ℕ) : ℝ)) 1) + 1
  obtain ⟨m, hm⟩ := exists_nat_gt T
  have hm1 : 1 ≤ m := by
    have hT1 : (1 : ℝ) < T := by
      have : (1 : ℝ) ≤ max (B * M * ((h + i : ℕ) : ℝ)) 1 := le_max_right _ _
      have : (1 : ℝ) ≤ max (max R M) (max (B * M * ((h + i : ℕ) : ℝ)) 1) :=
        le_trans this (le_max_right _ _)
      linarith
    have hm_gt : (1 : ℝ) < (m : ℝ) := lt_trans hT1 hm
    exact_mod_cast le_of_lt hm_gt
  refine ⟨2 * h * m, 3 * i * m, ?_, ?_, ?_, ?_, ?_⟩
  · have hM_lt : M < (m : ℝ) := by
      have : M ≤ max R M := le_max_right _ _
      have : M ≤ max (max R M) (max (B * M * ((h + i : ℕ) : ℝ)) 1) :=
        le_trans this (le_max_left _ _)
      linarith
    have hm_le : (m : ℝ) ≤ ((2 * h * m : ℕ) : ℝ) := by
      have : m ≤ 2 * h * m := by nlinarith
      exact_mod_cast this
    linarith
  · have hB_lt : B * M * ((h + i : ℕ) : ℝ) < (m : ℝ) := by
      have : B * M * ((h + i : ℕ) : ℝ) ≤ max (B * M * ((h + i : ℕ) : ℝ)) 1 := le_max_left _ _
      have : B * M * ((h + i : ℕ) : ℝ) ≤ max (max R M) (max (B * M * ((h + i : ℕ) : ℝ)) 1) :=
        le_trans this (le_max_right _ _)
      linarith
    have hm_le : (m : ℝ) ≤ ((2 * h * m : ℕ) : ℝ) := by
      have : m ≤ 2 * h * m := by nlinarith
      exact_mod_cast this
    linarith
  · nlinarith
  · push_cast
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcalc : (2 * (h : ℝ) * (m : ℝ)) / (h : ℝ) * (i : ℝ) = 2 * (i : ℝ) * (m : ℝ) := by
      field_simp [ne_of_gt hhpos]
    rw [hcalc]
    nlinarith
  · have hR_le : R ≤ ((2 * h * m : ℕ) : ℝ) := by
      have : R ≤ max R M := le_max_left _ _
      have : R ≤ max (max R M) (max (B * M * ((h + i : ℕ) : ℝ)) 1) :=
        le_trans this (le_max_left _ _)
      have hm_le : (m : ℝ) ≤ ((2 * h * m : ℕ) : ℝ) := by
        have : m ≤ 2 * h * m := by nlinarith
        exact_mod_cast this
      linarith
    have hS_eq : ((3 * i * m : ℕ) : ℝ) = s * ((2 * h * m : ℕ) : ℝ) := by
      rw [hs_def]
      push_cast
      field_simp [ne_of_gt hhpos]
    rw [hS_eq]
    exact hR ((2 * h * m : ℕ) : ℝ) hR_le

/-! ### Sharp Repair 1: Unconditional sufficiency of `0 ≤ S_i ≤ (N₂ / h) * i` -/

private lemma aux_amgm_bound {h : ℕ} (hh : 2 ≤ h) {a : ℝ} (ha0 : 0 < a) :
    ((h : ℝ) + 1) * a ^ (h - 1) <
      ((h : ℝ) + 2) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ h := by
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh1 : (1 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 1 < h)
  have hhm1 : 0 < (h : ℝ) - 1 := sub_pos.mpr hh1
  have hhp1 : 0 < (h : ℝ) + 1 := by linarith
  set w₁ : ℝ := ((h : ℝ) - 1) / (h : ℝ)
  set w₂ : ℝ := 1 / (h : ℝ)
  set p₁ : ℝ := ((h : ℝ) ^ 2 / (((h : ℝ) - 1) * ((h : ℝ) + 1))) * a
  set p₂ : ℝ := (h : ℝ) / ((h : ℝ) + 1)
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hp₁ : 0 ≤ p₁ := by positivity
  have hp₂ : 0 ≤ p₂ := by positivity
  have hw : w₁ + w₂ = 1 := by
    simp only [w₁, w₂]
    field_simp [ne_of_gt hhpos]
    ring
  have hcomb : w₁ * p₁ + w₂ * p₂ = (1 + (h : ℝ) * a) / ((h : ℝ) + 1) := by
    simp only [w₁, w₂, p₁, p₂]
    field_simp [ne_of_gt hhpos, ne_of_gt hhm1, ne_of_gt hhp1]
    ring
  have hamgm : p₁ ^ w₁ * p₂ ^ w₂ ≤ (1 + (h : ℝ) * a) / ((h : ℝ) + 1) := by
    rw [← hcomb]
    exact Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hw
  have hpow := pow_le_pow_left₀ (by positivity) hamgm h
  have hlhs : (p₁ ^ w₁ * p₂ ^ w₂) ^ h = p₁ ^ (h - 1) * p₂ := by
    rw [mul_pow, ← Real.rpow_natCast (p₁ ^ w₁) h, ← Real.rpow_natCast (p₂ ^ w₂) h,
      ← Real.rpow_mul hp₁, ← Real.rpow_mul hp₂]
    have hw₁h : w₁ * (h : ℝ) = ((h - 1 : ℕ) : ℝ) := by
      simp only [w₁]
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      field_simp [ne_of_gt hhpos]
    have hw₂h : w₂ * (h : ℝ) = 1 := by
      simp only [w₂]
      field_simp [ne_of_gt hhpos]
    rw [hw₁h, hw₂h, Real.rpow_natCast, Real.rpow_one]
  rw [hlhs] at hpow
  have hsq : 0 < (h : ℝ) ^ 2 - 1 := by nlinarith
  have hber : ((h : ℝ) + 2) / ((h : ℝ) + 1) ≤
      ((h : ℝ) ^ 2 / (((h : ℝ) - 1) * ((h : ℝ) + 1))) ^ (h - 1) := by
    have hrew : (h : ℝ) ^ 2 / (((h : ℝ) - 1) * ((h : ℝ) + 1)) = 1 + 1 / ((h : ℝ) ^ 2 - 1) := by
      field_simp [ne_of_gt hhm1, ne_of_gt hhp1, ne_of_gt hsq]
      ring
    rw [hrew]
    have hge : (-2 : ℝ) ≤ 1 / ((h : ℝ) ^ 2 - 1) := by
      have : 0 ≤ 1 / ((h : ℝ) ^ 2 - 1) := by positivity
      linarith
    have hb := one_add_mul_le_pow hge (h - 1)
    have hlin : 1 + ((h - 1 : ℕ) : ℝ) * (1 / ((h : ℝ) ^ 2 - 1)) =
        ((h : ℝ) + 2) / ((h : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      field_simp [ne_of_gt hsq, ne_of_gt hhp1]
      ring
    linarith
  have hp₁pow : ((h : ℝ) + 2) / ((h : ℝ) + 1) * a ^ (h - 1) ≤ p₁ ^ (h - 1) := by
    simp only [p₁]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hber (by positivity)
  have hchain : ((h : ℝ) + 2) * (((h : ℝ) + 2) / ((h : ℝ) + 1) * a ^ (h - 1)) * p₂ ≤
      ((h : ℝ) + 2) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ h := by
    calc
      ((h : ℝ) + 2) * (((h : ℝ) + 2) / ((h : ℝ) + 1) * a ^ (h - 1)) * p₂
          ≤ ((h : ℝ) + 2) * (p₁ ^ (h - 1) * p₂) := by
            have := mul_le_mul_of_nonneg_right hp₁pow hp₂
            have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (h : ℝ) + 2)
            linarith
      _ ≤ ((h : ℝ) + 2) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ h :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  have hstrict : ((h : ℝ) + 1) * a ^ (h - 1) <
      ((h : ℝ) + 2) * (((h : ℝ) + 2) / ((h : ℝ) + 1) * a ^ (h - 1)) * p₂ := by
    have hapow : 0 < a ^ (h - 1) := pow_pos ha0 (h - 1)
    have hcoeff : (h : ℝ) + 1 < ((h : ℝ) + 2) * (((h : ℝ) + 2) / ((h : ℝ) + 1)) * p₂ := by
      simp only [p₂]
      have hrw : ((h : ℝ) + 2) * (((h : ℝ) + 2) / ((h : ℝ) + 1)) * ((h : ℝ) / ((h : ℝ) + 1)) =
          ((h : ℝ) + 2) ^ 2 * (h : ℝ) / ((h : ℝ) + 1) ^ 2 := by
        field_simp [ne_of_gt hhp1]
      rw [hrw, lt_div_iff₀ (by positivity)]
      have hgap : ((h : ℝ) + 2) ^ 2 * (h : ℝ) - ((h : ℝ) + 1) * ((h : ℝ) + 1) ^ 2 =
          (h : ℝ) ^ 2 + (h : ℝ) - 1 := by ring
      nlinarith [hgap]
    calc
      ((h : ℝ) + 1) * a ^ (h - 1)
          < (((h : ℝ) + 2) * (((h : ℝ) + 2) / ((h : ℝ) + 1)) * p₂) * a ^ (h - 1) :=
            mul_lt_mul_of_pos_right hcoeff hapow
      _ = ((h : ℝ) + 2) * (((h : ℝ) + 2) / ((h : ℝ) + 1) * a ^ (h - 1)) * p₂ := by ring
  linarith

private lemma aux_poly_step_pos {h : ℕ} (hh : 1 ≤ h) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < ((h : ℝ) + 1) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ (h + 2) -
      (h : ℝ) * a ^ (h + 1) - (h : ℝ) * a + ((h : ℝ) - 1) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhp1 : 0 < (h : ℝ) + 1 := by linarith
  let p : ℝ → ℝ := fun t ↦
    ((h : ℝ) + 1) * ((1 + (h : ℝ) * t) / ((h : ℝ) + 1)) ^ (h + 2) -
      (h : ℝ) * t ^ (h + 1) - (h : ℝ) * t + ((h : ℝ) - 1)
  let p' : ℝ → ℝ := fun t ↦
    (h : ℝ) * (((h : ℝ) + 2) * ((1 + (h : ℝ) * t) / ((h : ℝ) + 1)) ^ (h + 1) -
      ((h : ℝ) + 1) * t ^ h - 1)
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (p' t) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ ↦ (1 + (h : ℝ) * x) / ((h : ℝ) + 1))
        ((0 + (h : ℝ) * 1) / ((h : ℝ) + 1)) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul (h : ℝ))).div_const
        ((h : ℝ) + 1)
    have h1 : HasDerivAt (fun x : ℝ ↦ ((h : ℝ) + 1) *
        ((1 + (h : ℝ) * x) / ((h : ℝ) + 1)) ^ (h + 2))
        (((h : ℝ) + 1) * ((((h + 2 : ℕ) : ℝ) *
          ((1 + (h : ℝ) * t) / ((h : ℝ) + 1)) ^ (h + 2 - 1)) *
          ((0 + (h : ℝ) * 1) / ((h : ℝ) + 1)))) t :=
      (hlin.pow (h + 2)).const_mul ((h : ℝ) + 1)
    have h2 : HasDerivAt (fun x : ℝ ↦ (h : ℝ) * x ^ (h + 1))
        ((h : ℝ) * (((h + 1 : ℕ) : ℝ) * t ^ (h + 1 - 1))) t :=
      (hasDerivAt_pow (h + 1) t).const_mul (h : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ (h : ℝ) * x) ((h : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (h : ℝ)
    have htot := ((h1.fun_sub h2).fun_sub h3).fun_add (hasDerivAt_const t ((h : ℝ) - 1))
    convert htot using 1
    simp only [p', Nat.add_sub_cancel]
    push_cast
    field_simp [ne_of_gt hhp1]
    ring
  have hp'_neg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p' t < 0 := by
    intro t ht
    by_cases h1 : h = 1
    · subst h1
      simp only [p']
      push_cast
      nlinarith [ht.1, ht.2]
    · have hh2 : 2 ≤ h := by omega
      have hp'_deriv : ∀ x : ℝ, HasDerivAt p'
          ((h : ℝ) ^ 2 * (((h : ℝ) + 2) * ((1 + (h : ℝ) * x) / ((h : ℝ) + 1)) ^ h -
            ((h : ℝ) + 1) * x ^ (h - 1))) x := by
        intro x
        have hlin : HasDerivAt (fun y : ℝ ↦ (1 + (h : ℝ) * y) / ((h : ℝ) + 1))
            ((0 + (h : ℝ) * 1) / ((h : ℝ) + 1)) x :=
          ((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul (h : ℝ))).div_const
            ((h : ℝ) + 1)
        have ha1 : HasDerivAt (fun y : ℝ ↦ ((h : ℝ) + 2) *
            ((1 + (h : ℝ) * y) / ((h : ℝ) + 1)) ^ (h + 1))
            (((h : ℝ) + 2) * ((((h + 1 : ℕ) : ℝ) *
              ((1 + (h : ℝ) * x) / ((h : ℝ) + 1)) ^ (h + 1 - 1)) *
              ((0 + (h : ℝ) * 1) / ((h : ℝ) + 1)))) x :=
          (hlin.pow (h + 1)).const_mul ((h : ℝ) + 2)
        have ha2 : HasDerivAt (fun y : ℝ ↦ ((h : ℝ) + 1) * y ^ h)
            (((h : ℝ) + 1) * ((h : ℝ) * x ^ (h - 1))) x :=
          (hasDerivAt_pow h x).const_mul ((h : ℝ) + 1)
        have ha3 := ((ha1.fun_sub ha2).fun_sub (hasDerivAt_const x (1 : ℝ))).const_mul (h : ℝ)
        convert ha3 using 1
        simp only [Nat.add_sub_cancel]
        push_cast
        field_simp [ne_of_gt hhp1]
        ring
      have hp'_mono : StrictMonoOn p' (Set.Icc 0 1) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        · have hc : Continuous p' := by simp only [p']; fun_prop
          exact hc.continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hp'_deriv x).deriv]
          have hgap := aux_amgm_bound hh2 hx.1
          exact mul_pos (by positivity) (sub_pos.mpr hgap)
      have hp'1 : p' 1 = 0 := by
        simp only [p']
        have hfrac : (1 + (h : ℝ) * 1) / ((h : ℝ) + 1) = 1 := by
          field_simp [ne_of_gt hhp1]
          ring
        rw [hfrac]
        ring
      have hlt := hp'_mono ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (Set.right_mem_Icc.mpr zero_le_one) ht.2
      rwa [hp'1] at hlt
  have hp_anti : StrictAntiOn p (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · have hc : Continuous p := by simp only [p]; fun_prop
      exact hc.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hp_deriv x).deriv]
      exact hp'_neg x hx
  have hp1 : p 1 = 0 := by
    simp only [p]
    have hfrac : (1 + (h : ℝ) * 1) / ((h : ℝ) + 1) = 1 := by
      field_simp [ne_of_gt hhp1]
      ring
    rw [hfrac]
    ring
  have hgt := hp_anti ⟨le_of_lt ha0, le_of_lt ha1⟩ (Set.right_mem_Icc.mpr zero_le_one) ha1
  rw [hp1] at hgt
  exact hgt

/-- Single-step exact improvement at the critical Lemma-2 ratio `S = N₂ / h`:
for all `0 < M < N₂` and `h ≥ 1`, `R_total(N₂ + N₂ / h, M, h + 1, Nₑ) < R_total(N₂, M, h, Nₑ)`.
-/
theorem totalDeliveryRate_step_ratio_lt {N₂ M : ℝ} (hM : 0 < M) (hMN : M < N₂) {h : ℕ}
    (hh : 1 ≤ h) (Nₑ : ℕ) :
    totalDeliveryRate (N₂ + N₂ / (h : ℝ)) M (h + 1) Nₑ <
      totalDeliveryRate N₂ M h Nₑ := by
  have hN₂ : 0 < N₂ := lt_trans hM hMN
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhp1 : 0 < (h : ℝ) + 1 := by linarith
  have hN₂' : 0 < N₂ + N₂ / (h : ℝ) := by positivity
  set u : ℝ := M / N₂
  have hu0 : 0 < u := div_pos hM hN₂
  have hu1 : u < 1 := (div_lt_one hN₂).mpr hMN
  set a : ℝ := 1 - u
  have ha0 : 0 < a := sub_pos.mpr hu1
  have ha1 : a < 1 := by linarith
  have hp := aux_poly_step_pos hh ha0 ha1
  rw [totalDeliveryRate_eq_add, totalDeliveryRate_eq_add,
    popularDeliveryRate_eq_one_sub (ne_of_gt hN₂'),
    popularDeliveryRate_eq_one_sub (ne_of_gt hN₂)]
  have hv_eq : 1 - M / (N₂ + N₂ / (h : ℝ)) = (1 + (h : ℝ) * a) / ((h : ℝ) + 1) := by
    simp only [a, u]
    field_simp [ne_of_gt hN₂, ne_of_gt hhpos, ne_of_gt hhp1]
    ring
  have ha_eq : 1 - M / N₂ = a := rfl
  rw [hv_eq, ha_eq]
  have hcoeff1 : (N₂ - M) / M = a / u := by
    simp only [a, u]
    field_simp [ne_of_gt hM, ne_of_gt hN₂]
  have hcoeff2 : (N₂ + N₂ / (h : ℝ) - M) / M = ((h : ℝ) + 1) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) /
      ((h : ℝ) * u) := by
    simp only [a, u]
    field_simp [ne_of_gt hM, ne_of_gt hN₂, ne_of_gt hhpos, ne_of_gt hhp1]
    ring
  rw [hcoeff1, hcoeff2]
  have hdiff : (((h : ℝ) + 1) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) / ((h : ℝ) * u) *
      (1 - ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ (h + 1)) +
      ((Nₑ : ℝ) - ((h + 1 : ℕ) : ℝ))) -
      (a / u * (1 - a ^ h) + ((Nₑ : ℝ) - (h : ℝ))) =
      -(((h : ℝ) + 1) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ (h + 2) -
        (h : ℝ) * a ^ (h + 1) - (h : ℝ) * a + ((h : ℝ) - 1)) / ((h : ℝ) * u) := by
    have hpow2 : ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ (h + 2) =
        ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ (h + 1) := by
      rw [pow_succ']
    have hpow1 : a ^ (h + 1) = a * a ^ h := pow_succ' a h
    rw [hpow2, hpow1]
    have hu_eq : u = 1 - a := by simp only [a]; ring
    rw [hu_eq]
    push_cast
    have h1ma : 1 - a ≠ 0 := by linarith
    field_simp [ne_of_gt hhpos, h1ma]
    ring
  have hneg : -(((h : ℝ) + 1) * ((1 + (h : ℝ) * a) / ((h : ℝ) + 1)) ^ (h + 2) -
      (h : ℝ) * a ^ (h + 1) - (h : ℝ) * a + ((h : ℝ) - 1)) / ((h : ℝ) * u) < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos hp (mul_pos hhpos hu0)
  linarith

/-- Multi-step improvement at the exact Lemma-2 ratio `S_i = (N₂ / h) * i`. -/
theorem totalDeliveryRate_ratio_lt {N₂ M : ℝ} (hM : 0 < M) (hMN : M < N₂) {h i : ℕ}
    (hh : 1 ≤ h) (hi : 1 ≤ i) (Nₑ : ℕ) :
    totalDeliveryRate (N₂ + (N₂ / (h : ℝ)) * (i : ℝ)) M (h + i) Nₑ <
      totalDeliveryRate N₂ M h Nₑ := by
  induction i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa using totalDeliveryRate_step_ratio_lt hM hMN hh Nₑ
    | succ m =>
      have hkm : 1 ≤ m + 1 := by omega
      have hN₂_mid : M < N₂ + (N₂ / (h : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
        have hN₂pos : 0 ≤ N₂ := le_of_lt (lt_trans hM hMN)
        have : 0 ≤ (N₂ / (h : ℝ)) * ((m + 1 : ℕ) : ℝ) :=
          mul_nonneg (div_nonneg hN₂pos (Nat.cast_nonneg h)) (Nat.cast_nonneg _)
        linarith
      have hstep := totalDeliveryRate_step_ratio_lt hM hN₂_mid (by omega : 1 ≤ h + (m + 1)) Nₑ
      have harg : N₂ + (N₂ / (h : ℝ)) * ((m + 1 : ℕ) : ℝ) +
          (N₂ + (N₂ / (h : ℝ)) * ((m + 1 : ℕ) : ℝ)) / ((h + (m + 1) : ℕ) : ℝ) =
          N₂ + (N₂ / (h : ℝ)) * ((m + 2 : ℕ) : ℝ) := by
        have hhne : (h : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
        have hhmne : ((h + (m + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
        push_cast at hhmne ⊢
        field_simp [hhne, hhmne]
        ring
      rw [harg, show h + (m + 1) + 1 = h + (m + 2) by omega] at hstep
      exact lt_trans hstep (ih hkm)

/-- **Sharp Repair 1 of Lemma 2 (`\label{stepsneed}`, `main.tex:254-261`) — unconditional
sufficiency**: for ALL `0 < M < N₂`, `h ≥ 1`, `i ≥ 1`, and `0 ≤ S_i ≤ (N₂ / h) * i` (with no
asymptotic `N₂ ≫ M h` hypothesis needed), adding `S_i` files and `i` requests strictly reduces
the delivery rate. -/
theorem lemma_stepsneed_sufficient {N₂ M S : ℝ} (hM : 0 < M) (hMN : M < N₂) {h i : ℕ}
    (hh : 1 ≤ h) (hi : 1 ≤ i) (Nₑ : ℕ) (hS0 : 0 ≤ S) (hSle : S ≤ (N₂ / (h : ℝ)) * (i : ℝ)) :
    totalDeliveryRate (N₂ + S) M (h + i) Nₑ < totalDeliveryRate N₂ M h Nₑ := by
  have h1 : totalDeliveryRate (N₂ + S) M (h + i) Nₑ ≤
      totalDeliveryRate (N₂ + (N₂ / (h : ℝ)) * (i : ℝ)) M (h + i) Nₑ := by
    rcases eq_or_lt_of_le hSle with hEq | hLt
    · rw [hEq]
    · exact le_of_lt (strictMonoOn_totalDeliveryRate hM (by omega : 1 ≤ h + i) Nₑ
        (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith))
  exact lt_of_le_of_lt h1 (totalDeliveryRate_ratio_lt hM hMN hh hi Nₑ)

/-- **Method 1 full-history degeneracy (§III, `main.tex:184`)**: when all `N` files have been
requested (`requestedFiles d = Finset.univ`) and `0 < M`, the delivery rate
`n ↦ groupDeliveryRate M d (prefixGroup N n)` is strictly decreasing on `{0, ..., N}`, so the
unique optimal prefix size classifies all `N` files as popular. -/
theorem groupDeliveryRate_all_requested_strictAnti {K N : ℕ} {M : ℝ} (hM : 0 < M)
    {d : Fin K → Fin N} (hall : requestedFiles d = Finset.univ) :
    ∀ ⦃n₁ n₂ : ℕ⦄, n₁ < n₂ → n₂ ≤ N →
      groupDeliveryRate M d (prefixGroup N n₂) <
        groupDeliveryRate M d (prefixGroup N n₁) := by
  have hstep : ∀ n < N,
      groupDeliveryRate M d (prefixGroup N (n + 1)) <
        groupDeliveryRate M d (prefixGroup N n) := by
    intro n hn
    have hpop : ∀ m ≤ N, popularRequests d (prefixGroup N m) = m := by
      intro m hm
      rw [popularRequests_eq_card, hall, Finset.univ_inter, card_prefixGroup_of_le hm]
    have hunpop : ∀ m ≤ N, unpopularRequests d (prefixGroup N m) = N - m := by
      intro m hm
      have h1 := popularRequests_add_unpopularRequests d (prefixGroup N m)
      have h2 : distinctRequests d = N := by
        rw [distinctRequests_eq_card, hall, card_univ, Fintype.card_fin]
      rw [hpop m hm, h2] at h1
      omega
    have hcard_n : (prefixGroup N n).card = n := card_prefixGroup_of_le (le_of_lt hn)
    have hcard_sn : (prefixGroup N (n + 1)).card = n + 1 :=
      card_prefixGroup_of_le (Nat.succ_le_of_lt hn)
    by_cases hMsn : M < ((n + 1 : ℕ) : ℝ)
    · by_cases hMn : M < (n : ℝ)
      · have hn1 : 1 ≤ n := by
          by_contra h0
          have hz : n = 0 := by omega
          rw [hz] at hMn
          simp at hMn
          linarith
        rw [groupDeliveryRate_eq_totalDeliveryRate (by rw [hcard_sn]; exact hMsn),
          groupDeliveryRate_eq_totalDeliveryRate (by rw [hcard_n]; exact hMn),
          hcard_sn, hcard_n, hpop (n + 1) (Nat.succ_le_of_lt hn), hpop n (le_of_lt hn)]
        have hS : (1 : ℝ) ≤ ((n : ℝ) / (n : ℝ)) * ((1 : ℕ) : ℝ) := by
          have hnpos : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
          rw [div_self hnpos, Nat.cast_one, one_mul]
        have hres := lemma_stepsneed_sufficient (S := (1 : ℝ)) hM hMn hn1 le_rfl
          (distinctRequests d) (by norm_num) hS
        simpa [Nat.cast_add, Nat.cast_one] using hres
      · push Not at hMn
        rw [groupDeliveryRate_eq_totalDeliveryRate (by rw [hcard_sn]; exact hMsn),
          groupDeliveryRate_of_le (by rw [hcard_n]; exact hMn),
          hcard_sn, hpop (n + 1) (Nat.succ_le_of_lt hn), hunpop n (le_of_lt hn)]
        have hdist : distinctRequests d = N := by
          rw [distinctRequests_eq_card, hall, card_univ, Fintype.card_fin]
        rw [hdist, totalDeliveryRate_eq_add]
        have hcast : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) :=
          Nat.cast_sub (le_of_lt hn)
        rw [hcast]
        have hrate_lt : popularDeliveryRate ((n + 1 : ℕ) : ℝ) M (n + 1) < 1 := by
          rw [popularDeliveryRate_eq_one_sub (by positivity)]
          have h1 : 0 < ((n + 1 : ℕ) : ℝ) - M := sub_pos.mpr hMsn
          have h2 : ((n + 1 : ℕ) : ℝ) - M ≤ 1 := by push_cast; linarith
          have hbase : 0 < 1 - M / ((n + 1 : ℕ) : ℝ) := by
            rw [sub_pos, div_lt_one (by positivity)]
            exact hMsn
          have hbase_lt : 1 - M / ((n + 1 : ℕ) : ℝ) < 1 := by
            have : 0 < M / ((n + 1 : ℕ) : ℝ) := div_pos hM (by positivity)
            linarith
          have h3 : 1 - (1 - M / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) < 1 := by
            have hpow : 0 < (1 - M / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := pow_pos hbase _
            linarith
          have h3pos : 0 < 1 - (1 - M / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
            have hpow_lt : (1 - M / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) < 1 :=
              pow_lt_one₀ (le_of_lt hbase) hbase_lt (Nat.succ_ne_zero n)
            linarith
          by_cases hM1 : 1 ≤ M
          · have hfrac_le : (((n + 1 : ℕ) : ℝ) - M) / M ≤ 1 := by
              rw [div_le_one hM]
              linarith
            have hfrac_pos : 0 < (((n + 1 : ℕ) : ℝ) - M) / M := div_pos h1 hM
            nlinarith
          · push Not at hM1
            have hn0 : n = 0 := by
              by_contra hne
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              linarith
            subst hn0
            simp only [Nat.zero_add, Nat.cast_one, pow_one]
            field_simp [ne_of_gt hM]
            nlinarith [sq_pos_of_pos hM]
        push_cast at hrate_lt ⊢
        linarith
    · push Not at hMsn
      have hMn : (n : ℝ) ≤ M := by push_cast at hMsn; linarith
      rw [groupDeliveryRate_of_le (by rw [hcard_sn]; exact hMsn),
        groupDeliveryRate_of_le (by rw [hcard_n]; exact hMn),
        hunpop (n + 1) (Nat.succ_le_of_lt hn), hunpop n (le_of_lt hn)]
      exact_mod_cast (by omega : N - (n + 1) < N - n)
  intro n₁ n₂ hlt hle
  induction n₂ with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
    · exact hstep n₁ (by omega)
    · exact lt_trans (hstep k (by omega)) (ih hlt' (by omega))

/-! ### Sharp Repair 3: Explicit non-asymptotic necessary & sufficient bounds -/

/-- Explicit non-asymptotic necessary condition for rate improvement (`R^{(2)} < R^{(1)}`):
for all `0 < M < N₂` and `0 ≤ S`, rate improvement implies
`(N₂ + S) * (h (h + 1) * (1 - ((h - 1) / 3) * (M / N₂))) < N₂ * (h + i) (h + i + 1)`. -/
theorem lemma_stepsneed_necessary_exact {N₂ M S : ℝ} (hM : 0 < M) (hMN : M < N₂) (hS : 0 ≤ S)
    {h i Nₑ : ℕ}
    (himp : totalDeliveryRate (N₂ + S) M (h + i) Nₑ < totalDeliveryRate N₂ M h Nₑ) :
    (N₂ + S) * ((h : ℝ) * ((h : ℝ) + 1) * (1 - ((h : ℝ) - 1) / 3 * (M / N₂))) <
      N₂ * (((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1)) := by
  have hN₂ : 0 < N₂ := lt_trans hM hMN
  have hN₂S : 0 < N₂ + S := by linarith
  have hup := savings_le_leading hM (by linarith : M < N₂ + S) (h + i) Nₑ
  have hlow := leading_sub_quadratic_le_savings hM hMN h Nₑ
  have hchain : (h : ℝ) * ((h : ℝ) + 1) / 2 * (M / N₂) -
      (h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) - 1) / 6 * (M / N₂) ^ 2 <
      ((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / 2 * (M / (N₂ + S)) := by
    linarith
  have hfactor : (h : ℝ) * ((h : ℝ) + 1) / 2 * (M / N₂) -
      (h : ℝ) * ((h : ℝ) + 1) * ((h : ℝ) - 1) / 6 * (M / N₂) ^ 2 =
      (M / 2) * ((h : ℝ) * ((h : ℝ) + 1) * (1 - ((h : ℝ) - 1) / 3 * (M / N₂)) / N₂) := by
    field_simp [ne_of_gt hN₂]
    ring
  have hrhs : ((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / 2 * (M / (N₂ + S)) =
      (M / 2) * (((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / (N₂ + S)) := by
    field_simp [ne_of_gt hN₂S]
  rw [hfactor, hrhs] at hchain
  have hdiv := lt_of_mul_lt_mul_left hchain (by positivity : (0 : ℝ) ≤ M / 2)
  rw [div_lt_div_iff₀ hN₂ hN₂S] at hdiv
  linarith

/-- Explicit non-asymptotic sufficient condition matching the second-order asymptotic threshold:
if `0 < M < N₂`, `0 ≤ S`, and
`N₂ * (h + i) (h + i + 1) * (1 - ((h + i - 1) / 3) * (M / (N₂ + S))) > (N₂ + S) * h (h + 1)`,
then `R_total(N₂ + S, M, h + i, Nₑ) < R_total(N₂, M, h, Nₑ)`. -/
theorem lemma_stepsneed_sufficient_second_order {N₂ M S : ℝ} (hM : 0 < M) (hMN : M < N₂)
    (hS : 0 ≤ S) {h i Nₑ : ℕ}
    (hsuf : (N₂ + S) * ((h : ℝ) * ((h : ℝ) + 1)) <
      N₂ * (((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) *
        (1 - (((h + i : ℕ) : ℝ) - 1) / 3 * (M / (N₂ + S))))) :
    totalDeliveryRate (N₂ + S) M (h + i) Nₑ < totalDeliveryRate N₂ M h Nₑ := by
  have hN₂ : 0 < N₂ := lt_trans hM hMN
  have hN₂S : 0 < N₂ + S := by linarith
  have hup := savings_le_leading hM hMN h Nₑ
  have hlow := leading_sub_quadratic_le_savings hM (by linarith : M < N₂ + S) (h + i) Nₑ
  have hdiv : ((h : ℝ) * ((h : ℝ) + 1)) / N₂ <
      (((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) *
        (1 - (((h + i : ℕ) : ℝ) - 1) / 3 * (M / (N₂ + S)))) / (N₂ + S) := by
    rw [div_lt_div_iff₀ hN₂ hN₂S]
    linarith
  have hmul := mul_lt_mul_of_pos_left hdiv (by positivity : (0 : ℝ) < M / 2)
  have hlhs : (M / 2) * (((h : ℝ) * ((h : ℝ) + 1)) / N₂) =
      (h : ℝ) * ((h : ℝ) + 1) / 2 * (M / N₂) := by
    field_simp [ne_of_gt hN₂]
  have hrhs : (M / 2) * ((((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) *
      (1 - (((h + i : ℕ) : ℝ) - 1) / 3 * (M / (N₂ + S)))) / (N₂ + S)) =
      ((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) / 2 * (M / (N₂ + S)) -
      ((h + i : ℕ) : ℝ) * (((h + i : ℕ) : ℝ) + 1) * (((h + i : ℕ) : ℝ) - 1) / 6 *
        (M / (N₂ + S)) ^ 2 := by
    field_simp [ne_of_gt hN₂S]
    ring
  linarith

/-! ### First-order linearized surrogate equivalence (Appendix B, `main.tex:358-380`) -/

/-- The first-order binomial-approximation surrogate `h (1 - M / N₂) + (Nₑ - h)` used in
Appendix B (`main.tex:359, 367`). -/
noncomputable def linearizedDeliveryRate (N₂ M : ℝ) (h Nₑ : ℕ) : ℝ :=
  (h : ℝ) * (1 - M / N₂) + ((Nₑ : ℝ) - (h : ℝ))

/-- Exact algebraic equivalence proved in Appendix B (`main.tex:370-380`) for the linearized
surrogate: `linearizedDeliveryRate (N₂ + S) M (h + i) Nₑ < linearizedDeliveryRate N₂ M h Nₑ`
iff `S < (N₂ / h) * i`. -/
theorem linearizedDeliveryRate_lt_iff {N₂ M S : ℝ} (hM : 0 < M) (hN₂ : 0 < N₂) (hS : 0 ≤ S)
    {h : ℕ} (hh : 1 ≤ h) (i Nₑ : ℕ) :
    linearizedDeliveryRate (N₂ + S) M (h + i) Nₑ < linearizedDeliveryRate N₂ M h Nₑ ↔
      S < (N₂ / (h : ℝ)) * (i : ℝ) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₂S : 0 < N₂ + S := by linarith
  unfold linearizedDeliveryRate
  have hdiff : ((h + i : ℕ) : ℝ) * (1 - M / (N₂ + S)) + ((Nₑ : ℝ) - ((h + i : ℕ) : ℝ)) -
      ((h : ℝ) * (1 - M / N₂) + ((Nₑ : ℝ) - (h : ℝ))) =
      M * ((h : ℝ) / N₂ - ((h + i : ℕ) : ℝ) / (N₂ + S)) := by
    push_cast
    ring
  constructor
  · intro hlt
    have hneg : M * ((h : ℝ) / N₂ - ((h + i : ℕ) : ℝ) / (N₂ + S)) < 0 := by linarith
    have hsub : (h : ℝ) / N₂ < ((h + i : ℕ) : ℝ) / (N₂ + S) := by
      have : (h : ℝ) / N₂ - ((h + i : ℕ) : ℝ) / (N₂ + S) < 0 :=
        (mul_neg_iff.mp hneg).resolve_right (by intro ⟨h1, _⟩; linarith) |>.2
      linarith
    rw [div_lt_div_iff₀ hN₂ hN₂S] at hsub
    rw [div_mul_eq_mul_div, lt_div_iff₀ hhpos]
    push_cast at hsub
    nlinarith
  · intro hlt
    rw [div_mul_eq_mul_div, lt_div_iff₀ hhpos] at hlt
    have hsub : (h : ℝ) / N₂ < ((h + i : ℕ) : ℝ) / (N₂ + S) := by
      rw [div_lt_div_iff₀ hN₂ hN₂S]
      push_cast
      nlinarith
    have hneg : M * ((h : ℝ) / N₂ - ((h + i : ℕ) : ℝ) / (N₂ + S)) < 0 :=
      mul_neg_of_pos_of_neg hM (sub_neg.mpr hsub)
    linarith

end Papers.arxiv_2603_07292
