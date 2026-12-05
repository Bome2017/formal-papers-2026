module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea Catalina Chitu, Gabriela Ileana
   Sebe, Dan Lascu, "Sharp Hausdorff Dimension Bounds for Sets with Bounded and Growing Digits
   in $N$-expansions", arXiv:2603.27635, https://arxiv.org/abs/2603.27635. Original paper
   Copyright © 2026 Andreea Catalina Chitu, Gabriela Ileana Sebe, Dan Lascu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_27635.DistributionCovering

import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Hausdorff Dimension Bounds for Sets with Growing Digits (Good-type Theorems)

This module formalizes Section 5 and Theorem 1.2 of `arXiv:2603.27635`, together with the
full Hausdorff dimension computation `dimH (growingDigitsSet N) = 1 / 2` announced in the
Abstract and Section 1, and a compiling counterexample to the half-tail inequality
`\eqref{eq:final-cond-lower}` (Steps 4–5 of the source proof of Theorem 5.2):

- **Theorem 5.1**: upper bound
  `dimH (uniformLargeDigitsSet N α) ≤ 1/2 + log(log(α - 1)) / (2 * log(α - 1))`
  for `N ≥ 1` and `log(α - 1) > exp(1 + N)`, proved via countable fundamental-interval covers
  and finite integral upper bounds for `∑_{k ≥ ⌈α⌉₊} k^{-2s}`.
- **Theorem 5.2**: lower bound
  `1/2 + 1 / (2 * log(α + 2)) ≤ dimH (uniformLargeDigitsSet N α)` under
  `log(α - 1) > exp(1 + N)`, proved via an integral lower bound for the full tail
  `∑_{k ≥ ⌈α⌉₊} k^{-2s}`, a finite truncation `[⌈α⌉₊, β]`, and
  `le_dimH_digitRangeSet_of_sum_rpow_ge`.
- **Corollary 5.3 / Theorem 1.2**: combined two-sided bounds and
  `Filter.Tendsto (fun α ↦ dimH (uniformLargeDigitsSet N α)) atTop (nhds (1 / 2))`.
- **`dimH_growingDigitsSet`**: `dimH (growingDigitsSet N) = 1 / 2` for every `N ≥ 1`.
- **`not_half_tail_ineq_one_1620`**: counterexample to `\eqref{eq:final-cond-lower}` at
  `N = 1, α = 1620`.

## Main declarations

- `upper_bound_dimH_uniformLargeDigitsSet` (Theorem 5.1)
- `lower_bound_dimH_uniformLargeDigitsSet` (Theorem 5.2)
- `dimH_uniformLargeDigitsSet_bounds`, `tendsto_dimH_uniformLargeDigitsSet` (Theorem 1.2 / Cor 5.3)
- `dimH_growingDigitsSet` (`dimH (growingDigitsSet N) = 1 / 2`)
- `not_half_tail_ineq_one_1620` (counterexample to `\eqref{eq:final-cond-lower}`)

## Source correspondence

- Section 5, Theorem 5.1 (`\label{upperbound:Good2N}`, lines 768–893):
  `upper_bound_dimH_uniformLargeDigitsSet`.
- Section 5, Theorem 5.2 (`\label{lowerbound:Good2N}`, lines 895–996):
  `lower_bound_dimH_uniformLargeDigitsSet`.
- Section 1, Theorem 1.2 (`\label{thm:Good2N}`, lines 118–128) and Section 5, Corollary 5.3
  (lines 998–1001): `dimH_uniformLargeDigitsSet_bounds`, `tendsto_dimH_uniformLargeDigitsSet`.
- Abstract (line 50) & Section 1 (line 131): `dimH_growingDigitsSet`.

## Formalization Notes

See `README.md#formalization-notes` (Section 5, lines 959 and 976–979):
`not_half_tail_ineq_one_1620` disproves the intermediate half-tail estimate at `N = 1, α = 1620`;
`lower_bound_dimH_uniformLargeDigitsSet` proves Theorem 5.2 as stated using the full tail sum.
-/

public section

namespace Papers.arxiv_2603_27635

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Elementary integral bounds for `∑_{k ≥ m} k^{-2s}` -/

private lemma tsum_rpow_tail_le_integral {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 1 / 2 < s) :
    Summable (fun j : ℕ ↦ ((m + j : ℕ) : ℝ) ^ (-2 * s)) ∧
      ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s) ≤
        ((m : ℝ) - 1) ^ (-(2 * s - 1)) / (2 * s - 1) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h2s_gt : 1 < 2 * s := by linarith
  have h2s_neg : -2 * s < -1 := by linarith
  have h2s1_pos : 0 < 2 * s - 1 := by linarith
  have hpart : ∀ K : ℕ,
      ∑ j ∈ Finset.range K, ((m + j : ℕ) : ℝ) ^ (-2 * s) ≤
        ((m : ℝ) - 1) ^ (-(2 * s - 1)) / (2 * s - 1) := by
    intro K
    let a : ℕ → ℝ := fun j ↦ (m : ℝ) - 1 + (j : ℝ)
    have ha0 : (m : ℝ) - 1 = a 0 := by simp [a]
    have hstep : ∀ j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s) ≤
        ∫ x in a j..a (j + 1), x ^ (-2 * s) := by
      intro j
      have haj : a j ≤ a (j + 1) := by simp [a]
      have hpos_j : 0 < a j := by
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        dsimp [a]; linarith
      have hnonneg_zero : (0 : ℝ) ∉ Set.uIcc (a j) (a (j + 1)) := by
        rw [Set.uIcc_of_le haj]
        intro hmem
        linarith [hmem.1]
      have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 * s)) volume (a j) (a (j + 1)) :=
        intervalIntegral.intervalIntegrable_rpow (Or.inr hnonneg_zero)
      have hint_const :
          IntervalIntegrable (fun _ : ℝ ↦ ((m + j : ℕ) : ℝ) ^ (-2 * s)) volume (a j) (a (j + 1)) :=
        intervalIntegrable_const
      have hle_on : ∀ x ∈ Set.Icc (a j) (a (j + 1)),
          ((m + j : ℕ) : ℝ) ^ (-2 * s) ≤ x ^ (-2 * s) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hpos_j hx.1
        have hx_le : x ≤ ((m + j : ℕ) : ℝ) := by
          have ha_eq : a (j + 1) = ((m + j : ℕ) : ℝ) := by
            dsimp [a]; push_cast; ring
          exact hx.2.trans_eq ha_eq
        exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith)
      calc ((m + j : ℕ) : ℝ) ^ (-2 * s)
          = ((m + j : ℕ) : ℝ) ^ (-2 * s) * (a (j + 1) - a j) := by
            have hd : a (j + 1) - a j = 1 := by dsimp [a]; push_cast; ring
            rw [hd, mul_one]
        _ = ∫ _ in a j..a (j + 1), ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in a j..a (j + 1), x ^ (-2 * s) :=
            intervalIntegral.integral_mono_on haj hint_const hint_rpow hle_on
    have hsum_adj :
        ∑ j ∈ Finset.range K, ∫ x in a j..a (j + 1), x ^ (-2 * s) =
          ∫ x in a 0..a K, x ^ (-2 * s) := by
      refine intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ ?_
      have haj : a j ≤ a (j + 1) := by simp [a]
      have hpos_j : 0 < a j := by
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        dsimp [a]; linarith
      have hnonneg_zero : (0 : ℝ) ∉ Set.uIcc (a j) (a (j + 1)) := by
        rw [Set.uIcc_of_le haj]; intro hmem; linarith [hmem.1]
      exact intervalIntegral.intervalIntegrable_rpow (Or.inr hnonneg_zero)
    have haK_pos : 0 < a K := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      dsimp [a]; linarith
    have ha0K : a 0 ≤ a K := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      dsimp [a]; linarith
    have h0_nmem : (0 : ℝ) ∉ Set.uIcc (a 0) (a K) := by
      rw [Set.uIcc_of_le ha0K]
      intro hmem
      have : 0 < a 0 := by dsimp [a]; linarith
      linarith [hmem.1]
    have heval : ∫ x in a 0..a K, x ^ (-2 * s) =
        ((a 0) ^ (-(2 * s - 1)) - (a K) ^ (-(2 * s - 1))) / (2 * s - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0_nmem⟩)]
      have hneg : -2 * s + 1 = -(2 * s - 1) := by ring
      rw [hneg, div_neg, neg_sub]
      ring
    have hint_eval : ∫ x in a 0..a K, x ^ (-2 * s) ≤
        ((m : ℝ) - 1) ^ (-(2 * s - 1)) / (2 * s - 1) := by
      rw [heval, ← ha0, sub_div]
      have hnn : 0 ≤ (a K) ^ (-(2 * s - 1)) / (2 * s - 1) := by positivity
      linarith
    exact (Finset.sum_le_sum fun j _ ↦ hstep j).trans (hsum_adj.le.trans hint_eval)
  have hnonneg : ∀ j : ℕ, 0 ≤ ((m + j : ℕ) : ℝ) ^ (-2 * s) := fun j ↦ by positivity
  exact ⟨summable_of_sum_range_le hnonneg hpart, Real.tsum_le_of_sum_range_le hnonneg hpart⟩

private lemma le_tsum_rpow_tail {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 1 / 2 < s) :
    (m : ℝ) ^ (-(2 * s - 1)) / (2 * s - 1) ≤ ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2s_neg : -2 * s < -1 := by linarith
  have h2s1_pos : 0 < 2 * s - 1 := by linarith
  have hsumm : Summable (fun j : ℕ ↦ ((m + j : ℕ) : ℝ) ^ (-2 * s)) := by
    have hm2 : 2 ≤ m + 1 := by omega
    have hsub := (tsum_rpow_tail_le_integral (m := m + 1) hm2 hs).1
    have hshift : Summable (fun j : ℕ ↦ ((m + (j + 1) : ℕ) : ℝ) ^ (-2 * s)) := by
      have heq : (fun j : ℕ ↦ ((m + (j + 1) : ℕ) : ℝ) ^ (-2 * s)) =
          fun j : ℕ ↦ (((m + 1) + j : ℕ) : ℝ) ^ (-2 * s) := by
        funext j; congr 2; omega
      rwa [heq]
    exact (summable_nat_add_iff 1).mp hshift
  have hpart : ∀ K : ℕ,
      ((m : ℝ) ^ (-(2 * s - 1)) - ((m + K : ℕ) : ℝ) ^ (-(2 * s - 1))) / (2 * s - 1) ≤
        ∑ j ∈ Finset.range K, ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
    intro K
    let a : ℕ → ℝ := fun j ↦ (m : ℝ) + (j : ℝ)
    have hstep : ∀ j : ℕ, ∫ x in a j..a (j + 1), x ^ (-2 * s) ≤
        ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
      intro j
      have haj : a j ≤ a (j + 1) := by simp [a]
      have hpos_j : 0 < a j := by
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        dsimp [a]; linarith
      have hnonneg_zero : (0 : ℝ) ∉ Set.uIcc (a j) (a (j + 1)) := by
        rw [Set.uIcc_of_le haj]; intro hmem; linarith [hmem.1]
      have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 * s)) volume (a j) (a (j + 1)) :=
        intervalIntegral.intervalIntegrable_rpow (Or.inr hnonneg_zero)
      have hint_const :
          IntervalIntegrable (fun _ : ℝ ↦ ((m + j : ℕ) : ℝ) ^ (-2 * s)) volume (a j) (a (j + 1)) :=
        intervalIntegrable_const
      have hle_on : ∀ x ∈ Set.Icc (a j) (a (j + 1)),
          x ^ (-2 * s) ≤ ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
        intro x hx
        have ha_eq : a j = ((m + j : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
        have hmj_pos : 0 < ((m + j : ℕ) : ℝ) := ha_eq ▸ hpos_j
        exact Real.rpow_le_rpow_of_nonpos hmj_pos (ha_eq.symm ▸ hx.1) (by linarith)
      calc ∫ x in a j..a (j + 1), x ^ (-2 * s)
          ≤ ∫ _ in a j..a (j + 1), ((m + j : ℕ) : ℝ) ^ (-2 * s) :=
            intervalIntegral.integral_mono_on haj hint_rpow hint_const hle_on
        _ = ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
            have hd : a (j + 1) - a j = 1 := by dsimp [a]; push_cast; ring
            rw [intervalIntegral.integral_const, smul_eq_mul, hd, one_mul]
    have hsum_adj :
        ∑ j ∈ Finset.range K, ∫ x in a j..a (j + 1), x ^ (-2 * s) =
          ∫ x in a 0..a K, x ^ (-2 * s) := by
      refine intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ ?_
      have haj : a j ≤ a (j + 1) := by simp [a]
      have hpos_j : 0 < a j := by
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        dsimp [a]; linarith
      have hnonneg_zero : (0 : ℝ) ∉ Set.uIcc (a j) (a (j + 1)) := by
        rw [Set.uIcc_of_le haj]; intro hmem; linarith [hmem.1]
      exact intervalIntegral.intervalIntegrable_rpow (Or.inr hnonneg_zero)
    have ha0K : a 0 ≤ a K := by
      simp only [a, Nat.cast_zero, add_zero, le_add_iff_nonneg_right, Nat.cast_nonneg]
    have h0_nmem : (0 : ℝ) ∉ Set.uIcc (a 0) (a K) := by
      rw [Set.uIcc_of_le ha0K]; intro hmem; have : 0 < a 0 := by dsimp [a]; linarith
      linarith [hmem.1]
    have heval : ∫ x in a 0..a K, x ^ (-2 * s) =
        ((m : ℝ) ^ (-(2 * s - 1)) - ((m + K : ℕ) : ℝ) ^ (-(2 * s - 1))) / (2 * s - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0_nmem⟩)]
      have ha0_eq : a 0 = (m : ℝ) := by simp [a]
      have haK_eq : a K = ((m + K : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
      rw [ha0_eq, haK_eq, show -2 * s + 1 = -(2 * s - 1) by ring, div_neg, neg_sub]
      ring
    rw [← heval, ← hsum_adj]
    exact Finset.sum_le_sum fun j _ ↦ hstep j
  have htend_rhs :
      Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K, ((m + j : ℕ) : ℝ) ^ (-2 * s))
        atTop (nhds (∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s))) :=
    hsumm.hasSum.tendsto_sum_nat
  have htend_lhs :
      Tendsto (fun K : ℕ ↦
          ((m : ℝ) ^ (-(2 * s - 1)) - ((m + K : ℕ) : ℝ) ^ (-(2 * s - 1))) / (2 * s - 1))
        atTop (nhds ((m : ℝ) ^ (-(2 * s - 1)) / (2 * s - 1))) := by
    have hK_top : Tendsto (fun K : ℕ ↦ ((m + K : ℕ) : ℝ)) atTop atTop := by
      simp only [Nat.cast_add]
      exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have hrpow_0 : Tendsto (fun K : ℕ ↦ ((m + K : ℕ) : ℝ) ^ (-(2 * s - 1))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop h2s1_pos).comp hK_top
    simpa only [sub_zero] using (tendsto_const_nhds.sub hrpow_0).div_const (2 * s - 1)
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hpart)

/-! ### Auxiliary threshold facts under `Real.exp (1 + N) < Real.log (α - 1)` -/

private lemma alpha_gt_add_four_of_log_gt {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hαN : (N : ℝ) ≤ α)
    (hα : Real.exp (1 + (N : ℝ)) < Real.log (α - 1)) : (N : ℝ) + 4 < α := by
  have hexp_ge : (N : ℝ) + 2 ≤ Real.exp (1 + (N : ℝ)) := by
    linarith [Real.add_one_le_exp (1 + (N : ℝ))]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log (α - 1) := by linarith
  have hα1_nonneg : 0 ≤ α - 1 := by linarith
  have hα1_gt_1 : 1 < α - 1 := by
    by_contra hle
    push Not at hle
    have : Real.log (α - 1) ≤ 0 := Real.log_nonpos hα1_nonneg hle
    linarith
  have hα1_gt : Real.exp (Real.exp (1 + (N : ℝ))) < α - 1 :=
    (Real.lt_log_iff_exp_lt (by linarith)).mp hα
  have hexp2 : (N : ℝ) + 3 ≤ Real.exp (Real.exp (1 + (N : ℝ))) := by
    have h1 := Real.add_one_le_exp (Real.exp (1 + (N : ℝ)))
    linarith
  linarith

private lemma exp_one_add_gt_seven {N : ℕ} (hN : 1 ≤ N) :
    (7 : ℝ) < Real.exp (1 + (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp_ge : Real.exp 2 ≤ Real.exp (1 + (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have he_gt : (27 : ℝ) / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  linarith

/-! ### Upper Bound for Uniformly Large Digits -/

/-- Upper bound for uniformly large digits: for every integer `N ≥ 1` and real `α ≥ N` satisfying
`Real.exp (1 + N) < Real.log (α - 1)`,
`dimH (uniformLargeDigitsSet N α) ≤ ENNReal.ofReal (1 / 2 + log (log (α - 1)) / (2 log (α - 1)))`.
-/
theorem upper_bound_dimH_uniformLargeDigitsSet {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hαN : (N : ℝ) ≤ α)
    (hα : Real.exp (1 + (N : ℝ)) < Real.log (α - 1)) :
    dimH (uniformLargeDigitsSet N α) ≤
      ENNReal.ofReal (1 / 2 + Real.log (Real.log (α - 1)) / (2 * Real.log (α - 1))) := by
  have hα_gt4 : (N : ℝ) + 4 < α := alpha_gt_add_four_of_log_gt hN hαN hα
  have hexp_gt7 : (7 : ℝ) < Real.exp (1 + (N : ℝ)) := exp_one_add_gt_seven hN
  have hlog_a_gt7 : 7 < Real.log (α - 1) := lt_trans hexp_gt7 hα
  have ha_gt1 : 1 < α - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog_a_pos : 0 < Real.log (α - 1) := by linarith
  have hlog_log_gt : 1 + (N : ℝ) < Real.log (Real.log (α - 1)) :=
    (Real.lt_log_iff_exp_lt hlog_a_pos).mpr hα
  have hlog_log_lt : Real.log (Real.log (α - 1)) < Real.log (α - 1) := by
    linarith [Real.log_lt_sub_one_of_pos hlog_a_pos (by linarith : Real.log (α - 1) ≠ 1)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_log_pos : 0 < Real.log (Real.log (α - 1)) := by linarith
  set t : ℝ := Real.log (Real.log (α - 1)) / Real.log (α - 1)
  have ht_pos : 0 < t := div_pos hlog_log_pos hlog_a_pos
  have ht_lt1 : t < 1 := (div_lt_one hlog_a_pos).mpr hlog_log_lt
  set s : ℝ := 1 / 2 + t / 2
  have hs_eq : s = 1 / 2 + Real.log (Real.log (α - 1)) / (2 * Real.log (α - 1)) := by
    dsimp [s, t]; ring
  have hs_gt : 1 / 2 < s := by dsimp [s]; linarith
  have hs_lt1 : s < 1 := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have h2s_sub : 2 * s - 1 = t := by dsimp [s]; ring
  rw [← hs_eq]
  -- Index `α`-admissible words using shifted natural digits `k ↦ m + k`, where `m = ⌈α⌉₊`.
  let m : ℕ := ⌈α⌉₊
  have hm_ge_α : α ≤ (m : ℝ) := Nat.le_ceil α
  have hm_ge_N4 : N + 4 ≤ m := by
    have hlt : (N + 3 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast hlt
  have hm_ge_N : N ≤ m := by omega
  have hm_ge_2 : 2 ≤ m := by omega
  have ha_le_m1 : α - 1 ≤ (m : ℝ) - 1 := by linarith
  -- Show `∑_{j} (m + j)^{-2s} ≤ (1 + N)^{-s}`.
  obtain ⟨hsumm_j, htsum_le_int⟩ := tsum_rpow_tail_le_integral hm_ge_2 hs_gt
  have hint_le_inv : ((m : ℝ) - 1) ^ (-(2 * s - 1)) / (2 * s - 1) ≤ (1 + (N : ℝ)) ^ (-s) := by
    have hm1_ge_a : α - 1 ≤ (m : ℝ) - 1 := ha_le_m1
    have hbase_pos : 0 < α - 1 := by linarith
    have hrpow_mono : ((m : ℝ) - 1) ^ (-t) ≤ (α - 1) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hm1_ge_a (by linarith)
    have hat_eq : (α - 1) ^ (-t) = (Real.log (α - 1))⁻¹ := by
      rw [Real.rpow_def_of_pos hbase_pos]
      have harg : Real.log (α - 1) * (-t) = -Real.log (Real.log (α - 1)) := by
        dsimp [t]; field_simp [hlog_a_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log hlog_a_pos]
    have hdiv_le_1N : ((m : ℝ) - 1) ^ (-(2 * s - 1)) / (2 * s - 1) ≤ (1 + (N : ℝ))⁻¹ := by
      rw [h2s_sub]
      calc ((m : ℝ) - 1) ^ (-t) / t
          ≤ (α - 1) ^ (-t) / t := div_le_div_of_nonneg_right hrpow_mono ht_pos.le
        _ = (Real.log (α - 1) * t)⁻¹ := by
            rw [hat_eq, div_eq_mul_inv, mul_inv]
        _ = (Real.log (Real.log (α - 1)))⁻¹ := by
            congr 1; dsimp [t]; field_simp [hlog_a_pos.ne']
        _ ≤ (1 + (N : ℝ))⁻¹ := inv_anti₀ (by positivity) hlog_log_gt.le
    have h1N_ge1 : 1 ≤ 1 + (N : ℝ) := by linarith
    have hinv_le_s : (1 + (N : ℝ))⁻¹ ≤ (1 + (N : ℝ)) ^ (-s) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h1N_ge1 (by linarith)
    exact hdiv_le_1N.trans hinv_le_s
  have hsum_k_le : ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s) ≤ (1 + (N : ℝ)) ^ (-s) :=
    htsum_le_int.trans hint_le_inv
  -- Define the countable family `t n u` of fundamental intervals of order `n + 1`.
  let ι : ℕ → Type := fun n ↦ Fin (n + 1) → ℕ
  let word (n : ℕ) (u : ι n) : Fin (n + 1) → ℕ := fun i ↦ m + u i
  let t (n : ℕ) (u : ι n) : Set ℝ := fundamentalInterval N (word n u)
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n)
  have hword_ge : ∀ n (u : ι n) i, N ≤ word n u i := fun n u i ↦ by dsimp [word]; omega
  -- Key ENNReal sum bound `∑' u : ι n, ediam(t n u)^s ≤ a_1` where `a_1 = ∑' j, ediam(I_1(m+j))^s`.
  have ha1_lt_top :
      (∑' j : ℕ, Metric.ediam (fundamentalInterval N (fun _ : Fin 1 ↦ m + j)) ^ s) < ⊤ := by
    let g : ℕ → ℝ := fun j ↦ (N : ℝ) ^ s * ((m + j : ℕ) : ℝ) ^ (-2 * s)
    have hg_summ : Summable g := hsumm_j.mul_left ((N : ℝ) ^ s)
    have hterm_le : ∀ j : ℕ,
        Metric.ediam (fundamentalInterval N (fun _ : Fin 1 ↦ m + j)) ^ s ≤
          ENNReal.ofReal (g j) := by
      intro j
      rw [ediam_fundamentalInterval, ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hup := (fundamentalInterval_diam_bounds hN (w := fun _ : Fin 1 ↦ m + j)
        (fun _ ↦ by omega)).2
      have hden1 : nExpansionDen N (extendWord (fun _ : Fin 1 ↦ m + j)) 1 = m + j := by
        rw [nExpansionDen_one, extendWord_of_lt _ Nat.zero_lt_one]
      rw [hden1, pow_one] at hup
      have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + j)
      calc Metric.diam (fundamentalInterval N fun _ : Fin 1 ↦ m + j) ^ s
          ≤ ((N : ℝ) / ((m + j : ℕ) : ℝ) ^ 2) ^ s :=
            Real.rpow_le_rpow Metric.diam_nonneg hup hs_pos.le
        _ = g j := by
            rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul hmj_pos.le, div_eq_mul_inv, ← Real.rpow_neg hmj_pos.le]
            dsimp [g]; norm_num
    calc (∑' j : ℕ, Metric.ediam (fundamentalInterval N fun _ : Fin 1 ↦ m + j) ^ s)
        ≤ ∑' j : ℕ, ENNReal.ofReal (g j) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' j : ℕ, g j) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by dsimp [g]; positivity) hg_summ]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have ha1_ne_top :
      (∑' j : ℕ, Metric.ediam (fundamentalInterval N (fun _ : Fin 1 ↦ m + j)) ^ s) ≠ ⊤ :=
    ha1_lt_top.ne
  let M_cap : ℝ≥0∞ := ∑' j : ℕ, Metric.ediam (fundamentalInterval N fun _ : Fin 1 ↦ m + j) ^ s
  -- Prove by induction on `n` that `∑' u : ι n, ediam(t n u)^s ≤ M_cap`.
  have hchild_tsum : ∀ (n : ℕ) (w : Fin (n + 1) → ℕ) (hw : ∀ i, N ≤ w i),
      ∑' j : ℕ, Metric.ediam (fundamentalInterval N (Fin.snoc w (m + j))) ^ s ≤
        Metric.ediam (fundamentalInterval N w) ^ s := by
    intro n w hw
    have hq_nat : 0 < nExpansionDen N (extendWord w) (n + 1) :=
      nExpansionDen_pos (fun i hi ↦ hN.trans (by simpa [hi] using hw ⟨i, hi⟩))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    set q : ℝ := (nExpansionDen N (extendWord w) (n + 1) : ℝ) with hq_def
    have hq_pos : 0 < q := Nat.cast_pos.mpr hq_nat
    have hpar_lb :
        ((N : ℝ) ^ (n + 2)) ^ s / ((1 + (N : ℝ)) ^ s * q ^ (2 * s)) ≤
          Metric.diam (fundamentalInterval N w) ^ s := by
      have hlb := (fundamentalInterval_diam_bounds hN hw).1
      have hden_pos : 0 < (1 + (N : ℝ)) * q ^ 2 := by positivity
      calc ((N : ℝ) ^ (n + 2)) ^ s / ((1 + (N : ℝ)) ^ s * q ^ (2 * s))
          = ((N : ℝ) ^ (n + 1 + 1) / ((1 + (N : ℝ)) * q ^ 2)) ^ s := by
            rw [Real.div_rpow (by positivity) hden_pos.le,
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast q 2,
              ← Real.rpow_mul hq_pos.le]
            norm_num
        _ ≤ Metric.diam (fundamentalInterval N w) ^ s :=
            Real.rpow_le_rpow (by positivity) hlb hs_pos.le
    let f : ℕ → ℝ := fun j ↦
      ((N : ℝ) ^ (n + 2)) ^ s / q ^ (2 * s) * ((m + j : ℕ) : ℝ) ^ (-2 * s)
    have hf_summ : Summable f := hsumm_j.mul_left (((N : ℝ) ^ (n + 2)) ^ s / q ^ (2 * s))
    have hterm_ub : ∀ j : ℕ,
        Metric.ediam (fundamentalInterval N (Fin.snoc w (m + j))) ^ s ≤ ENNReal.ofReal (f j) := by
      intro j
      rw [ediam_fundamentalInterval, ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hwj : ∀ i : Fin (n + 2), N ≤ (Fin.snoc w (m + j) : Fin (n + 2) → ℕ) i := by
        intro i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · simpa using (by omega : N ≤ m + j)
        · simpa [Fin.snoc_castSucc] using hw a
      have hup := (fundamentalInterval_diam_bounds hN hwj).2
      have hq_succ_ge : (m + j : ℕ) * nExpansionDen N (extendWord w) (n + 1) ≤
          nExpansionDen N (extendWord (Fin.snoc w (m + j))) (n + 2) := by
        have hcongr : nExpansionDen N (extendWord (Fin.snoc w (m + j))) (n + 1) =
            nExpansionDen N (extendWord w) (n + 1) :=
          nExpansionDen_congr (fun i hi ↦ by
            rw [extendWord_of_lt _ (Nat.lt_succ_of_lt hi), extendWord_of_lt _ hi]
            have hcast : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (n + 2)) =
                (⟨i, hi⟩ : Fin (n + 1)).castSucc := rfl
            rw [hcast, Fin.snoc_castSucc])
        have hlast : extendWord (Fin.snoc w (m + j)) (n + 1) = m + j := by
          rw [extendWord_of_lt _ (Nat.lt_succ_self (n + 1))]
          have hl : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
          rw [hl, Fin.snoc_last]
        have hle := mul_nExpansionDen_le_succ (N := N) (k := m + j)
          (ε := extendWord (Fin.snoc w (m + j))) (n := n + 1) (by rw [hlast])
        rwa [hcongr] at hle
      have hq_succ_r : ((m + j : ℕ) : ℝ) * q ≤
          (nExpansionDen N (extendWord (Fin.snoc w (m + j))) (n + 2) : ℝ) := by
        rw [hq_def]; exact_mod_cast hq_succ_ge
      have hmj_pos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + j)
      have hdiam_le : Metric.diam (fundamentalInterval N (Fin.snoc w (m + j))) ≤
          (N : ℝ) ^ (n + 2) / (((m + j : ℕ) : ℝ) ^ 2 * q ^ 2) := by
        refine hup.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
        have hmul_sq : ((m + j : ℕ) : ℝ) ^ 2 * q ^ 2 = (((m + j : ℕ) : ℝ) * q) ^ 2 := by ring
        rw [hmul_sq]
        exact pow_le_pow_left₀ (by positivity) hq_succ_r 2
      calc Metric.diam (fundamentalInterval N (Fin.snoc w (m + j))) ^ s
          ≤ ((N : ℝ) ^ (n + 2) / (((m + j : ℕ) : ℝ) ^ 2 * q ^ 2)) ^ s :=
            Real.rpow_le_rpow Metric.diam_nonneg hdiam_le hs_pos.le
        _ = f j := by
            rw [Real.div_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast ((m + j : ℕ) : ℝ) 2, ← Real.rpow_natCast q 2,
              ← Real.rpow_mul hmj_pos.le, ← Real.rpow_mul hq_pos.le,
              Nat.cast_ofNat, mul_comm (2 : ℝ) s, div_eq_mul_inv, mul_inv,
              ← Real.rpow_neg hmj_pos.le]
            dsimp [f]; ring_nf
    calc (∑' j : ℕ, Metric.ediam (fundamentalInterval N (Fin.snoc w (m + j))) ^ s)
        ≤ ∑' j : ℕ, ENNReal.ofReal (f j) := tsum_le_tsum hterm_ub
      _ = ENNReal.ofReal (∑' j : ℕ, f j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by dsimp [f]; positivity) hf_summ).symm
      _ = ENNReal.ofReal (((N : ℝ) ^ (n + 2)) ^ s / q ^ (2 * s) *
            ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s)) := by
          congr 1; exact tsum_mul_left
      _ ≤ ENNReal.ofReal (((N : ℝ) ^ (n + 2)) ^ s / q ^ (2 * s) * (1 + (N : ℝ)) ^ (-s)) := by
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_k_le (by positivity))
      _ = ENNReal.ofReal (((N : ℝ) ^ (n + 2)) ^ s / ((1 + (N : ℝ)) ^ s * q ^ (2 * s))) := by
          congr 1; rw [Real.rpow_neg (by positivity)]; ring
      _ ≤ ENNReal.ofReal (Metric.diam (fundamentalInterval N w) ^ s) :=
          ENNReal.ofReal_le_ofReal hpar_lb
      _ = Metric.ediam (fundamentalInterval N w) ^ s := by
          rw [ediam_fundamentalInterval, ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs_pos.le]
  have htsum_level : ∀ n : ℕ, ∑' u : ι n, Metric.ediam (t n u) ^ s ≤ M_cap := by
    intro n
    induction n with
    | zero =>
      let e : ι 0 ≃ ℕ :=
        { toFun := fun u ↦ u 0
          invFun := fun j _ ↦ j
          left_inv := fun u ↦ by ext i; fin_cases i; rfl
          right_inv := fun _ ↦ rfl }
      have heq :
          (∑' u : ι 0, Metric.ediam (t 0 u) ^ s) =
            ∑' j : ℕ, Metric.ediam (fundamentalInterval N fun _ : Fin 1 ↦ m + j) ^ s := by
        rw [← e.tsum_eq (fun j ↦ Metric.ediam (fundamentalInterval N fun _ : Fin 1 ↦ m + j) ^ s)]
        refine tsum_congr fun u ↦ ?_
        have hw0 : word 0 u = fun _ : Fin 1 ↦ m + e u := by
          ext i; fin_cases i; rfl
        dsimp [t]; rw [hw0]
      exact heq.le
    | succ k ih =>
      let e : ι (k + 1) ≃ ι k × ℕ :=
        { toFun := fun u ↦ (fun i ↦ u i.castSucc, u (Fin.last (k + 1)))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun u ↦ by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          right_inv := fun ⟨u, j⟩ ↦ by ext i <;> simp }
      have hreidx :
          ∑' u : ι (k + 1), Metric.ediam (t (k + 1) u) ^ s =
            ∑' p : ι k × ℕ,
              Metric.ediam (fundamentalInterval N (Fin.snoc (word k p.1) (m + p.2))) ^ s := by
        rw [← e.tsum_eq (fun p : ι k × ℕ ↦
          Metric.ediam (fundamentalInterval N (Fin.snoc (word k p.1) (m + p.2))) ^ s)]
        refine tsum_congr fun u ↦ ?_
        have hwu : word (k + 1) u = Fin.snoc (word k (e u).1) (m + (e u).2) := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [word, e]
          · simp [word, e]
        dsimp [t]; rw [hwu]
      rw [hreidx, tsum_prod']
      calc ∑' v : ι k, ∑' j : ℕ,
              Metric.ediam (fundamentalInterval N (Fin.snoc (word k v) (m + j))) ^ s
          ≤ ∑' v : ι k, Metric.ediam (t k v) ^ s :=
            tsum_le_tsum fun v ↦ hchild_tsum k (word k v) (hword_ge k v)
        _ ≤ M_cap := ih
  have hr_tend : Tendsto r atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [r, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum hs_pos.le hr_tend t ha1_ne_top ?_ ?_ htsum_level
  · intro n u
    rw [ediam_fundamentalInterval]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using diam_fundamentalInterval_le_inv_two_pow hN (Nat.succ_pos n) (hword_ge n u)
  · intro n x hx
    rcases mem_uniformLargeDigitsSet_iff.mp hx with ⟨hx01, hirr, hdig⟩
    refine Set.mem_iUnion.mpr ⟨fun i : Fin (n + 1) ↦ nExpansionDigit N (i.1 + 1) x - m,
      mem_fundamentalInterval_iff.mpr ⟨hx01, hirr, fun i ↦ ?_⟩⟩
    have hge_α := hdig (i.1 + 1) (Nat.succ_pos i.1)
    have hge_m : m ≤ nExpansionDigit N (i.1 + 1) x := Nat.ceil_le.mpr hge_α
    dsimp [word]
    omega

/-! ### Theorem 5.2: Lower Bound for Uniformly Large Digits -/

/-- Theorem 5.2: for every integer `N ≥ 1` and real `α ≥ N`
satisfying `Real.exp (1 + N) < Real.log (α - 1)`,
`ENNReal.ofReal (1 / 2 + 1 / (2 * Real.log (α + 2))) ≤ dimH (uniformLargeDigitsSet N α)`.

Note on the proof: the paper's intermediate half-tail estimate `\eqref{eq:final-cond-lower}`
fails at `N = 1, α = 1620` (see `not_half_tail_ineq_one_1620`). The theorem statement holds as
written using the full tail `∑_{k ≥ ⌈α⌉₊} k^{-2s} ≥ ⌈α⌉₊^{-t} / t > (α + 2)^{-t} / t`. -/
theorem lower_bound_dimH_uniformLargeDigitsSet {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hαN : (N : ℝ) ≤ α)
    (hα : Real.exp (1 + (N : ℝ)) < Real.log (α - 1)) :
    ENNReal.ofReal (1 / 2 + 1 / (2 * Real.log (α + 2))) ≤
      dimH (uniformLargeDigitsSet N α) := by
  have hα_gt4 : (N : ℝ) + 4 < α := alpha_gt_add_four_of_log_gt hN hαN hα
  have hexp_gt7 : (7 : ℝ) < Real.exp (1 + (N : ℝ)) := exp_one_add_gt_seven hN
  have hlog_a_gt7 : 7 < Real.log (α - 1) := lt_trans hexp_gt7 hα
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hα1_pos : 0 < α - 1 := by linarith
  have hα2_gt : α - 1 < α + 2 := by linarith
  have hlog_pos : 0 < Real.log (α + 2) := by
    have : Real.log (α - 1) < Real.log (α + 2) := Real.log_lt_log hα1_pos hα2_gt
    linarith
  have hlog_gt_exp : Real.exp (1 + (N : ℝ)) < Real.log (α + 2) := by
    have : Real.log (α - 1) < Real.log (α + 2) := Real.log_lt_log hα1_pos hα2_gt
    linarith
  have hlog_gt7 : 7 < Real.log (α + 2) := lt_trans hexp_gt7 hlog_gt_exp
  set t : ℝ := 1 / Real.log (α + 2)
  have ht_pos : 0 < t := div_pos zero_lt_one hlog_pos
  have ht_lt : t < 1 / 7 := by
    dsimp [t]; rw [one_div_lt_one_div hlog_pos (by norm_num)]; exact hlog_gt7
  set s : ℝ := 1 / 2 + t / 2
  have hs_eq : s = 1 / 2 + 1 / (2 * Real.log (α + 2)) := by dsimp [s, t]; ring
  have hs_gt : 1 / 2 < s := by dsimp [s]; linarith
  have hs_lt_35 : s < 3 / 5 := by dsimp [s]; linarith
  have hs_lt1 : s < 1 := by linarith
  have hs_pos : 0 < s := by linarith
  have h2s_sub : 2 * s - 1 = t := by dsimp [s]; ring
  rw [← hs_eq]
  let m : ℕ := ⌈α⌉₊
  have hm_ge_α : α ≤ (m : ℝ) := Nat.le_ceil α
  have hm_lt_α1 : (m : ℝ) < α + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm_lt_α2 : (m : ℝ) < α + 2 := by linarith
  have hm_ge_N4 : N + 4 ≤ m := by
    have : (N + 3 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_ge_N : N ≤ m := by omega
  have hm_ge_2 : 2 ≤ m := by omega
  -- Show full tail satisfies `1 < N^s * 3^{-s} * ∑' j, (m + j)^{-2s}`.
  have htail_ge := le_tsum_rpow_tail (m := m) (by omega) hs_gt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpow_gt : (α + 2) ^ (-t) < (m : ℝ) ^ (-t) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hm_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hm_pos t)
      (Real.rpow_lt_rpow hm_pos.le hm_lt_α2 ht_pos)
  have hα2_eq : (α + 2) ^ (-t) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1
    dsimp [t]; field_simp [hlog_pos.ne']
  have h3s_lt2 : (3 : ℝ) ^ s < 2 := by
    have h35 : (3 : ℝ) ^ (3 / 5 : ℝ) < 2 := by
      refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs_lt_35).trans h35
  have hN_rpow_ge : 1 ≤ (N : ℝ) ^ s := Real.one_le_rpow hN1 hs_pos.le
  have h3_neg_gt : (1 : ℝ) / 2 < (3 : ℝ) ^ (-s) := by
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) s) h3s_lt2
  have hexp_inv_div : Real.exp (-1) / t > Real.exp 1 := by
    have ht_inv : t⁻¹ = Real.log (α + 2) := by dsimp [t]; rw [one_div, inv_inv]
    rw [div_eq_mul_inv, ht_inv, Real.exp_neg]
    have hN_exp : Real.exp 2 ≤ Real.exp (1 + (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hgt : Real.exp 2 < Real.log (α + 2) := lt_of_le_of_lt hN_exp hlog_gt_exp
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [h2] at hgt
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    calc (Real.exp 1)⁻¹ * Real.log (α + 2)
        > (Real.exp 1)⁻¹ * (Real.exp 1 * Real.exp 1) :=
          mul_lt_mul_of_pos_left hgt (inv_pos.mpr he_pos)
      _ = Real.exp 1 := by field_simp [he_pos.ne']
  have he1_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hfull_gt1 : 1 < (N : ℝ) ^ s * (3 : ℝ) ^ (-s) * ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
    have htail_gt : Real.exp 1 < ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
      have h1 : Real.exp (-1) / t < (m : ℝ) ^ (-t) / t := by
        rw [← hα2_eq]
        exact div_lt_div_of_pos_right hpow_gt ht_pos
      have htail_ge' : (m : ℝ) ^ (-t) / t ≤ ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s) := by
        rw [← h2s_sub]; exact htail_ge
      exact hexp_inv_div.trans (h1.trans_le htail_ge')
    have hNs3 : (1 : ℝ) / 2 < (N : ℝ) ^ s * (3 : ℝ) ^ (-s) := by nlinarith
    calc (1 : ℝ) = (1 / 2) * 2 := by norm_num
      _ < ((N : ℝ) ^ s * (3 : ℝ) ^ (-s)) * Real.exp 1 := by
          exact mul_lt_mul' hNs3.le he1_gt2 (by positivity) (by positivity)
      _ < (N : ℝ) ^ s * (3 : ℝ) ^ (-s) * ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s) :=
          mul_lt_mul_of_pos_left htail_gt (by positivity)
  have hsumm_j := (tsum_rpow_tail_le_integral hm_ge_2 hs_gt).1
  have htend_part :
      Tendsto (fun K : ℕ ↦
          (N : ℝ) ^ s * (3 : ℝ) ^ (-s) * ∑ j ∈ Finset.range K, ((m + j : ℕ) : ℝ) ^ (-2 * s))
        atTop (nhds ((N : ℝ) ^ s * (3 : ℝ) ^ (-s) * ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-2 * s))) :=
    (hsumm_j.hasSum.tendsto_sum_nat).const_mul ((N : ℝ) ^ s * (3 : ℝ) ^ (-s))
  obtain ⟨K, hK_lt⟩ := (htend_part.eventually (lt_mem_nhds hfull_gt1)).exists
  have hK_pos : 1 ≤ K := by
    rcases eq_or_ne K 0 with rfl | hne
    · simp at hK_lt
      linarith
    · omega
  let β : ℕ := m + (K - 1)
  have hmβ : m ≤ β := by omega
  have hsum_Icc_ge :
      1 ≤ (N : ℝ) ^ s * (3 : ℝ) ^ (-s) * ∑ k ∈ Finset.Icc m β, (k : ℝ) ^ (-2 * s) := by
    have hsum_eq : ∑ j ∈ Finset.range K, ((m + j : ℕ) : ℝ) ^ (-2 * s) =
        ∑ k ∈ Finset.Icc m β, (k : ℝ) ^ (-2 * s) := by
      refine Finset.sum_bij (fun j _ ↦ m + j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ heq; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [← hsum_eq]
    exact hK_lt.le
  -- Apply generalized Lemma 4.1 on `digitRangeSet N m β`.
  have hdim_range : ENNReal.ofReal s ≤ dimH (digitRangeSet N m β) := by
    refine le_dimH_digitRangeSet_of_sum_rpow_ge hN hm_ge_N hmβ ⟨hs_pos, hs_lt1⟩ fun n w hw ↦ ?_
    have hw_ge : ∀ i, N ≤ w i := fun i ↦ hm_ge_N.trans (hw i).1
    have hpar_pos : 0 < Metric.diam (fundamentalInterval N w) ^ s :=
      Real.rpow_pos_of_pos (diam_fundamentalInterval_pos hN hw_ge) s
    have hchild_ge : ∀ k ∈ Finset.Icc m β,
        Metric.diam (fundamentalInterval N w) ^ s * ((N : ℝ) ^ s * (3 : ℝ) ^ (-s) *
          (k : ℝ) ^ (-2 * s)) ≤
        Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s := by
      intro k hk
      have hkN : N ≤ k := hm_ge_N.trans (Finset.mem_Icc.mp hk).1
      have hrat := (fundamentalInterval_diam_ratio_bounds hN hw_ge hkN).1
      have hpar_d := diam_fundamentalInterval_pos hN hw_ge
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (hN.trans hkN)
      have hdiam_child : ((N : ℝ) / (3 * (k : ℝ) ^ 2)) * Metric.diam (fundamentalInterval N w) ≤
          Metric.diam (fundamentalInterval N (Fin.snoc w k)) := (le_div_iff₀ hpar_d).mp hrat
      have hrpow_child := Real.rpow_le_rpow (by positivity) hdiam_child hs_pos.le
      rw [Real.mul_rpow (by positivity) hpar_d.le,
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le,
        Nat.cast_ofNat, mul_comm (2 : ℝ) s] at hrpow_child
      rw [mul_comm s 2] at hrpow_child
      have heq_term :
          Metric.diam (fundamentalInterval N w) ^ s *
            ((N : ℝ) ^ s * (3 : ℝ) ^ (-s) * (k : ℝ) ^ (-2 * s)) =
          (N : ℝ) ^ s / ((3 : ℝ) ^ s * (k : ℝ) ^ (2 * s)) *
            Metric.diam (fundamentalInterval N w) ^ s := by
        rw [Real.rpow_neg (by norm_num), show (-2 * s : ℝ) = -(2 * s) by ring,
          Real.rpow_neg hk_pos.le]
        ring
      exact heq_term.le.trans hrpow_child
    calc Metric.diam (fundamentalInterval N w) ^ s
        = Metric.diam (fundamentalInterval N w) ^ s * 1 := (mul_one _).symm
      _ ≤ Metric.diam (fundamentalInterval N w) ^ s *
            ((N : ℝ) ^ s * (3 : ℝ) ^ (-s) * ∑ k ∈ Finset.Icc m β, (k : ℝ) ^ (-2 * s)) :=
          mul_le_mul_of_nonneg_left hsum_Icc_ge hpar_pos.le
      _ = ∑ k ∈ Finset.Icc m β, Metric.diam (fundamentalInterval N w) ^ s *
            ((N : ℝ) ^ s * (3 : ℝ) ^ (-s) * (k : ℝ) ^ (-2 * s)) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc m β, Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s :=
          Finset.sum_le_sum hchild_ge
  have hsub_F : digitRangeSet N m β ⊆ uniformLargeDigitsSet N α := by
    intro x hx
    rcases mem_digitRangeSet_iff.mp hx with ⟨hx01, hirr, hdig⟩
    exact mem_uniformLargeDigitsSet_iff.mpr ⟨hx01, hirr, fun n hn ↦
      hm_ge_α.trans (by exact_mod_cast (hdig n hn).1)⟩
  exact hdim_range.trans (dimH_mono hsub_F)

/-! ### Theorem 1.2 / Corollary 5.3: Good-type Theorem and Asymptotic Limit -/

/-- Theorem 1.2 / Corollary 5.3 (bounds): for every integer `N ≥ 1` and
real `α ≥ N` satisfying `Real.exp (1 + N) < Real.log (α - 1)`,
`1/2 + 1/(2 log(α + 2)) ≤ dimH (uniformLargeDigitsSet N α)` and
`dimH (uniformLargeDigitsSet N α) ≤ 1/2 + log(log(α - 1))/(2 log(α - 1))`. -/
theorem dimH_uniformLargeDigitsSet_bounds {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hαN : (N : ℝ) ≤ α)
    (hα : Real.exp (1 + (N : ℝ)) < Real.log (α - 1)) :
    ENNReal.ofReal (1 / 2 + 1 / (2 * Real.log (α + 2))) ≤
        dimH (uniformLargeDigitsSet N α) ∧
      dimH (uniformLargeDigitsSet N α) ≤
        ENNReal.ofReal (1 / 2 + Real.log (Real.log (α - 1)) / (2 * Real.log (α - 1))) :=
  ⟨lower_bound_dimH_uniformLargeDigitsSet hN hαN hα,
   upper_bound_dimH_uniformLargeDigitsSet hN hαN hα⟩

/-- Theorem 1.2 (`\label{thm:Good2N}`, asymptotic limit): for every integer `N ≥ 1`,
`dimH (uniformLargeDigitsSet N α) → 1 / 2` as `α → ∞`. -/
theorem tendsto_dimH_uniformLargeDigitsSet {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun α : ℝ ↦ dimH (uniformLargeDigitsSet N α)) atTop (nhds (1 / 2 : ℝ≥0∞)) := by
  have htend_log_a : Tendsto (fun α : ℝ ↦ Real.log (α - 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have htend_lo_real :
      Tendsto (fun α : ℝ ↦ 1 / 2 + 1 / (2 * Real.log (α + 2))) atTop (nhds (1 / 2)) := by
    have hlog2 : Tendsto (fun α : ℝ ↦ 2 * Real.log (α + 2)) atTop atTop :=
      (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_id)).const_mul_atTop' zero_lt_two
    have hinv : Tendsto (fun α : ℝ ↦ 1 / (2 * Real.log (α + 2))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog2
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have htend_hi_real :
      Tendsto (fun α : ℝ ↦ 1 / 2 + Real.log (Real.log (α - 1)) / (2 * Real.log (α - 1)))
        atTop (nhds (1 / 2)) := by
    have hdiv : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (nhds 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hcomp := (hdiv.comp htend_log_a).const_mul (1 / 2 : ℝ)
    have h0 : Tendsto (fun α : ℝ ↦ Real.log (Real.log (α - 1)) / (2 * Real.log (α - 1)))
        atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hcomp
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have h12_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp [one_div]
  have htend_lo := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_lo_real)
  have htend_hi := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_hi_real)
  rw [h12_eq] at htend_lo htend_hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (N : ℝ),
      htend_log_a.eventually_gt_atTop (Real.exp (1 + (N : ℝ)))] with α hαN hα
    exact lower_bound_dimH_uniformLargeDigitsSet hN hαN hα
  · filter_upwards [eventually_ge_atTop (N : ℝ),
      htend_log_a.eventually_gt_atTop (Real.exp (1 + (N : ℝ)))] with α hαN hα
    exact upper_bound_dimH_uniformLargeDigitsSet hN hαN hα

/-! ### Exact Hausdorff dimension of `growingDigitsSet N` (`dimH F_N = 1/2`) -/

/-- Exact Hausdorff dimension of the growing-digits set (Abstract & Section 1): for every
integer `N ≥ 1`, `dimH (growingDigitsSet N) = 1 / 2`. -/
theorem dimH_growingDigitsSet {N : ℕ} (hN : 1 ≤ N) :
    dimH (growingDigitsSet N) = (1 / 2 : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · -- Upper bound: for every `α`, `F_N ⊆ ⋃ k, (T_N^[k])⁻¹' F_{α,N}` and each preimage is
    -- covered by countably many 1-Lipschitz Möbius images of `F_{α,N}`.
    have hle_α : ∀ α : ℝ, (N : ℝ) ≤ α → Real.exp (1 + (N : ℝ)) < Real.log (α - 1) →
        dimH (growingDigitsSet N) ≤ dimH (uniformLargeDigitsSet N α) := by
      intro α _hαN _hα
      let ι := Σ k : ℕ, {w : Fin k → ℕ // ∀ i, N ≤ w i}
      have : ∀ k : ℕ, Countable {w : Fin k → ℕ // ∀ i, N ≤ w i} :=
        fun k ↦ Subtype.countable
      have hsub_union : growingDigitsSet N ⊆
          ⋃ p : ι, nExpansionMobius N (extendWord p.2.1) p.1 '' uniformLargeDigitsSet N α := by
        intro x hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp
          (growingDigitsSet_subset_iUnion_preimage_uniformLargeDigitsSet hN α hx)
        rcases mem_growingDigitsSet_iff.mp hx with ⟨hx01, hirr, -⟩
        let w : Fin k → ℕ := fun i ↦ nExpansionDigit N (i.1 + 1) x
        have hw : ∀ i, N ≤ w i := fun i ↦ le_nExpansionDigit hN (Nat.succ_pos i.1) hx01 hirr
        refine Set.mem_iUnion.mpr ⟨⟨k, ⟨w, hw⟩⟩, (nExpansionMap N)^[k] x, hk, ?_⟩
        exact (eq_nExpansionMobius_iterate (ε := extendWord w) (n := k) hN hx01 hirr fun i hi ↦ by
          rw [extendWord_of_lt w hi]).symm
      have hdim_u :
          dimH (⋃ p : ι, nExpansionMobius N (extendWord p.2.1) p.1 '' uniformLargeDigitsSet N α) ≤
            dimH (uniformLargeDigitsSet N α) := by
        rw [dimH_iUnion]
        refine iSup_le fun p ↦ ?_
        have hsub_Icc : uniformLargeDigitsSet N α ⊆ Set.Icc 0 1 :=
          fun y hy ↦ Set.Ioo_subset_Icc_self (mem_uniformLargeDigitsSet_iff.mp hy).1
        have hlip := (lipschitzOnWith_nExpansionMobius hN p.2.2).mono hsub_Icc
        exact hlip.dimH_image_le
      exact (dimH_mono hsub_union).trans hdim_u
    have hlog_gt : Tendsto (fun α : ℝ ↦ Real.log (α - 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have hev : ∀ᶠ α : ℝ in atTop,
        dimH (growingDigitsSet N) ≤ dimH (uniformLargeDigitsSet N α) := by
      filter_upwards [eventually_ge_atTop (N : ℝ),
        hlog_gt.eventually_gt_atTop (Real.exp (1 + (N : ℝ)))] with α hαN hα
      exact hle_α α hαN hα
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_dimH_uniformLargeDigitsSet hN) hev
  · -- Lower bound via CantorGap: embed the Cantor tree with level-`k` alphabet
    -- `m k = 2^(k + 1) * N` and digits `d k j = m k + 2 * j`, so `ε_n → ∞` along all branches
    -- and every exponent `s < 1/2` satisfies the Frostman gap condition.
    let m : ℕ → ℕ := fun k ↦ 2 ^ (k + 1) * N
    have hm_pos : ∀ k, 0 < m k := fun k ↦ by dsimp [m]; positivity
    have hm_ge2 : ∀ k, 2 ≤ m k := fun k ↦ by
      have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
      dsimp [m]; nlinarith
    let digitAt : ∀ k, Fin (m k) → ℕ := fun k j ↦ m k + 2 * j.1
    have hdigit_ge_N : ∀ k j, N ≤ digitAt k j := fun k j ↦ by
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      dsimp [digitAt, m]; nlinarith
    have hdigit_ge_pow : ∀ k j, 2 ^ (k + 1) * N ≤ digitAt k j := fun k j ↦ by
      dsimp [digitAt, m]; omega
    have hdigit_lt : ∀ k j, digitAt k j + 1 ≤ 3 * m k := fun k j ↦ by
      dsimp [digitAt, m]; omega
    let prefWord : ∀ k : ℕ, (∀ j : ℕ, Fin (m j)) → (Fin k → ℕ) :=
      fun k ω i ↦ digitAt i.1 (ω i.1)
    have hpref_ge_N : ∀ k ω i, N ≤ prefWord k ω i := fun k ω i ↦ hdigit_ge_N i.1 (ω i.1)
    let a : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ :=
      fun k ω ↦ fundamentalIntervalLeft N (prefWord k ω)
    let b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ :=
      fun k ω ↦ fundamentalIntervalRight N (prefWord k ω)
    let ε : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range (k + 1), (1 : ℝ) / (27 * (m j : ℝ) ^ 2)
    have hle : ∀ k ω, a k ω ≤ b k ω := fun k ω ↦
      (fundamentalIntervalLeft_lt_right hN (hpref_ge_N k ω)).le
    have hpref_snoc : ∀ k ω,
        prefWord (k + 1) ω = Fin.snoc (prefWord k ω) (digitAt k (ω k)) := by
      intro k ω; ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [prefWord]
      · simp [prefWord, Fin.snoc_castSucc]
    have ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω := fun k ω ↦ by
      dsimp [a]; rw [hpref_snoc]
      exact fundamentalIntervalLeft_le_snoc hN (hpref_ge_N k ω) (hdigit_ge_N k (ω k))
    have hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω := fun k ω ↦ by
      dsimp [b]; rw [hpref_snoc]
      exact fundamentalIntervalRight_snoc_le hN (hpref_ge_N k ω) (hdigit_ge_N k (ω k))
    have ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω' := by
      intro k ω ω' h
      have hw : prefWord k ω = prefWord k ω' := by ext i; dsimp [prefWord]; rw [h i.1 i.2]
      dsimp [a]; rw [hw]
    have hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω' := by
      intro k ω ω' h
      have hw : prefWord k ω = prefWord k ω' := by ext i; dsimp [prefWord]; rw [h i.1 i.2]
      dsimp [b]; rw [hw]
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ Finset.prod_pos fun j _ ↦ by
      have hm_r : (0 : ℝ) < (m j : ℝ) := Nat.cast_pos.mpr (hm_pos j)
      positivity
    have hε_anti : ∀ k, ε (k + 1) ≤ ε k := fun k ↦ by
      dsimp [ε]
      rw [Finset.prod_range_succ]
      have hm_r : (1 : ℝ) ≤ (m (k + 1) : ℝ) := by exact_mod_cast hm_pos (k + 1)
      have hfac_le : (1 : ℝ) / (27 * (m (k + 1) : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      exact mul_le_of_le_one_right (hε_pos k).le hfac_le
    -- Diameter lower bound along branches: `∏_{j < k} 1/(27 (m j)^2) ≤ |I_k(w)|`.
    have hdiam_lb : ∀ k ω,
        ∏ j ∈ Finset.range k, (1 : ℝ) / (27 * (m j : ℝ) ^ 2) ≤
          Metric.diam (fundamentalInterval N (prefWord k ω)) := by
      intro k ω
      induction k with
      | zero =>
        rw [Finset.prod_range_zero, diam_fundamentalInterval_zero hN]
      | succ k ih =>
        rw [Finset.prod_range_succ, hpref_snoc]
        have hrat := (fundamentalInterval_diam_ratio_bounds hN (hpref_ge_N k ω)
          (hdigit_ge_N k (ω k))).1
        have hdp := diam_fundamentalInterval_pos hN (hpref_ge_N k ω)
        have hmul := (le_div_iff₀ hdp).mp hrat
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hdk_pos : (0 : ℝ) < (digitAt k (ω k) : ℝ) :=
          by exact_mod_cast (hN.trans (hdigit_ge_N k (ω k)))
        have hdk_le : (digitAt k (ω k) : ℝ) ≤ 3 * (m k : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_succ _) (hdigit_lt k (ω k)))
        have hfac : (1 : ℝ) / (27 * (m k : ℝ) ^ 2) ≤
            (N : ℝ) / (3 * (digitAt k (ω k) : ℝ) ^ 2) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc (∏ j ∈ Finset.range k, (1 : ℝ) / (27 * (m j : ℝ) ^ 2)) *
                (1 / (27 * (m k : ℝ) ^ 2))
            ≤ Metric.diam (fundamentalInterval N (prefWord k ω)) *
                ((N : ℝ) / (3 * (digitAt k (ω k) : ℝ) ^ 2)) :=
              mul_le_mul ih hfac (by positivity) hdp.le
          _ ≤ Metric.diam (fundamentalInterval N (Fin.snoc (prefWord k ω) (digitAt k (ω k)))) := by
              linarith
    have hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
        ∀ x ∈ Set.Icc (a (k + 1) ω) (b (k + 1) ω),
          ∀ y ∈ Set.Icc (a (k + 1) ω') (b (k + 1) ω'), ε k ≤ |x - y| := by
      intro k ω ω' hagree hne x hx y hy
      have hw_eq : prefWord k ω = prefWord k ω' := by
        ext i; dsimp [prefWord]; exact congrArg (digitAt i.1) (hagree i.1 i.2)
      have hx' : x ∈ fundamentalIntervalClosed N (Fin.snoc (prefWord k ω) (digitAt k (ω k))) := by
        rw [fundamentalIntervalClosed_def, ← hpref_snoc]
        exact hx
      have hy' : y ∈ fundamentalIntervalClosed N (Fin.snoc (prefWord k ω) (digitAt k (ω' k))) := by
        rw [fundamentalIntervalClosed_def, hw_eq, ← hpref_snoc]
        exact hy
      have hne_val : (ω k).1 ≠ (ω' k).1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have h2 : digitAt k (ω k) + 2 ≤ digitAt k (ω' k) := by dsimp [digitAt]; omega
        have hgap := fundamentalIntervalClosed_sep_of_add_two_le hN (hpref_ge_N k ω)
          (hdigit_ge_N k (ω k)) h2 hx' hy'
        have hrat := (fundamentalInterval_diam_ratio_bounds hN (hpref_ge_N k ω)
          (by exact (hdigit_ge_N k (ω k)).trans (Nat.le_succ _))).1
        have hdp := diam_fundamentalInterval_pos hN (hpref_ge_N k ω)
        have hd1_pos : (0 : ℝ) < ((digitAt k (ω k) + 1 : ℕ) : ℝ) := by positivity
        have hd1_le : ((digitAt k (ω k) + 1 : ℕ) : ℝ) ≤ 3 * (m k : ℝ) := by
          exact_mod_cast hdigit_lt k (ω k)
        have hfac : (1 : ℝ) / (27 * (m k : ℝ) ^ 2) ≤
            (N : ℝ) / (3 * ((digitAt k (ω k) + 1 : ℕ) : ℝ) ^ 2) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hmul_rat :
            Metric.diam (fundamentalInterval N (prefWord k ω)) *
                ((N : ℝ) / (3 * ((digitAt k (ω k) + 1 : ℕ) : ℝ) ^ 2)) ≤
              Metric.diam (fundamentalInterval N
                (Fin.snoc (prefWord k ω) (digitAt k (ω k) + 1))) := by
          have h := (le_div_iff₀ hdp).mp hrat
          linarith
        have hle_ep : ε k ≤
            Metric.diam (fundamentalInterval N
              (Fin.snoc (prefWord k ω) (digitAt k (ω k) + 1))) := by
          dsimp [ε]; rw [Finset.prod_range_succ]
          calc (∏ j ∈ Finset.range k, (1 : ℝ) / (27 * (m j : ℝ) ^ 2)) *
                  (1 / (27 * (m k : ℝ) ^ 2))
              ≤ Metric.diam (fundamentalInterval N (prefWord k ω)) *
                  ((N : ℝ) / (3 * ((digitAt k (ω k) + 1 : ℕ) : ℝ) ^ 2)) :=
                mul_le_mul (hdiam_lb k ω) hfac (by positivity) hdp.le
            _ ≤ Metric.diam (fundamentalInterval N
                  (Fin.snoc (prefWord k ω) (digitAt k (ω k) + 1))) := hmul_rat
        exact hle_ep.trans hgap
      · have h2 : digitAt k (ω' k) + 2 ≤ digitAt k (ω k) := by dsimp [digitAt]; omega
        have hgap := fundamentalIntervalClosed_sep_of_add_two_le hN (hpref_ge_N k ω)
          (hdigit_ge_N k (ω' k)) h2 hy' hx'
        have hrat := (fundamentalInterval_diam_ratio_bounds hN (hpref_ge_N k ω)
          (by exact (hdigit_ge_N k (ω' k)).trans (Nat.le_succ _))).1
        have hdp := diam_fundamentalInterval_pos hN (hpref_ge_N k ω)
        have hd1_pos : (0 : ℝ) < ((digitAt k (ω' k) + 1 : ℕ) : ℝ) := by positivity
        have hd1_le : ((digitAt k (ω' k) + 1 : ℕ) : ℝ) ≤ 3 * (m k : ℝ) := by
          exact_mod_cast hdigit_lt k (ω' k)
        have hfac : (1 : ℝ) / (27 * (m k : ℝ) ^ 2) ≤
            (N : ℝ) / (3 * ((digitAt k (ω' k) + 1 : ℕ) : ℝ) ^ 2) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hmul_rat :
            Metric.diam (fundamentalInterval N (prefWord k ω)) *
                ((N : ℝ) / (3 * ((digitAt k (ω' k) + 1 : ℕ) : ℝ) ^ 2)) ≤
              Metric.diam (fundamentalInterval N
                (Fin.snoc (prefWord k ω) (digitAt k (ω' k) + 1))) := by
          have h := (le_div_iff₀ hdp).mp hrat
          linarith
        have hle_ep : ε k ≤
            Metric.diam (fundamentalInterval N
              (Fin.snoc (prefWord k ω) (digitAt k (ω' k) + 1))) := by
          dsimp [ε]; rw [Finset.prod_range_succ]
          calc (∏ j ∈ Finset.range k, (1 : ℝ) / (27 * (m j : ℝ) ^ 2)) *
                  (1 / (27 * (m k : ℝ) ^ 2))
              ≤ Metric.diam (fundamentalInterval N (prefWord k ω)) *
                  ((N : ℝ) / (3 * ((digitAt k (ω' k) + 1 : ℕ) : ℝ) ^ 2)) :=
                mul_le_mul (hdiam_lb k ω) hfac (by positivity) hdp.le
            _ ≤ Metric.diam (fundamentalInterval N
                  (Fin.snoc (prefWord k ω) (digitAt k (ω' k) + 1))) := hmul_rat
        rw [abs_sub_comm] at hgap
        exact hle_ep.trans hgap
    have hmem_FN : ∀ ω x, (∀ k, x ∈ Set.Icc (a k ω) (b k ω)) → x ∈ growingDigitsSet N := by
      intro ω x hx
      let ω_nat : ℕ → ℕ := fun i ↦ digitAt i (ω i)
      have hω_ge : ∀ i, N ≤ ω_nat i := fun i ↦ hdigit_ge_N i (ω i)
      have hx_eq : x = digitSeqToReal N ω_nat := by
        refine digitSeqToReal_eq_of_mem_closed hN hω_ge fun n ↦ ?_
        have hpref_eq : (fun i : Fin n ↦ ω_nat i.1) = prefWord n ω := rfl
        rw [hpref_eq, fundamentalIntervalClosed_def]
        exact hx n
      rw [hx_eq]
      obtain ⟨hx01, hirr, hdig⟩ := digitSeqToReal_spec hN hω_ge
      refine mem_growingDigitsSet_iff.mpr ⟨hx01, hirr, ?_⟩
      rw [tendsto_atTop_atTop]
      intro C
      obtain ⟨K, hK⟩ := exists_nat_gt C
      refine ⟨K + 1, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [hdig k]
      have hpow_ge : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
      have h1 : K ≤ k + 1 := by omega
      have h2 : (K : ℝ) ≤ ((digitAt k (ω k) : ℕ) : ℝ) := by
        exact_mod_cast h1.trans (hpow_ge.trans (by
          calc 2 ^ (k + 1) = 2 ^ (k + 1) * 1 := (mul_one _).symm
            _ ≤ 2 ^ (k + 1) * N := Nat.mul_le_mul_left _ hN
            _ ≤ digitAt k (ω k) := hdigit_ge_pow k (ω k)))
      linarith
    -- For every `s < 1 / 2` (with `0 < s`), show `ENNReal.ofReal s ≤ dimH (growingDigitsSet N)`.
    refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    have hx_ne : x ≠ ⊤ := (hx.trans (by simp : (1 / 2 : ℝ≥0∞) < ⊤)).ne
    have h12_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp [one_div]
    have hx_lt : x.toReal < 1 / 2 := by
      rw [← h12_eq, ← ENNReal.ofReal_toReal hx_ne] at hx
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hx
    let s : ℝ := max (1 / 4) x.toReal
    have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs_lt : s < 1 / 2 := max_lt (by norm_num) hx_lt
    have hs_ev : ∀ᶠ k in atTop,
        (1 : ℝ) ≤ (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε k) ^ s := by
      have hquad : ∃ K₀ : ℕ, ∀ k ≥ K₀,
          6 * (k + 1 : ℝ) + Real.logb 2 (N : ℝ) ≤ (1 - 2 * s) * (k * (k + 1) / 2 : ℝ) := by
        have hc_pos : 0 < 1 - 2 * s := by linarith
        have htend_lin : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        obtain ⟨K1, hK1⟩ := eventually_atTop.mp (htend_lin.eventually_ge_atTop
          ((12 + 2 * (6 + max 0 (Real.logb 2 (N : ℝ)))) / (1 - 2 * s)))
        refine ⟨max K1 1, fun k hk ↦ ?_⟩
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right K1 1) hk
        have hk_K1 : (12 + 2 * (6 + max 0 (Real.logb 2 (N : ℝ)))) / (1 - 2 * s) ≤ (k : ℝ) :=
          hK1 k (le_trans (le_max_left K1 1) hk)
        have hmul := (div_le_iff₀ hc_pos).mp hk_K1
        have hsq : (12 + 2 * (6 + max 0 (Real.logb 2 (N : ℝ)))) ≤ (1 - 2 * s) * (k : ℝ) := by
          linarith
        have hmul_k : (12 + 2 * (6 + max 0 (Real.logb 2 (N : ℝ)))) * (k : ℝ) ≤
            (1 - 2 * s) * (k : ℝ) * (k : ℝ) := by
          nlinarith
        have hstep1 : 6 * ((k : ℝ) + 1) + Real.logb 2 (N : ℝ) ≤
            6 * (k : ℝ) + (6 + max 0 (Real.logb 2 (N : ℝ))) * (k : ℝ) := by
          have hm0 : 0 ≤ max 0 (Real.logb 2 (N : ℝ)) := le_max_left _ _
          nlinarith [le_max_right (0 : ℝ) (Real.logb 2 (N : ℝ))]
        nlinarith
      obtain ⟨K₀, hK₀⟩ := hquad
      refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
      set P : ℝ := ∏ j ∈ Finset.range k, (m j : ℝ)
      have hP_ge : (2 : ℝ) ^ (k * (k + 1) / 2 : ℕ) ≤ P := by
        have h2p : (2 : ℝ) ^ (k * (k + 1) / 2 : ℕ) =
            ∏ j ∈ Finset.range k, (2 : ℝ) ^ (j + 1) := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          have hsum2 : ∀ r : ℕ, 2 * ∑ j ∈ Finset.range r, (j + 1) = r * (r + 1) := fun r ↦ by
            induction r with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
          rw [← hsum2 k, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [h2p]
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        dsimp [m]; push_cast
        exact le_mul_of_one_le_right (by positivity) hN1
      have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hm_pos j)
      have hprod_id :
          (m k : ℝ) * ε k = (27 ^ (k + 1) * (m k : ℝ) * P ^ 2)⁻¹ := by
        dsimp [ε, P]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, one_pow]
        have hsq_prod :
            ∏ j ∈ Finset.range (k + 1), (27 : ℝ) * (m j : ℝ) ^ 2 =
              27 ^ (k + 1) * ((∏ j ∈ Finset.range k, (m j : ℝ)) ^ 2 * (m k : ℝ) ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Finset.prod_range_succ, Finset.prod_pow]
        rw [hsq_prod]
        have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm_pos k)
        field_simp [hmk_pos.ne', hP_pos.ne']
      have hrpow_eq :
          P * ((m k : ℝ) * ε k) ^ s =
            P ^ (1 - 2 * s) / (27 ^ (k + 1) * (m k : ℝ)) ^ s := by
        rw [hprod_id, Real.inv_rpow (by positivity), ← div_eq_mul_inv,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast P 2, ← Real.rpow_mul hP_pos.le, Nat.cast_ofNat, mul_comm (2 : ℝ) s,
          mul_comm s (2 : ℝ)]
        have hP_sub : P / P ^ (2 * s) = P ^ (1 - 2 * s) := by
          rw [Real.rpow_sub hP_pos, Real.rpow_one]
        rw [← div_div, div_right_comm, hP_sub]
      rw [hrpow_eq, le_div_iff₀ (by positivity), one_mul]
      have hnum_le : (27 ^ (k + 1) * (m k : ℝ)) ^ s ≤
          (2 : ℝ) ^ (6 * ((k : ℝ) + 1) + Real.logb 2 (N : ℝ)) := by
        have hm_eq : (27 : ℝ) ^ (k + 1) * (m k : ℝ) = (54 : ℝ) ^ (k + 1) * (N : ℝ) := by
          dsimp [m]; push_cast
          have h54 : (54 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (27 : ℝ) ^ (k + 1) := by
            rw [← mul_pow]; norm_num
          rw [h54]; ring
        have h54_le : (54 : ℝ) ^ (k + 1) * (N : ℝ) ≤
            (2 : ℝ) ^ (6 * ((k : ℝ) + 1) + Real.logb 2 (N : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
            (by exact_mod_cast hN),
            show (6 : ℝ) * ((k : ℝ) + 1) = (6 * (k + 1) : ℕ) by push_cast; ring,
            Real.rpow_natCast, show (2 : ℝ) ^ (6 * (k + 1)) = ((2 : ℝ) ^ 6) ^ (k + 1) by
              rw [← pow_mul, mul_comm]]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
            (by positivity)
        have hbase_ge1 : 1 ≤ (27 : ℝ) ^ (k + 1) * (m k : ℝ) := by
          have hm1 : (1 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm_pos k
          nlinarith [one_le_pow₀ (n := k + 1) (show (1 : ℝ) ≤ 27 by norm_num)]
        calc ((27 : ℝ) ^ (k + 1) * (m k : ℝ)) ^ s
            ≤ ((27 : ℝ) ^ (k + 1) * (m k : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by linarith)
          _ = (27 : ℝ) ^ (k + 1) * (m k : ℝ) := Real.rpow_one _
          _ = (54 : ℝ) ^ (k + 1) * (N : ℝ) := hm_eq
          _ ≤ (2 : ℝ) ^ (6 * ((k : ℝ) + 1) + Real.logb 2 (N : ℝ)) := h54_le
      have hden_ge :
          (2 : ℝ) ^ ((1 - 2 * s) * (k * (k + 1) / 2 : ℝ)) ≤ P ^ (1 - 2 * s) := by
        have hcast : ((k * (k + 1) / 2 : ℕ) : ℝ) = ((k : ℝ) * ((k : ℝ) + 1) / 2) := by
          have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
          rcases heven with ⟨q, hq⟩
          have hq_r : (k : ℝ) * ((k : ℝ) + 1) = 2 * (q : ℝ) := by exact_mod_cast hq
          rw [hq, Nat.mul_div_cancel_left _ (by norm_num), hq_r]
          ring
        calc (2 : ℝ) ^ ((1 - 2 * s) * (k * (k + 1) / 2 : ℝ))
            = ((2 : ℝ) ^ ((k * (k + 1) / 2 : ℕ) : ℝ)) ^ (1 - 2 * s) := by
              rw [← Real.rpow_mul (by norm_num), hcast, mul_comm]
          _ = ((2 : ℝ) ^ (k * (k + 1) / 2 : ℕ)) ^ (1 - 2 * s) := by rw [Real.rpow_natCast]
          _ ≤ P ^ (1 - 2 * s) := Real.rpow_le_rpow (by positivity) hP_ge (by linarith)
      have hexp_le :
          (2 : ℝ) ^ (6 * ((k : ℝ) + 1) + Real.logb 2 (N : ℝ)) ≤
            (2 : ℝ) ^ ((1 - 2 * s) * (k * (k + 1) / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (hK₀ k hk)
      exact hnum_le.trans (hexp_le.trans hden_ge)
    have hdim_s := MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps hm_ge2 hle ha_mono hb_anti
      ha_dep hb_dep hε_pos hε_anti hsep hmem_FN hs_ev
    have hx_le_s : x ≤ ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_toReal hx_ne]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    exact hx_le_s.trans hdim_s

/-! ### Counterexample to `\eqref{eq:final-cond-lower}` (Steps 4–5 of Theorem 5.2) -/

/-- Counterexample to `\eqref{eq:final-cond-lower}` (Section 5, Steps 4–5 of Theorem 5.2,
lines 959 and 976–979): for `N = 1` and `α = 1620`, the hypothesis `exp(1 + 1) < log(1620 - 1)`
holds (`exp 2 < log 1619`), yet with `t = 1 / log 1622` and `s = (1 + t) / 2`, the half-tail
bound `(N : ℝ)^s * 3^(-s) * α^(-t) / (2 * t) < 1` fails `\eqref{eq:final-cond-lower}`. -/
theorem not_half_tail_ineq_one_1620 :
    Real.exp (1 + ((1 : ℕ) : ℝ)) < Real.log ((1620 : ℝ) - 1) ∧
      let t : ℝ := 1 / Real.log ((1620 : ℝ) + 2)
      let s : ℝ := 1 / 2 + t / 2
      ((1 : ℕ) : ℝ) ^ s * (3 : ℝ) ^ (-s) * (1620 : ℝ) ^ (-t) / (2 * t) < 1 := by
  have hexp1_lt : Real.exp 1 < 2718281829 / 1000000000 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp1_gt : (271828 / 100000 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp2_lt : Real.exp 2 < 7 + 389057 / 1000000 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    have hsq : (Real.exp 1) ^ 2 < (2718281829 / 1000000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
    linarith [show (2718281829 / 1000000000 : ℝ) ^ 2 < 7 + 389057 / 1000000 by norm_num]
  have hexp7_lt : Real.exp 7 < 1097 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h7 : (Real.exp 1) ^ 7 < (2718281829 / 1000000000 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
    linarith [show (2718281829 / 1000000000 : ℝ) ^ 7 < 1097 by norm_num]
  have hexp7_gt : (1095 : ℝ) < Real.exp 7 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h7 : (271828 / 100000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hexp1_gt (by norm_num) (by norm_num)
    linarith [show (1095 : ℝ) < (271828 / 100000 : ℝ) ^ 7 by norm_num]
  have hlog_1619 : Real.exp (1 + ((1 : ℕ) : ℝ)) < Real.log ((1620 : ℝ) - 1) := by
    rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.lt_log_iff_exp_lt (by norm_num)]
    set r : ℝ := 389057 / 1000000
    have hr_nn : 0 ≤ r := by positivity
    have hr_le : |r| ≤ 1 := by rw [abs_of_nonneg hr_nn]; norm_num [r]
    have hbd := Real.exp_bound hr_le (by norm_num : 0 < 5)
    have hsub := (abs_sub_le_iff.mp hbd).1
    have hsum5 : (∑ m ∈ Finset.range 5, r ^ m / (m.factorial : ℝ)) =
        1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hexp_r : Real.exp r < 14756 / 10000 := by
      have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hsum5, abs_of_nonneg hr_nn, hfac] at hsub
      dsimp [r] at hsub ⊢
      linarith
    have hexp_split : Real.exp (7 + r) = Real.exp 7 * Real.exp r := Real.exp_add 7 r
    calc Real.exp (Real.exp 2)
        < Real.exp (7 + r) := Real.exp_lt_exp.mpr hexp2_lt
      _ = Real.exp 7 * Real.exp r := hexp_split
      _ < 1097 * (14756 / 10000) := by
          exact mul_lt_mul hexp7_lt hexp_r.le (Real.exp_pos r) (by norm_num)
      _ < (1620 : ℝ) - 1 := by norm_num
  refine ⟨hlog_1619, ?_⟩
  set t : ℝ := 1 / Real.log ((1620 : ℝ) + 2)
  set s : ℝ := 1 / 2 + t / 2
  have h1622_lt : (1620 : ℝ) + 2 < Real.exp (7 + 4 / 10) := by
    rw [Real.exp_add]
    have h04 : (1 + (4 / 10 : ℝ) + (4 / 10 : ℝ) ^ 2 / 2 + (4 / 10 : ℝ) ^ 3 / 6) ≤
        Real.exp (4 / 10) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (4 / 10 : ℝ)) (by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hprod : (1095 : ℝ) * (1 + 4 / 10 + (4 / 10 : ℝ) ^ 2 / 2 + (4 / 10 : ℝ) ^ 3 / 6) <
        Real.exp 7 * Real.exp (4 / 10) :=
      mul_lt_mul_of_nonneg_of_pos hexp7_gt h04 (by positivity) (by positivity)
    linarith [show (1620 : ℝ) + 2 <
        1095 * (1 + 4 / 10 + (4 / 10 : ℝ) ^ 2 / 2 + (4 / 10 : ℝ) ^ 3 / 6) by norm_num]
  have hlog1622_lt : Real.log ((1620 : ℝ) + 2) < 74 / 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [h1622_lt]
  have hlog1622_pos : 0 < Real.log ((1620 : ℝ) + 2) := Real.log_pos (by norm_num)
  have hlog1620_gt : (7 : ℝ) < Real.log 1620 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith
  have ht_pos : 0 < t := div_pos zero_lt_one hlog1622_pos
  have ht_mul_gt : 35 / 37 < t * Real.log 1620 := by
    dsimp [t]; rw [one_div_mul_eq_div, lt_div_iff₀ hlog1622_pos]
    nlinarith
  have h1620_rpow_lt : (1620 : ℝ) ^ (-t) < 37 ^ 2 * 2 / (37 ^ 2 * 2 + 70 * 37 + 35 ^ 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_neg, Real.exp_neg, mul_comm (Real.log 1620) t]
    have hexp_ge : 1 + (35 / 37 : ℝ) + (35 / 37 : ℝ) ^ 2 / 2 < Real.exp (t * Real.log 1620) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (35 / 37 : ℝ)) (by norm_num) 3
      have hsum_eq : ∑ i ∈ Finset.range 3, (35 / 37 : ℝ) ^ i / (i.factorial : ℝ) =
          1 + (35 / 37 : ℝ) + (35 / 37 : ℝ) ^ 2 / 2 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hexp_inc : Real.exp (35 / 37 : ℝ) < Real.exp (t * Real.log 1620) :=
        Real.exp_lt_exp.mpr ht_mul_gt
      linarith
    have hpos_lhs : 0 < 1 + (35 / 37 : ℝ) + (35 / 37 : ℝ) ^ 2 / 2 := by positivity
    rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    have heq_f : (37 : ℝ) ^ 2 * 2 / (37 ^ 2 * 2 + 70 * 37 + 35 ^ 2) *
        (1 + (35 / 37 : ℝ) + (35 / 37 : ℝ) ^ 2 / 2) = 1 := by norm_num
    have hmul : (37 : ℝ) ^ 2 * 2 / (37 ^ 2 * 2 + 70 * 37 + 35 ^ 2) *
          (1 + (35 / 37 : ℝ) + (35 / 37 : ℝ) ^ 2 / 2) <
        (37 : ℝ) ^ 2 * 2 / (37 ^ 2 * 2 + 70 * 37 + 35 ^ 2) * Real.exp (t * Real.log 1620) :=
      mul_lt_mul_of_pos_left hexp_ge (by positivity)
    linarith [heq_f, mul_comm (Real.exp (t * Real.log 1620))
      ((37 : ℝ) ^ 2 * 2 / (37 ^ 2 * 2 + 70 * 37 + 35 ^ 2))]
  have h3_neg_lt : (3 : ℝ) ^ (-s) < 10 / 17 := by
    have h3s_gt : (17 : ℝ) / 10 < (3 : ℝ) ^ s := by
      have h12_lt : (17 / 10 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := by
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [← Real.rpow_natCast (3 ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hs_gt : 1 / 2 < s := by dsimp [s]; linarith
      exact h12_lt.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs_gt)
    rw [Real.rpow_neg (by norm_num), inv_lt_iff_one_lt_mul₀ (Real.rpow_pos_of_pos (by norm_num) s)]
    linarith
  have hinv2t_lt : (2 * t)⁻¹ < 37 / 10 := by
    dsimp [t]; rw [one_div, mul_inv, inv_inv]
    linarith
  dsimp only
  have h1s : ((1 : ℕ) : ℝ) ^ s = 1 := by simp
  rw [h1s, one_mul, div_eq_mul_inv]
  have hprod_lt : (3 : ℝ) ^ (-s) * (1620 : ℝ) ^ (-t) * (2 * t)⁻¹ <
      (10 / 17) * (37 ^ 2 * 2 / (37 ^ 2 * 2 + 70 * 37 + 35 ^ 2)) * (37 / 10) := by
    have h12 : (3 : ℝ) ^ (-s) * (1620 : ℝ) ^ (-t) <
        (10 / 17) * (37 ^ 2 * 2 / (37 ^ 2 * 2 + 70 * 37 + 35 ^ 2)) :=
      mul_lt_mul'' h3_neg_lt h1620_rpow_lt (by positivity) (by positivity)
    exact mul_lt_mul'' h12 hinv2t_lt (by positivity) (by positivity)
  linarith [show (10 / 17 : ℝ) * (37 ^ 2 * 2 / (37 ^ 2 * 2 + 70 * 37 + 35 ^ 2)) * (37 / 10) < 1 by
    norm_num]

end Papers.arxiv_2603_27635

end
