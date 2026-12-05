module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14314.Foundations

import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2602_14314.ConclusionAlgebra

/-!
# Section 5 Infinite-`q`-Pochhammer `q`-Series Identity

This module formalizes under standard Lean axioms the Section 5 infinite-`q`-Pochhammer
`q`-series identity of John M. Campbell's paper *"The construction of $q$-analogues via
$_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`), building on the finite
rational identity `finite_q_series_identity` and Cauchy-weight machinery in
`Papers/arxiv_2602_14314/ConclusionAlgebra.lean` (while the Section 2 `q → 1` limit bridges and
Section 5 classical `2π / √3` series live in `Papers/arxiv_2602_14314/ConclusionLimits.lean`):

1. **Summability and Tannery dominated-convergence limit (`tendsto_lhs1Fin`,
   `tendsto_prefactor_mul_lhs2Fin`, `tendsto_rhsFin`)**: passes the finite identity
   `finite_q_series_identity` at `x = 3` to the `n → ∞` limit for `q ≠ 0`, `‖q‖ < 1`,
   `‖q / 3‖ < 1`, and `∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0`.
2. **Main infinite-`q`-Pochhammer identities**:
   `summable_conclusion_q_series_lhs`, `summable_conclusion_q_series_rhs`,
   `conclusion_q_series_normed` (over any complete normed field `𝕜` of characteristic `0`),
   `conclusion_q_series` (over `[RCLike 𝕜]`), `conclusion_q_series_real` (`0 < q < 1`), and
   `conclusion_q_series_of_norm_lt_third` (`0 < ‖q‖ < 1 / 3`).

## Main declarations

* `Papers.arxiv_2602_14314.rhsTermInf`, `Papers.arxiv_2602_14314.rhsTermInf_def`.
* `Papers.arxiv_2602_14314.summable_conclusion_q_series_lhs`,
  `Papers.arxiv_2602_14314.summable_conclusion_q_series_rhs`.
* `Papers.arxiv_2602_14314.conclusion_q_series_normed`,
  `Papers.arxiv_2602_14314.conclusion_q_series`,
  `Papers.arxiv_2602_14314.conclusion_q_series_real`,
  `Papers.arxiv_2602_14314.conclusion_q_series_of_norm_lt_third`.

## Source correspondence

* `qaccelerateV238.tex`:
  - Section 5 (lines 1607--1615): `rhsTermInf`, `summable_conclusion_q_series_lhs`,
    `summable_conclusion_q_series_rhs`, `conclusion_q_series_normed`, `conclusion_q_series`,
    `conclusion_q_series_real`, `conclusion_q_series_of_norm_lt_third`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

section ConclusionQSeriesLimits

private lemma qPochhammerInf_neg_two_mul_add_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammerInf (q ^ (-(2 * (n : ℤ)) + 1)) (q ^ 2) =
      (-1 : 𝕜) ^ n * q ^ (-(n ^ 2 : ℤ)) *
        TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammerInf q (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ (-(2 * ((n + 1 : ℕ) : ℤ)) + 1))
    have hexp1 : q ^ (-(2 * ((n + 1 : ℕ) : ℤ)) + 1) * q ^ 2 = q ^ (-(2 * (n : ℤ)) + 1) := by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hexp2 : -(2 * ((n + 1 : ℕ) : ℤ)) + 1 = -(2 * (n : ℤ) + 1) := by push_cast; ring
    have hfac : 1 - q ^ (-(2 * (n : ℤ) + 1)) =
        -(q ^ (-(2 * (n : ℤ) + 1))) * (1 - q ^ (2 * n + 1)) := by
      rw [neg_mul, mul_sub, mul_one, ← zpow_natCast q (2 * n + 1), ← zpow_add₀ hq0,
        show -(2 * (n : ℤ) + 1) + ((2 * n + 1 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
      ring
    have hexp3 : -(2 * (n : ℤ) + 1) + -(n ^ 2 : ℤ) = -(((n + 1 : ℕ) : ℤ) ^ 2) := by
      push_cast; ring
    rw [hexp1, ih] at hshift
    rw [hshift, hexp2, hfac, pow_succ', qPochhammer_odd_succ, ← pow_succ']
    calc
      -(q ^ (-(2 * (n : ℤ) + 1))) * (1 - q ^ (2 * n + 1)) *
          ((-1 : 𝕜) ^ n * q ^ (-(n ^ 2 : ℤ)) *
            TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammerInf q (q ^ 2))
          = ((-1 : 𝕜) ^ n * -1) * (q ^ (-(2 * (n : ℤ) + 1)) * q ^ (-(n ^ 2 : ℤ))) *
              (TauCeti.qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1))) *
              TauCeti.qPochhammerInf q (q ^ 2) := by ring
      _ = _ := by rw [← zpow_add₀ hq0, hexp3]; ring

private lemma norm_qPochhammer_ge_of_ne_zero {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, a * q ^ k ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, δ ≤ ‖TauCeti.qPochhammer a q m‖ := by
  have hlim : Tendsto (fun k : ℕ ↦ ‖a‖ * ‖q‖ ^ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have htail_pos : ∀ j : ℕ, 0 < 1 - ‖a‖ * ‖q‖ ^ (K + j) := fun j ↦ by
    linarith [hK (K + j) (Nat.le_add_right K j)]
  have htail_nonneg : ∀ j : ℕ, 0 ≤ -Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j)) := fun j ↦
    neg_nonneg.mpr (Real.log_nonpos (htail_pos j).le
      (by linarith [show 0 ≤ ‖a‖ * ‖q‖ ^ (K + j) by positivity]))
  have htail : Summable (fun j : ℕ ↦ -Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j))) := by
    have hgeom : Summable (fun j : ℕ ↦ ‖a‖ * ‖q‖ ^ (K + j)) := by
      have heq : (fun j : ℕ ↦ ‖a‖ * ‖q‖ ^ (K + j)) = fun j ↦ (‖a‖ * ‖q‖ ^ K) * ‖q‖ ^ j := by
        ext j; rw [pow_add]; ring
      rw [heq]; exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
    refine Summable.of_nonneg_of_le htail_nonneg (fun j ↦ ?_) (hgeom.mul_left 2)
    have hlt : ‖a‖ * ‖q‖ ^ (K + j) < 1 / 2 := hK (K + j) (Nat.le_add_right K j)
    have hinv : (1 - ‖a‖ * ‖q‖ ^ (K + j))⁻¹ ≤ 1 + 2 * (‖a‖ * ‖q‖ ^ (K + j)) := by
      rw [inv_le_iff_one_le_mul₀ (htail_pos j)]
      nlinarith [show 0 ≤ ‖a‖ * ‖q‖ ^ (K + j) by positivity]
    calc
      -Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j)) = Real.log ((1 - ‖a‖ * ‖q‖ ^ (K + j))⁻¹) :=
          (Real.log_inv _).symm
      _ ≤ (1 - ‖a‖ * ‖q‖ ^ (K + j))⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr (htail_pos j))
      _ ≤ 2 * (‖a‖ * ‖q‖ ^ (K + j)) := by linarith
  let tailLb : ℝ := Real.exp (-∑' j : ℕ, -Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j)))
  have htail_le : ∀ d : ℕ, tailLb ≤ ∏ j ∈ range d, (1 - ‖a‖ * ‖q‖ ^ (K + j)) := fun d ↦ by
    have hsum_le : ∑ j ∈ range d, -Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j)) ≤
        ∑' j : ℕ, -Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j)) :=
      htail.sum_le_tsum (range d) fun j _ ↦ htail_nonneg j
    calc tailLb ≤ Real.exp (-∑ j ∈ range d, -Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j))) :=
          Real.exp_le_exp.mpr (neg_le_neg hsum_le)
      _ = Real.exp (∑ j ∈ range d, Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j))) := by
          rw [← sum_neg_distrib]; simp_rw [neg_neg]
      _ = ∏ j ∈ range d, Real.exp (Real.log (1 - ‖a‖ * ‖q‖ ^ (K + j))) := Real.exp_sum _ _
      _ = ∏ j ∈ range d, (1 - ‖a‖ * ‖q‖ ^ (K + j)) :=
          prod_congr rfl fun j _ ↦ Real.exp_log (htail_pos j)
  let headMin : ℝ :=
    (range (K + 1)).inf' (⟨0, mem_range.mpr (Nat.succ_pos K)⟩) fun r ↦ ‖TauCeti.qPochhammer a q r‖
  have hhead_pos : 0 < headMin := (lt_inf'_iff (s := range (K + 1)) _).mpr fun r _ ↦
    norm_pos_iff.mpr (TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ ha k)
  refine ⟨headMin * min 1 tailLb, mul_pos hhead_pos (lt_min one_pos (Real.exp_pos _)), fun m ↦ ?_⟩
  rcases le_or_gt m K with hmK | hKm
  · exact (mul_le_of_le_one_right hhead_pos.le (min_le_left _ _)).trans
      (inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hmK)))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKm.le
    rw [TauCeti.qPochhammer_add, norm_mul]
    have hK_ge : headMin ≤ ‖TauCeti.qPochhammer a q K‖ :=
      inf'_le _ (mem_range.mpr (Nat.lt_succ_self K))
    have hd_ge : tailLb ≤ ‖TauCeti.qPochhammer (a * q ^ K) q d‖ := by
      refine (htail_le d).trans ?_
      rw [TauCeti.qPochhammer_def, norm_prod]
      refine Finset.prod_le_prod₀ (fun j _ ↦ (htail_pos j).le) (fun j _ ↦ ?_)
      calc 1 - ‖a‖ * ‖q‖ ^ (K + j) = ‖(1 : 𝕜)‖ - ‖(a * q ^ K) * q ^ j‖ := by
            rw [norm_one, norm_mul, norm_mul, norm_pow, norm_pow, pow_add]; ring
        _ ≤ ‖1 - (a * q ^ K) * q ^ j‖ := norm_sub_norm_le _ _
    exact mul_le_mul hK_ge ((min_le_right 1 tailLb).trans hd_ge)
      (le_min zero_le_one (Real.exp_pos _).le) (norm_nonneg _)

private lemma norm_mul_qSq_pow_lt_one {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (hq2 : ‖q ^ 2‖ < 1) (ha : ‖a‖ < 1) (k : ℕ) : a * (q ^ 2) ^ k ≠ 1 := fun hk ↦ by
  have hlt : ‖a * (q ^ 2) ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a)
      (pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le)).trans_lt ha
  rw [hk, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma neg_three_mul_qSq_ne_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (h3q : ∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0) (k : ℕ) : (-3 * q) * (q ^ 2) ^ k ≠ 1 :=
  fun hk ↦ h3q k <| by
    rw [← pow_mul, show (-3 * q) * q ^ (2 * k) = -(3 * q ^ (2 * k + 1)) by
      rw [pow_succ']; ring] at hk
    linear_combination -hk

private lemma neg_q_div_three_qSq_ne_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq2 : ‖q ^ 2‖ < 1) (hq3 : ‖q / 3‖ < 1) (k : ℕ) : (-q / 3) * (q ^ 2) ^ k ≠ 1 :=
  norm_mul_qSq_pow_lt_one hq2 (by rwa [neg_div, norm_neg]) k

private lemma summable_norm_qSq_div_three {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1) :
    Summable fun k : ℕ ↦ ‖q ^ (k * (k + 1)) / (3 : 𝕜) ^ k‖ := by
  have hle : ∀ k : ℕ, ‖q ^ (k * (k + 1)) / (3 : 𝕜) ^ k‖ ≤ ‖q / 3‖ ^ k := fun k ↦ by
    rw [norm_div, norm_pow, norm_pow, norm_div, div_pow]
    have hk_le : ‖q‖ ^ (k * (k + 1)) ≤ ‖q‖ ^ k := by
      rcases eq_or_ne q 0 with rfl | hq0
      · cases k <;> simp
      · exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
          (Nat.le_mul_of_pos_right k (Nat.succ_pos k))
    exact div_le_div_of_nonneg_right hk_le (by positivity)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    (summable_geometric_of_lt_one (norm_nonneg _) hq3)

private lemma tendsto_lhs1Fin {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1) :
    Tendsto (fun n : ℕ ↦ lhs1Fin q (3 : 𝕜) n) atTop
      (𝓝 ((∑' k : ℕ, q ^ (k * (k + 1)) / (3 : 𝕜) ^ k) /
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨δ, hδ, hP_lb⟩ := norm_qPochhammer_ge_of_ne_zero hq2 (norm_mul_qSq_pow_lt_one hq2 hq)
  let f : ℕ → ℕ → 𝕜 := fun n k ↦ if k < n then
      q ^ (k * (k + 1)) * (3 : 𝕜)⁻¹ ^ k /
        (TauCeti.qPochhammer q (q ^ 2) (n - k) * TauCeti.qPochhammer q (q ^ 2) (n + k + 1))
    else 0
  let g : ℕ → 𝕜 := fun k ↦
    q ^ (k * (k + 1)) / (3 : 𝕜) ^ k / TauCeti.qPochhammerInf q (q ^ 2) ^ 2
  have hbound : Summable fun k : ℕ ↦ δ⁻¹ ^ 2 * ‖q ^ (k * (k + 1)) / (3 : 𝕜) ^ k‖ :=
    (summable_norm_qSq_div_three hq hq3).mul_left (δ⁻¹ ^ 2)
  have hlim_k : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ f n k) atTop (𝓝 (g k)) := fun k ↦ by
    have hP1 := (TauCeti.tendsto_qPochhammer hq2 q).comp (tendsto_sub_atTop_nat k)
    have hP2 := (TauCeti.tendsto_qPochhammer hq2 q).comp (tendsto_add_atTop_nat (k + 1))
    have hinf0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
    have hdiv : Tendsto (fun n : ℕ ↦ q ^ (k * (k + 1)) * (3 : 𝕜)⁻¹ ^ k /
          (TauCeti.qPochhammer q (q ^ 2) (n - k) * TauCeti.qPochhammer q (q ^ 2) (n + k + 1)))
        atTop (𝓝 (g k)) := by
      have h : Tendsto (fun n : ℕ ↦ q ^ (k * (k + 1)) * (3 : 𝕜)⁻¹ ^ k /
            (TauCeti.qPochhammer q (q ^ 2) (n - k) * TauCeti.qPochhammer q (q ^ 2) (n + k + 1)))
          atTop (𝓝 (q ^ (k * (k + 1)) * (3 : 𝕜)⁻¹ ^ k /
            (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2)))) :=
        tendsto_const_nhds.div (hP1.mul hP2) (mul_ne_zero hinf0 hinf0)
      simpa only [g, sq, inv_pow, div_eq_mul_inv] using h
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)]
  have hdom : ∀ n k : ℕ, ‖f n k‖ ≤ δ⁻¹ ^ 2 * ‖q ^ (k * (k + 1)) / (3 : 𝕜) ^ k‖ := fun n k ↦ by
    dsimp only [f]; split_ifs with hkn
    · have hinv : (‖TauCeti.qPochhammer q (q ^ 2) (n - k)‖ *
          ‖TauCeti.qPochhammer q (q ^ 2) (n + k + 1)‖)⁻¹ ≤ δ⁻¹ ^ 2 := by
        rw [inv_pow]
        exact inv_anti₀ (by positivity) (by nlinarith [hδ, hP_lb (n - k), hP_lb (n + k + 1)])
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, inv_pow, norm_div, norm_pow,
        norm_pow, div_eq_mul_inv (‖q‖ ^ (k * (k + 1))), div_eq_mul_inv, mul_comm (δ⁻¹ ^ 2)]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    · rw [norm_zero]; positivity
  have htann := tendsto_tsum_of_dominated_convergence hbound hlim_k (Eventually.of_forall hdom)
  have hlhs_eq : ∀ n : ℕ, lhs1Fin q (3 : 𝕜) n = ∑' k : ℕ, f n k := fun n ↦ by
    have hsum_supp : (∑ k ∈ range n, f n k) = lhs1Fin q (3 : 𝕜) n := by
      rw [lhs1Fin_def]; refine sum_congr rfl fun k hk ↦ ?_
      dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ (h (mem_range.mp hk)).elim]
    rw [← hsum_supp]
    exact (tsum_eq_sum (s := range n) fun k hk ↦ by
      dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ (hk (mem_range.mpr h)).elim]).symm
  have hrhs_eq : (∑' k : ℕ, g k) =
      (∑' k : ℕ, q ^ (k * (k + 1)) / (3 : 𝕜) ^ k) / TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
    simp only [g, tsum_div_const]
  simpa only [← hlhs_eq, hrhs_eq] using htann

private lemma summable_norm_pfTerm {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1) :
    Summable fun r : ℕ ↦ ‖pfTerm q (3 : 𝕜) r‖ := by
  have hle : ∀ r : ℕ, ‖pfTerm q (3 : 𝕜) r‖ ≤ (1 - ‖q‖)⁻¹ * ‖q / 3‖ ^ r := fun r ↦ by
    have hden : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * r + 1)‖ := by
      have hpow : ‖q ^ (2 * r + 1)‖ ≤ ‖q‖ := by
        rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
      calc 1 - ‖q‖ ≤ ‖(1 : 𝕜)‖ - ‖q ^ (2 * r + 1)‖ := by rw [norm_one]; linarith
        _ ≤ ‖1 - q ^ (2 * r + 1)‖ := norm_sub_norm_le _ _
    rw [pfTerm_def, norm_div, norm_pow, neg_div, norm_neg, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.mpr hq) hden) (by positivity)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    ((summable_geometric_of_lt_one (norm_nonneg (q / 3)) hq3).mul_left _)

private lemma tendsto_prefactor_mul_lhs2Fin {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1)
    (h3q : ∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0) :
    Tendsto (fun n : ℕ ↦
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) /
          (TauCeti.qPochhammer (-3 * q) (q ^ 2) n * TauCeti.qPochhammer (-q / 3) (q ^ 2) n) *
          lhs2Fin q (3 : 𝕜) n)
      atTop (𝓝 (∑' r : ℕ, pfTerm q (3 : 𝕜) r)) := by
  have h3 : (3 : 𝕜) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hpf_norm := summable_norm_pfTerm hq hq3
  set S2 : ℕ → 𝕜 := fun j ↦ ∑' r : ℕ, pfTerm q (3 : 𝕜) (r + j)
  have hS_decomp : ∀ j : ℕ, (∑ r ∈ range j, pfTerm q (3 : 𝕜) r) = S2 0 - S2 j := fun j ↦ by
    have hs := hpf_norm.of_norm.sum_add_tsum_nat_add j
    have h0 : S2 0 = ∑' r : ℕ, pfTerm q (3 : 𝕜) r := by simp [S2]
    rw [h0]; exact eq_sub_of_add_eq hs
  have hS2_bound : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ j : ℕ, ‖S2 j‖ ≤ C2 * ‖q / 3‖ ^ j := by
    let C1 : ℝ := (1 - ‖q‖)⁻¹ * (1 - ‖q / 3‖)⁻¹
    refine ⟨C1, by positivity, fun j ↦ ?_⟩
    have htail_norm : Summable fun r : ℕ ↦ ‖pfTerm q (3 : 𝕜) (r + j)‖ :=
      (summable_nat_add_iff j).mpr hpf_norm
    have hterm_le : ∀ r : ℕ, ‖pfTerm q (3 : 𝕜) (r + j)‖ ≤
        (1 - ‖q‖)⁻¹ * ‖q / 3‖ ^ j * ‖q / 3‖ ^ r := fun r ↦ by
      have hden : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * (r + j) + 1)‖ := by
        have hpow : ‖q ^ (2 * (r + j) + 1)‖ ≤ ‖q‖ := by
          rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
        calc 1 - ‖q‖ ≤ ‖(1 : 𝕜)‖ - ‖q ^ (2 * (r + j) + 1)‖ := by rw [norm_one]; linarith
          _ ≤ ‖1 - q ^ (2 * (r + j) + 1)‖ := norm_sub_norm_le _ _
      rw [pfTerm_def, norm_div, norm_pow, neg_div, norm_neg, pow_add, div_eq_mul_inv]
      calc ‖q / 3‖ ^ r * ‖q / 3‖ ^ j * ‖1 - q ^ (2 * (r + j) + 1)‖⁻¹
          ≤ ‖q / 3‖ ^ r * ‖q / 3‖ ^ j * (1 - ‖q‖)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr hq) hden) (by positivity)
        _ = (1 - ‖q‖)⁻¹ * ‖q / 3‖ ^ j * ‖q / 3‖ ^ r := by ring
    calc ‖S2 j‖ ≤ ∑' r : ℕ, ‖pfTerm q (3 : 𝕜) (r + j)‖ := norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' r : ℕ, ((1 - ‖q‖)⁻¹ * ‖q / 3‖ ^ j) * ‖q / 3‖ ^ r :=
            htail_norm.tsum_le_tsum hterm_le
              ((summable_geometric_of_lt_one (norm_nonneg _) hq3).mul_left _)
      _ = C1 * ‖q / 3‖ ^ j := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hq3]; dsimp only [C1]; ring
  obtain ⟨C2, hC2, hS2_le⟩ := hS2_bound
  have hQ_ne : ∀ m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) m ≠ 0 := fun m ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ norm_mul_qSq_pow_lt_one hq2 hq2 k
  have hxq_ne : ∀ n : ℕ, TauCeti.qPochhammer (-3 * q) (q ^ 2) n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ neg_three_mul_qSq_ne_one h3q k
  have hqx_ne : ∀ n : ℕ, TauCeti.qPochhammer (-q / 3) (q ^ 2) n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ neg_q_div_three_qSq_ne_one hq2 hq3 k
  obtain ⟨δQ, hδQ, hQ_lb⟩ :=
    norm_qPochhammer_ge_of_ne_zero hq2 (norm_mul_qSq_pow_lt_one hq2 hq2)
  obtain ⟨δ3, hδ3, h3_lb⟩ :=
    norm_qPochhammer_ge_of_ne_zero hq2 (neg_three_mul_qSq_ne_one h3q)
  obtain ⟨δt, hδt, ht_lb⟩ :=
    norm_qPochhammer_ge_of_ne_zero hq2 (neg_q_div_three_qSq_ne_one hq2 hq3)
  let Cp : ℝ := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) * (δ3⁻¹ * δt⁻¹)
  let R : ℕ → 𝕜 := fun n ↦
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) /
      (TauCeti.qPochhammer (-3 * q) (q ^ 2) n * TauCeti.qPochhammer (-q / 3) (q ^ 2) n) *
      ∑ j ∈ range (2 * n + 1), cauchyWeight q (3 : 𝕜) n j * S2 j
  have heq : ∀ n : ℕ,
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) /
          (TauCeti.qPochhammer (-3 * q) (q ^ 2) n * TauCeti.qPochhammer (-q / 3) (q ^ 2) n) *
          lhs2Fin q (3 : 𝕜) n =
        S2 0 - R n := fun n ↦ by
    rw [lhs2Fin_def]
    have h1 : (∑ j ∈ range (2 * n + 1), cauchyWeight q (3 : 𝕜) n j *
          ∑ r ∈ range j, pfTerm q (3 : 𝕜) r) =
        S2 0 * (∑ j ∈ range (2 * n + 1), cauchyWeight q (3 : 𝕜) n j) -
          ∑ j ∈ range (2 * n + 1), cauchyWeight q (3 : 𝕜) n j * S2 j := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [hS_decomp j]; ring
    rw [h1, sum_cauchyWeight hq0 h3 n (hQ_ne (2 * n)), mul_sub]
    have hcan : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) /
          (TauCeti.qPochhammer (-3 * q) (q ^ 2) n * TauCeti.qPochhammer (-q / 3) (q ^ 2) n) *
          (S2 0 * (TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
            TauCeti.qPochhammer (-q / 3) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n))) = S2 0 := by
      have ha := hQ_ne (2 * n); have hb := hxq_ne n; have hc := hqx_ne n
      generalize TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) = PQ at ha ⊢
      generalize TauCeti.qPochhammer (-3 * q) (q ^ 2) n = P3 at hb ⊢
      generalize TauCeti.qPochhammer (-q / 3) (q ^ 2) n = Pt at hc ⊢
      field_simp [ha, hb, hc]
    rw [hcan]
  have hR_bound : ∀ n : ℕ, ‖R n‖ ≤
      Cp * δQ⁻¹ ^ 2 * C2 * ∑ j ∈ range (2 * n + 1), ‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) *
        ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) * ‖q / 3‖ ^ j := fun n ↦ by
    have hpre : ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) /
        (TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
          TauCeti.qPochhammer (-q / 3) (q ^ 2) n)‖ ≤ Cp := by
      rw [norm_div, norm_mul, div_eq_mul_inv, mul_inv]
      exact mul_le_mul (QCalculus.norm_qPochhammer_le_exp (q ^ 2) hq2 (2 * n))
        (mul_le_mul (inv_anti₀ hδ3 (h3_lb n)) (inv_anti₀ hδt (ht_lb n)) (by positivity)
          (by positivity)) (by positivity) (by positivity)
    have hsum_le : ‖∑ j ∈ range (2 * n + 1), cauchyWeight q (3 : 𝕜) n j * S2 j‖ ≤
        δQ⁻¹ ^ 2 * C2 * ∑ j ∈ range (2 * n + 1), ‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) *
          ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) * ‖q / 3‖ ^ j := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, cauchyWeight_def, norm_div, norm_mul, norm_mul, norm_pow, norm_zpow,
        div_eq_mul_inv]
      have hQinv : (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) j‖ *
          ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - j)‖)⁻¹ ≤ δQ⁻¹ ^ 2 := by
        rw [inv_pow]
        exact inv_anti₀ (by positivity) (by nlinarith [hδQ, hQ_lb j, hQ_lb (2 * n - j)])
      calc ‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) * ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) *
            (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) j‖ *
              ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n - j)‖)⁻¹ * ‖S2 j‖
          ≤ ‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) * ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) * δQ⁻¹ ^ 2 *
              (C2 * ‖q / 3‖ ^ j) := by gcongr; exact hS2_le j
        _ = δQ⁻¹ ^ 2 * C2 * (‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) * ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) *
              ‖q / 3‖ ^ j) := by ring
    dsimp only [R]; rw [norm_mul]
    exact (mul_le_mul hpre hsum_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm_simp : ∀ n j : ℕ, ‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) *
      ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) * ‖q / 3‖ ^ j ≤ ‖q / 3‖ ^ n := fun n j ↦ by
    have h3_pos : 0 < ‖(3 : 𝕜)‖ := norm_pos_iff.mpr h3
    rw [norm_div, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]
    have h3eq : ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) * (‖(3 : 𝕜)‖ ^ j)⁻¹ = (‖(3 : 𝕜)‖ ^ n)⁻¹ := by
      rw [← zpow_natCast ‖(3 : 𝕜)‖ j, ← zpow_neg, ← zpow_add₀ h3_pos.ne',
        show ((j : ℤ) - n) + -(j : ℤ) = -(n : ℤ) by ring, zpow_neg, zpow_natCast]
    have hq_ge : n ≤ ((n : ℤ) - j).natAbs ^ 2 + j := by
      rcases le_or_gt j n with hjn | hnj
      · have hd : ((n : ℤ) - j).natAbs = n - j := by omega
        have hn_j : n - j ≤ (n - j) ^ 2 := Nat.le_self_pow (by norm_num) (n - j)
        rw [hd]; omega
      · have hd : ((n : ℤ) - j).natAbs = j - n := by omega
        rw [hd]; omega
    calc
      ‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) * ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) *
          (‖q‖ ^ j * (‖(3 : 𝕜)‖ ^ j)⁻¹)
          = (‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) * ‖q‖ ^ j) *
              (‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) * (‖(3 : 𝕜)‖ ^ j)⁻¹) := by ring
      _ = ‖q‖ ^ ((((n : ℤ) - j).natAbs ^ 2) + j) * (‖(3 : 𝕜)‖ ^ n)⁻¹ := by rw [← pow_add, h3eq]
      _ ≤ ‖q‖ ^ n * (‖(3 : 𝕜)‖ ^ n)⁻¹ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg q) hq.le hq_ge)
              (by positivity)
  have hR_le : ∀ n : ℕ, ‖R n‖ ≤ Cp * δQ⁻¹ ^ 2 * C2 * ((2 * n + 1 : ℕ) : ℝ) * ‖q / 3‖ ^ n :=
    fun n ↦ by
      have hsum_le : (∑ j ∈ range (2 * n + 1),
          ‖q‖ ^ (((n : ℤ) - j).natAbs ^ 2) * ‖(3 : 𝕜)‖ ^ ((j : ℤ) - n) * ‖q / 3‖ ^ j) ≤
          ((2 * n + 1 : ℕ) : ℝ) * ‖q / 3‖ ^ n := by
        calc (∑ j ∈ range (2 * n + 1), _) ≤ ∑ _ ∈ range (2 * n + 1), ‖q / 3‖ ^ n :=
              sum_le_sum fun j _ ↦ hterm_simp n j
          _ = ((2 * n + 1 : ℕ) : ℝ) * ‖q / 3‖ ^ n := by rw [sum_const, card_range, nsmul_eq_mul]
      calc ‖R n‖ ≤ Cp * δQ⁻¹ ^ 2 * C2 * (((2 * n + 1 : ℕ) : ℝ) * ‖q / 3‖ ^ n) :=
            (hR_bound n).trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        _ = Cp * δQ⁻¹ ^ 2 * C2 * ((2 * n + 1 : ℕ) : ℝ) * ‖q / 3‖ ^ n := by ring
  have hlin_tendsto : Tendsto (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ) * ‖q / 3‖ ^ n) atTop (𝓝 0) := by
    let g : ℕ → ℝ := fun n ↦ ((2 * n + 1 : ℕ) : ℝ) * ‖q / 3‖ ^ n
    have hsum_g : Summable g := by
      by_cases hq_zero : ‖q / 3‖ = 0
      · refine (summable_nat_add_iff 1).mp ?_
        simpa only [g, hq_zero, zero_pow (Nat.succ_ne_zero _), mul_zero] using summable_zero
      · refine summable_of_ratio_norm_eventually_le (r := (‖q / 3‖ + 1) / 2) (by linarith) ?_
        have h1 : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 1) + 1) / (2 * (n : ℝ) + 1)) atTop
            (𝓝 1) := by
          have heq : (fun n : ℕ ↦ (2 * ((n : ℝ) + 1) + 1) / (2 * (n : ℝ) + 1)) =
              fun n : ℕ ↦ 1 + 2 / (2 * (n : ℝ) + 1) := by
            ext n; have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [this]; ring
          rw [heq]
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
              tendsto_const_nhds))
        have hlim_ratio :
            Tendsto (fun n : ℕ ↦ ((2 * ((n : ℝ) + 1) + 1) / (2 * n + 1)) * ‖q / 3‖)
              atTop (𝓝 ‖q / 3‖) := by simpa only [one_mul] using h1.mul_const _
        filter_upwards [hlim_ratio.eventually (gt_mem_nhds (by linarith :
          ‖q / 3‖ < (‖q / 3‖ + 1) / 2))] with n hn
        have hgn : 0 ≤ g n := by dsimp only [g]; positivity
        have hgn1 : 0 ≤ g (n + 1) := by dsimp only [g]; positivity
        rw [Real.norm_of_nonneg hgn1, Real.norm_of_nonneg hgn]
        dsimp only [g]; push_cast
        have h2n1 : (0 : ℝ) < 2 * n + 1 := by positivity
        calc (2 * ((n : ℝ) + 1) + 1) * ‖q / 3‖ ^ (n + 1)
            = ((2 * ((n : ℝ) + 1) + 1) / (2 * n + 1) * ‖q / 3‖) *
                ((2 * n + 1) * ‖q / 3‖ ^ n) := by rw [pow_succ]; field_simp [h2n1.ne']
          _ ≤ (‖q / 3‖ + 1) / 2 * ((2 * n + 1) * ‖q / 3‖ ^ n) :=
              mul_le_mul_of_nonneg_right hn.le (by positivity)
    exact hsum_g.tendsto_atTop_zero
  have hR_zero : Tendsto R atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [sub_zero] using hR_le n)
      (by simpa only [mul_zero] using
        (hlin_tendsto.const_mul (Cp * δQ⁻¹ ^ 2 * C2)).congr (fun n ↦ (mul_assoc _ _ _).symm))
  have hlim_sub : Tendsto (fun n : ℕ ↦ S2 0 - R n) atTop (𝓝 (S2 0 - 0)) :=
    tendsto_const_nhds.sub hR_zero
  have hS20 : S2 0 = ∑' r : ℕ, pfTerm q (3 : 𝕜) r := by simp [S2]
  rw [sub_zero, hS20] at hlim_sub
  exact hlim_sub.congr fun n ↦ (heq n).symm

/-- Right-hand summand in Section 5 of `arXiv:2602.14314v1`. -/
noncomputable def rhsTermInf {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (n : ℕ) : 𝕜 :=
  -6 * q * (q ^ (2 * n) / ((q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1)) *
    (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
      TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) /
      (TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) *
        TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
        TauCeti.qPochhammer (-q / 3) (q ^ 2) n)))

/-- Unfolding lemma for `rhsTermInf`. -/
theorem rhsTermInf_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (n : ℕ) :
    rhsTermInf q n =
      -6 * q * (q ^ (2 * n) / ((q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) /
          (TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) *
            TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
            TauCeti.qPochhammer (-q / 3) (q ^ 2) n))) := by
  rfl

private lemma norm_qPochhammerInf_pow_le {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq2 : ‖q ^ 2‖ < 1) (m : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ m) (q ^ 2)‖ ≤ 2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := by
  have h1 := TauCeti.norm_qPochhammerInf_le hq2 (q ^ m)
  have hq_le1 : ‖q ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h_tri : ‖1 - q ^ m‖ ≤ 2 := by
    calc ‖1 - q ^ m‖ ≤ ‖(1 : 𝕜)‖ + ‖q ^ m‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hexp : Real.exp (‖q ^ 2‖ * ‖q ^ m‖ / (1 - ‖q ^ 2‖)) ≤
      Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := Real.exp_le_exp.mpr <|
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hq_le1) (sub_pos.mpr hq2).le
  exact h1.trans (mul_le_mul h_tri hexp (Real.exp_pos _).le (by norm_num))

private lemma summable_rhsTermInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1)
    (h3q : ∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0) :
    Summable fun n : ℕ ↦ ‖rhsTermInf q n‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨δ3, hδ3, h3_lb⟩ := norm_qPochhammer_ge_of_ne_zero hq2 (neg_three_mul_qSq_ne_one h3q)
  obtain ⟨δt, hδt, ht_lb⟩ :=
    norm_qPochhammer_ge_of_ne_zero hq2 (neg_q_div_three_qSq_ne_one hq2 hq3)
  obtain ⟨δinf, hδinf, hinf_lb⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      δ ≤ ‖TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2)‖ := by
    have hinf_pos : 0 < ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖ :=
      norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
    let C := ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖ / Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))
    refine ⟨C, div_pos hinf_pos (Real.exp_pos _), fun n ↦ ?_⟩
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) (2 * n)
    have hexp : q ^ 2 * (q ^ 2) ^ (2 * n) = q ^ (4 * n + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hexp] at hfac
    have hle : ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖ ≤
        Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) *
          ‖TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2)‖ := by
      rw [hfac, norm_mul]
      exact mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp (q ^ 2) hq2 (2 * n))
        (norm_nonneg _)
    exact (div_le_iff₀' (Real.exp_pos _)).mpr hle
  have hlim_den : Tendsto (fun n : ℕ ↦ ‖(q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1)‖)
      atTop (𝓝 ‖(3 : 𝕜)‖) := by
    have hq0 : Tendsto (fun n : ℕ ↦ q ^ (2 * n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
        (tendsto_atTop_mono (fun n : ℕ ↦ by omega : ∀ n : ℕ, n ≤ 2 * n + 1) tendsto_id)
    have hlim' : Tendsto (fun n : ℕ ↦ (q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1))
        atTop (𝓝 ((0 + 3) * (3 * 0 + 1))) :=
      (hq0.add tendsto_const_nhds).mul ((tendsto_const_nhds.mul hq0).add tendsto_const_nhds)
    simpa only [zero_add, mul_zero, mul_one] using hlim'.norm
  have h3 : (3 : 𝕜) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)
  have h3_pos : 0 < ‖(3 : 𝕜)‖ := norm_pos_iff.mpr h3
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_den.eventually (lt_mem_nhds (by linarith :
    ‖(3 : 𝕜)‖ / 2 < ‖(3 : 𝕜)‖)))
  let Cnum : ℝ := ‖-6 * q‖ * ((2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))) ^ 2)
  let M : ℝ := Cnum * ((‖(3 : 𝕜)‖ / 2)⁻¹ * (δinf⁻¹ * δ3⁻¹ * δt⁻¹))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left (M * ‖q‖ ^ (2 * N)))
  have hinf1 := norm_qPochhammerInf_pow_le hq hq2 (2 * (N + k) + 1)
  have hinf2 := norm_qPochhammerInf_pow_le hq hq2 (2 * (N + k) + 3)
  have hden_ge := hN (N + k) (Nat.le_add_right N k)
  have hqpow : ‖q‖ ^ (2 * (N + k)) = ‖q‖ ^ (2 * N) * ‖q ^ 2‖ ^ k := by
    rw [norm_pow, ← pow_mul, ← pow_add]; congr 1; omega
  have h_inv1 : (‖q ^ (2 * (N + k) + 1) + 3‖ * ‖3 * q ^ (2 * (N + k) + 1) + 1‖)⁻¹ ≤
      (‖(3 : 𝕜)‖ / 2)⁻¹ := by
    rw [← norm_mul]; exact inv_anti₀ (by positivity) hden_ge.le
  have h_inv2 : (‖TauCeti.qPochhammerInf (q ^ (4 * (N + k) + 2)) (q ^ 2)‖ *
      ‖TauCeti.qPochhammer (-3 * q) (q ^ 2) (N + k)‖ *
      ‖TauCeti.qPochhammer (-q / 3) (q ^ 2) (N + k)‖)⁻¹ ≤ δinf⁻¹ * δ3⁻¹ * δt⁻¹ := by
    rw [mul_inv, mul_inv]
    exact mul_le_mul (mul_le_mul (inv_anti₀ hδinf (hinf_lb (N + k)))
      (inv_anti₀ hδ3 (h3_lb (N + k))) (by positivity) (by positivity))
      (inv_anti₀ hδt (ht_lb (N + k))) (by positivity) (by positivity)
  rw [rhsTermInf_def, Nat.add_comm k N]
  conv_lhs =>
    simp only [norm_mul, norm_div]
    rw [norm_pow, ← norm_mul (-6 : 𝕜) q, div_eq_mul_inv, div_eq_mul_inv]
  calc ‖-6 * q‖ * (‖q‖ ^ (2 * (N + k)) * _ * (_ * _))
      ≤ ‖-6 * q‖ * (‖q‖ ^ (2 * (N + k)) * (‖(3 : 𝕜)‖ / 2)⁻¹ *
          ((2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))) ^ 2 * (δinf⁻¹ * δ3⁻¹ * δt⁻¹))) := by
        gcongr
        nlinarith [norm_nonneg (TauCeti.qPochhammerInf (q ^ (2 * (N + k) + 1)) (q ^ 2)),
          norm_nonneg (TauCeti.qPochhammerInf (q ^ (2 * (N + k) + 3)) (q ^ 2)), hinf1, hinf2]
    _ = M * ‖q‖ ^ (2 * N) * ‖q ^ 2‖ ^ k := by dsimp only [M, Cnum]; rw [hqpow]; ring

private lemma tendsto_rhsFin {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1)
    (h3q : ∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0) :
    Tendsto (fun n : ℕ ↦ rhsFin q (3 : 𝕜) n) atTop
      (𝓝 ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) * ∑' n : ℕ, rhsTermInf q n)) := by
  have h3 : (3 : 𝕜) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)
  have h3_pos : 0 < ‖(3 : 𝕜)‖ := norm_pos_iff.mpr h3
  have hq_lt_3 : ‖q‖ < ‖(3 : 𝕜)‖ := by rwa [norm_div, div_lt_one h3_pos] at hq3
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hsum := (summable_rhsTermInf hq hq3 h3q).of_norm
  have hmul := hsum.hasSum.tendsto_sum_nat.const_mul
    (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) ^ 2)
  refine hmul.congr fun n ↦ ?_
  rw [rhsFin_def, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1q : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hq2_inf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hfac1 : TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammer q (q ^ 2) i * TauCeti.qPochhammerInf (q ^ (2 * i + 1)) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q i
    rwa [← pow_mul, ← pow_succ'] at h
  have hfac2 : TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammer q (q ^ 2) (i + 1) * TauCeti.qPochhammerInf (q ^ (2 * i + 3)) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q (i + 1)
    rwa [← pow_mul, ← pow_succ', show 2 * (i + 1) + 1 = 2 * i + 3 by omega] at h
  have hfac3 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * i) *
        TauCeti.qPochhammerInf (q ^ (4 * i + 2)) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) (2 * i)
    rwa [← pow_mul, ← pow_add, show 2 + 2 * (2 * i) = 4 * i + 2 by omega] at h
  have hp1 : TauCeti.qPochhammer q (q ^ 2) i ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hfac1; exact h1q hfac1
  have hp2 : TauCeti.qPochhammer q (q ^ 2) (i + 1) ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hfac2; exact h1q hfac2
  have hpi3 : TauCeti.qPochhammerInf (q ^ (4 * i + 2)) (q ^ 2) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hfac3; exact hq2_inf hfac3
  have hden_a : q ^ (2 * i + 1) + 3 ≠ 0 := fun h ↦ by
    have hpow_le : ‖q ^ (2 * i + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    have h3eq : q ^ (2 * i + 1) = -(3 : 𝕜) := eq_neg_of_add_eq_zero_left h
    have hnorm : ‖q ^ (2 * i + 1)‖ = ‖(3 : 𝕜)‖ := by rw [h3eq, norm_neg]
    linarith
  have hxq_ne : TauCeti.qPochhammer (-3 * q) (q ^ 2) (i + 1) ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ neg_three_mul_qSq_ne_one h3q k
  have hqx_ne : TauCeti.qPochhammer (-q / 3) (q ^ 2) (i + 1) ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ neg_q_div_three_qSq_ne_one hq2 hq3 k
  have hxq_step : TauCeti.qPochhammer (-3 * q) (q ^ 2) (i + 1) =
      TauCeti.qPochhammer (-3 * q) (q ^ 2) i * (1 + 3 * q ^ (2 * i + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_mul, neg_mul, neg_mul, sub_neg_eq_add, mul_assoc 3,
      ← pow_succ']
  have hqx_step : TauCeti.qPochhammer (-q / 3) (q ^ 2) (i + 1) =
      TauCeti.qPochhammer (-q / 3) (q ^ 2) i * (1 + q ^ (2 * i + 1) / 3) := by
    rw [TauCeti.qPochhammer_succ, ← pow_mul, neg_div, neg_mul, sub_neg_eq_add, div_mul_eq_mul_div,
      ← pow_succ']
  have h3q_i : 3 * q ^ (2 * i + 1) + 1 ≠ 0 := h3q i
  have h31 : 1 + 3 * q ^ (2 * i + 1) = 3 * q ^ (2 * i + 1) + 1 := add_comm _ _
  have h32 : 1 + q ^ (2 * i + 1) / 3 = (q ^ (2 * i + 1) + 3) / 3 := by field_simp [h3]; ring
  have hpi1 : TauCeti.qPochhammerInf (q ^ (2 * i + 1)) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (hfac1 ▸ h1q)
  have hpi2 : TauCeti.qPochhammerInf (q ^ (2 * i + 3)) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (hfac2 ▸ h1q)
  have hxq_i : TauCeti.qPochhammer (-3 * q) (q ^ 2) i ≠ 0 :=
    left_ne_zero_of_mul (hxq_step ▸ hxq_ne)
  have hqx_i : TauCeti.qPochhammer (-q / 3) (q ^ 2) i ≠ 0 :=
    left_ne_zero_of_mul (hqx_step ▸ hqx_ne)
  rw [rhsTermInf_def, hfac3, hxq_step, hqx_step, h31, h32,
    pow_two (TauCeti.qPochhammerInf q (q ^ 2))]
  nth_rw 1 [hfac1]
  nth_rw 1 [hfac2]
  field_simp [hp1, hp2, hpi1, hpi2, hpi3, hden_a, h3q_i, hxq_i, hqx_i, h3]
  ring

private lemma lhsTermInf_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    q ^ (n * (n + 1)) / (3 : 𝕜) ^ n *
        (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
            TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) -
          TauCeti.qPochhammerInf (q ^ (-(2 * (n : ℤ)) + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
      q ^ (n * (n + 1)) / (3 : 𝕜) ^ n *
          (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
            TauCeti.qPochhammerInf (-q / 3) (q ^ 2))) -
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          pfTerm q (3 : 𝕜) n := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h3 : (3 : 𝕜) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)
  have h3n : (3 : 𝕜) ^ n ≠ 0 := pow_ne_zero n h3
  have hq2_inf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have h1q : 1 - q ^ (2 * n + 1) ≠ 0 := sub_ne_zero.mpr (by
    intro heq
    have hlt : ‖q ^ (2 * n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [← heq, norm_one] at hlt; exact lt_irrefl 1 hlt)
  have hpos : TauCeti.qPochhammer q (q ^ 2) (n + 1) *
      TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) =
      TauCeti.qPochhammerInf q (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q (n + 1)
    rw [← pow_mul, ← pow_succ', show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h
    simpa only [show (2 * (n : ℤ) + 3 : ℤ) = ((2 * n + 3 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast] using h.symm
  have hqn0 : q ^ (n * (n + 1)) * q ^ (-(n ^ 2 : ℤ)) = q ^ n := by
    rw [← zpow_natCast q (n * (n + 1)), ← zpow_add₀ hq0,
      show ((n * (n + 1) : ℕ) : ℤ) + -(n ^ 2 : ℤ) = (n : ℤ) by push_cast; ring, zpow_natCast]
  have hfac_prod : TauCeti.qPochhammer q (q ^ 2) n *
      TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) * (1 - q ^ (2 * n + 1)) =
      TauCeti.qPochhammerInf q (q ^ 2) := by
    calc TauCeti.qPochhammer q (q ^ 2) n *
          TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) * (1 - q ^ (2 * n + 1))
        = (TauCeti.qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1))) *
            TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) := by ring
      _ = TauCeti.qPochhammerInf q (q ^ 2) := by rw [← qPochhammer_odd_succ, hpos]
  rw [mul_sub]; congr 1
  rw [qPochhammerInf_neg_two_mul_add_one hq0 hq n, pfTerm_def, neg_div,
    neg_eq_neg_one_mul (q / 3), mul_pow, div_pow]
  field_simp [hq2_inf, h3n, h1q]
  calc
    q ^ (n * (n + 1)) * q ^ (-(n ^ 2 : ℤ)) *
        TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammerInf q (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) * (1 - q ^ (2 * n + 1))
        = (q ^ (n * (n + 1)) * q ^ (-(n ^ 2 : ℤ))) *
            TauCeti.qPochhammerInf q (q ^ 2) *
            (TauCeti.qPochhammer q (q ^ 2) n *
              TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) *
              (1 - q ^ (2 * n + 1))) := by ring
    _ = TauCeti.qPochhammerInf q (q ^ 2) ^ 2 * q ^ n := by
          rw [hqn0, hfac_prod]; ring

end ConclusionQSeriesLimits

/-- Summability of the left-hand series in Section 5 of `arXiv:2602.14314v1` over any complete
normed field `𝕜` of characteristic `0` with `‖q‖ < 1` and `‖q / 3‖ < 1`. -/
theorem summable_conclusion_q_series_lhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1) :
    Summable fun n : ℕ ↦
      q ^ (n * (n + 1)) / (3 : 𝕜) ^ n *
        (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
            TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) -
          TauCeti.qPochhammerInf (q ^ (-(2 * (n : ℤ)) + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have h1 := ((summable_norm_qSq_div_three hq hq3).of_norm).mul_right
    (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) * TauCeti.qPochhammerInf (-q / 3) (q ^ 2)))
  have h2 := ((summable_norm_pfTerm hq hq3).of_norm).mul_left
    (TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
  exact (h1.sub h2).congr fun n ↦ (lhsTermInf_eq hq0 hq n).symm

/-- Summability of the right-hand series in Section 5 of `arXiv:2602.14314v1`. -/
theorem summable_conclusion_q_series_rhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1)
    (h3q : ∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0) :
    Summable (rhsTermInf q) :=
  (summable_rhsTermInf hq hq3 h3q).of_norm

/-- Section 5 infinite-`q`-Pochhammer `q`-series identity from `arXiv:2602.14314v1` (lines
1607–1615) over any complete normed field `𝕜` of characteristic `0` with `‖q‖ < 1`,
`‖q / 3‖ < 1`, `q ≠ 0`, and `∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0`. -/
theorem conclusion_q_series_normed {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hq3 : ‖q / 3‖ < 1)
    (h3q : ∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0) :
    (∑' n : ℕ, q ^ (n * (n + 1)) / (3 : 𝕜) ^ n *
        (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
            TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) -
          TauCeti.qPochhammerInf (q ^ (-(2 * (n : ℤ)) + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) =
      -6 * q * ∑' n : ℕ,
        q ^ (2 * n) / ((q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1)) *
          (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) /
            (TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) *
              TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
              TauCeti.qPochhammer (-q / 3) (q ^ 2) n)) := by
  have h3 : (3 : 𝕜) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hQ_ne : ∀ n : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ norm_mul_qSq_pow_lt_one hq2 hq2 k
  have hq_ne : ∀ n : ℕ, TauCeti.qPochhammer q (q ^ 2) (2 * n) ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ norm_mul_qSq_pow_lt_one hq2 hq k
  have hxq_ne : ∀ n : ℕ, TauCeti.qPochhammer (-3 * q) (q ^ 2) n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ neg_three_mul_qSq_ne_one h3q k
  have hqx_ne : ∀ n : ℕ, TauCeti.qPochhammer (-q / 3) (q ^ 2) n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ neg_q_div_three_qSq_ne_one hq2 hq3 k
  have hq_inf0 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hq2_inf0 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have h3q_inf0 : TauCeti.qPochhammerInf (-3 * q) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq2 (neg_three_mul_qSq_ne_one h3q)
  have hq3_inf0 : TauCeti.qPochhammerInf (-q / 3) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [neg_div, norm_neg])
  have hP_q2 : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n)) atTop
      (𝓝 (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) :=
    (TauCeti.tendsto_qPochhammer hq2 (q ^ 2)).comp
      (tendsto_atTop_mono (fun n : ℕ ↦ by omega : ∀ n : ℕ, n ≤ 2 * n) tendsto_id)
  have hpre_lim : Tendsto (fun n : ℕ ↦
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) /
        (TauCeti.qPochhammer (-3 * q) (q ^ 2) n * TauCeti.qPochhammer (-q / 3) (q ^ 2) n))
      atTop (𝓝 (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
        (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) * TauCeti.qPochhammerInf (-q / 3) (q ^ 2)))) :=
    hP_q2.div ((TauCeti.tendsto_qPochhammer hq2 (-3 * q)).mul
      (TauCeti.tendsto_qPochhammer hq2 (-q / 3))) (mul_ne_zero h3q_inf0 hq3_inf0)
  have hlhs_lim := (hpre_lim.mul (tendsto_lhs1Fin hq hq3)).sub
    (tendsto_prefactor_mul_lhs2Fin hq0 hq hq3 h3q)
  have hlim_eq :
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
          (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) * TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) *
          ((∑' k : ℕ, q ^ (k * (k + 1)) / (3 : 𝕜) ^ k) /
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) -
        ∑' r : ℕ, pfTerm q (3 : 𝕜) r =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
        ∑' n : ℕ, rhsTermInf q n :=
    tendsto_nhds_unique (hlhs_lim.congr fun n ↦ by
      rw [← mul_sub]; exact finite_q_series_identity hq0 h3 n (hQ_ne n) (hq_ne n) (hxq_ne n)
        (hqx_ne n)) (tendsto_rhsFin hq hq3 h3q)
  have hmul_eq := congrArg
    (TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * ·) hlim_eq
  have hlhs_rew :
      TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
              (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
                TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) *
              ((∑' k : ℕ, q ^ (k * (k + 1)) / (3 : 𝕜) ^ k) /
                TauCeti.qPochhammerInf q (q ^ 2) ^ 2) -
            ∑' r : ℕ, pfTerm q (3 : 𝕜) r) =
        ∑' n : ℕ, q ^ (n * (n + 1)) / (3 : 𝕜) ^ n *
          (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
              TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) -
            TauCeti.qPochhammerInf (q ^ (-(2 * (n : ℤ)) + 1)) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) /
              TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
    have h1 := ((summable_norm_qSq_div_three hq hq3).of_norm).mul_right
      (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) * TauCeti.qPochhammerInf (-q / 3) (q ^ 2)))
    have h2 := ((summable_norm_pfTerm hq hq3).of_norm).mul_left
      (TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
    have h1_eq : (∑' n : ℕ, q ^ (n * (n + 1)) / (3 : 𝕜) ^ n) *
          (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
            TauCeti.qPochhammerInf (-q / 3) (q ^ 2))) =
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
            (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
              TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) *
            ((∑' k : ℕ, q ^ (k * (k + 1)) / (3 : 𝕜) ^ k) /
              TauCeti.qPochhammerInf q (q ^ 2) ^ 2)) := by
      field_simp [hq_inf0, hq2_inf0, h3q_inf0, hq3_inf0]
    rw [mul_sub, ← h1_eq, ← tsum_mul_right, ← tsum_mul_left, ← h1.tsum_sub h2]
    exact tsum_congr fun n ↦ (lhsTermInf_eq hq0 hq n).symm
  have hrhs_rew :
      TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
            ∑' n : ℕ, rhsTermInf q n) =
        -6 * q * ∑' n : ℕ,
          q ^ (2 * n) / ((q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1)) *
            (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) /
              (TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) *
                TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
                TauCeti.qPochhammer (-q / 3) (q ^ 2) n)) := by
    have hcan : TauCeti.qPochhammerInf q (q ^ 2) ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) ^ 2) = 1 := by
      field_simp [hq_inf0, hq2_inf0]
    rw [← mul_assoc, hcan, one_mul]
    simpa only [rhsTermInf_def] using tsum_mul_left (a := -6 * q)
  rw [← hlhs_rew, hmul_eq, hrhs_rew]

/-- Section 5 infinite-`q`-Pochhammer `q`-series identity over `[RCLike 𝕜]` (covering `ℝ` and `ℂ`)
for `q ≠ 0`, `‖q‖ < 1`, and `∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0`. -/
theorem conclusion_q_series {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (h3q : ∀ k : ℕ, 3 * q ^ (2 * k + 1) + 1 ≠ 0) :
    (∑' n : ℕ, q ^ (n * (n + 1)) / (3 : 𝕜) ^ n *
        (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
            TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) -
          TauCeti.qPochhammerInf (q ^ (-(2 * (n : ℤ)) + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) =
      -6 * q * ∑' n : ℕ,
        q ^ (2 * n) / ((q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1)) *
          (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) /
            (TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) *
              TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
              TauCeti.qPochhammer (-q / 3) (q ^ 2) n)) := by
  have hq3 : ‖q / 3‖ < 1 := by
    rw [norm_div, show (3 : 𝕜) = ((3 : ℕ) : 𝕜) by norm_num, RCLike.norm_natCast]
    linarith [norm_nonneg q]
  exact conclusion_q_series_normed hq0 hq hq3 h3q

/-- Real-parameter Section 5 infinite-`q`-Pochhammer `q`-series identity for `0 < q < 1`,
where nonvanishing of `3 * q ^ (2 * k + 1) + 1` holds automatically. -/
theorem conclusion_q_series_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, q ^ (n * (n + 1)) / (3 : ℝ) ^ n *
        (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
            TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) -
          TauCeti.qPochhammerInf (q ^ (-(2 * (n : ℤ)) + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) =
      -6 * q * ∑' n : ℕ,
        q ^ (2 * n) / ((q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1)) *
          (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) /
            (TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) *
              TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
              TauCeti.qPochhammer (-q / 3) (q ^ 2) n)) :=
  conclusion_q_series hq0.ne' (by rwa [Real.norm_eq_abs, abs_of_pos hq0])
    fun k ↦ by positivity

/-- Section 5 infinite-`q`-Pochhammer `q`-series identity over `[RCLike 𝕜]` on `0 < ‖q‖ < 1 / 3`,
where `3 * q ^ (2 * k + 1) + 1 ≠ 0` holds unconditionally. -/
theorem conclusion_q_series_of_norm_lt_third {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜} (hq0 : q ≠ 0)
    (hq3 : ‖q‖ < 1 / 3) :
    (∑' n : ℕ, q ^ (n * (n + 1)) / (3 : 𝕜) ^ n *
        (1 / (TauCeti.qPochhammerInf (-3 * q) (q ^ 2) *
            TauCeti.qPochhammerInf (-q / 3) (q ^ 2)) -
          TauCeti.qPochhammerInf (q ^ (-(2 * (n : ℤ)) + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * (n : ℤ) + 3)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) =
      -6 * q * ∑' n : ℕ,
        q ^ (2 * n) / ((q ^ (2 * n + 1) + 3) * (3 * q ^ (2 * n + 1) + 1)) *
          (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) /
            (TauCeti.qPochhammerInf (q ^ (4 * n + 2)) (q ^ 2) *
              TauCeti.qPochhammer (-3 * q) (q ^ 2) n *
              TauCeti.qPochhammer (-q / 3) (q ^ 2) n)) := by
  have hq : ‖q‖ < 1 := hq3.trans (by norm_num)
  refine conclusion_q_series hq0 hq fun k hk ↦ ?_
  have hlt : ‖3 * q ^ (2 * k + 1)‖ < 1 := by
    rw [norm_mul, show (3 : 𝕜) = ((3 : ℕ) : 𝕜) by norm_num, RCLike.norm_natCast, norm_pow]
    have hpow : ‖q‖ ^ (2 * k + 1) ≤ ‖q‖ :=
      pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    calc (3 : ℝ) * ‖q‖ ^ (2 * k + 1) ≤ 3 * ‖q‖ := by gcongr
      _ < 1 := by linarith
  have h3q : 3 * q ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_left hk
  rw [h3q, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

end Papers.arxiv_2602_14314
