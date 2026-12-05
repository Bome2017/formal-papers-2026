/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Quadrature Under Node Discrepancy

Quadrature error estimates under node discrepancy on `[0, 1]` and `[0, S]` via Fubini's theorem
and the fundamental theorem of calculus (`\label{lem:quadrature_discrepancy}`).

## Main declarations (in `Papers.«arxiv-2605.24479»`)

* `empiricalCdf`, `abs_empiricalCdf_sub_le`, `abs_avg_sub_integral_le_of_ftc`,
  `quadrature_discrepancy_contDiff`, `abs_avg_sub_inv_mul_integral_le_of_ftc`

## Source correspondence

* `Manuscript_0521.tex`:
  * `\label{lem:quadrature_discrepancy}`: `abs_avg_sub_integral_le_of_ftc`,
    `quadrature_discrepancy_contDiff`, `abs_avg_sub_inv_mul_integral_le_of_ftc` (stated in full
    generality without the redundant endpoint hypothesis $g(0) = g(1)$).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2605_24479

/-! ### 1. Quadrature Under Node Discrepancy -/

section Quadrature

private lemma filter_range_eq_range_card {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ ⦃i j : ℕ⦄, i ≤ j → j < n → P j → P i) :
    (Finset.range n).filter P = Finset.range ((Finset.range n).filter P).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hPm : P m
    · have hall : (Finset.range (m + 1)).filter P = Finset.range (m + 1) := by
        rw [Finset.filter_eq_self]
        exact fun i hi ↦ hdown (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) (Nat.lt_succ_self m) hPm
      rw [hall, Finset.card_range]
    · have hstep : (Finset.range (m + 1)).filter P = (Finset.range m).filter P := by
        rw [Finset.range_add_one, Finset.filter_insert]; simp [hPm]
      rw [hstep]
      exact ih fun i j hij hjm hPj ↦ hdown hij (Nat.lt_succ_of_lt hjm) hPj

/-- Empirical cumulative distribution function on `[0, 1]` of the first `n` mesh nodes of `y`:
`empiricalCdf n y s = n⁻¹ * ∑ i ∈ Finset.range n, if y i ≤ s then 1 else 0`. -/
def empiricalCdf (n : ℕ) (y : ℕ → ℝ) (s : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if y i ≤ s then (1 : ℝ) else 0

/-- Definitional unfolding of `empiricalCdf`. -/
theorem empiricalCdf_def (n : ℕ) (y : ℕ → ℝ) (s : ℝ) :
    empiricalCdf n y s = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if y i ≤ s then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem empiricalCdf_apply (n : ℕ) (y : ℕ → ℝ) (s : ℝ) :
    empiricalCdf n y s = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if y i ≤ s then (1 : ℝ) else 0 := rfl

private lemma abs_downward_indicator_avg_sub_le {n : ℕ} (hn : 0 < n) {y : ℕ → ℝ}
    {Δ s : ℝ} (hy0 : y 0 = 0) (hΔ : ∀ i ≤ n, |y i - (i : ℝ) / n| ≤ Δ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (P : ℕ → Prop) [DecidablePred P]
    (hdown : ∀ ⦃i j : ℕ⦄, i ≤ j → j < n → P j → P i)
    (hle : ∀ i < n, P i → y i ≤ s) (hge : ∀ i < n, ¬ P i → s ≤ y i) :
    |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, if P i then (1 : ℝ) else 0) - s| ≤ Δ + (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let S := (Finset.range n).filter P
  let k : ℕ := S.card
  have hS : S = Finset.range k := filter_range_eq_range_card hdown
  have hkn : k ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  have hsum : (∑ i ∈ Finset.range n, if P i then (1 : ℝ) else 0) = k := by
    rw [← Finset.sum_filter, show (Finset.range n).filter P = Finset.range k from hS]; simp
  have hΔ0 : 0 ≤ Δ := by simpa [hy0] using hΔ 0 (Nat.zero_le n)
  have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 hn_pos.le
  rw [hsum, ← div_eq_inv_mul, abs_le]
  constructor
  · by_cases hkn_eq : k = n
    · rw [hkn_eq, div_self hn0]; linarith [hs.2, hΔ0, hinv_nn]
    · have hk_lt : k < n := lt_of_le_of_ne hkn hkn_eq
      have hnotP : ¬ P k := fun hPk ↦ by
        have hmem : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_lt, hPk⟩
        rw [hS, Finset.mem_range] at hmem; exact lt_irrefl k hmem
      have hsyk : s ≤ y k := hge k hk_lt hnotP
      have hdisc : y k - (k : ℝ) / n ≤ Δ := (le_abs_self _).trans (hΔ k hkn)
      linarith [hinv_nn]
  · by_cases hk0 : k = 0
    · rw [hk0]; simp only [Nat.cast_zero, zero_div]; linarith [hs.1, hΔ0, hinv_nn]
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
      have hkm1_lt : k - 1 < n := Nat.lt_of_lt_of_le (Nat.sub_lt hk_pos zero_lt_one) hkn
      have hPkm1 : P (k - 1) := by
        have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.2 (Nat.sub_lt hk_pos zero_lt_one)
        rw [← hS] at hmem; exact (Finset.mem_filter.1 hmem).2
      have hykm1 : y (k - 1) ≤ s := hle (k - 1) hkm1_lt hPkm1
      have hdisc : ((k - 1 : ℕ) : ℝ) / n - y (k - 1) ≤ Δ := by
        linarith [(neg_le_abs _).trans (hΔ (k - 1) hkm1_lt.le)]
      have hcast : (k : ℝ) / n = ((k - 1 : ℕ) : ℝ) / n + (n : ℝ)⁻¹ := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one, sub_div, one_div]; ring
      linarith

/-- Uniform supremum bound `|empiricalCdf n y s - s| ≤ Δ + n⁻¹` on `[0, 1]` under node
discrepancy `|y i - i / n| ≤ Δ`. -/
theorem abs_empiricalCdf_sub_le {n : ℕ} (hn : 0 < n) {y : ℕ → ℝ}
    (hy : MonotoneOn y (Set.Iic n)) (hy0 : y 0 = 0)
    {Δ : ℝ} (hΔ : ∀ i ≤ n, |y i - (i : ℝ) / n| ≤ Δ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |empiricalCdf n y s - s| ≤ Δ + (n : ℝ)⁻¹ := by
  classical
  rw [empiricalCdf_def]
  exact abs_downward_indicator_avg_sub_le hn hy0 hΔ hs (fun i ↦ y i ≤ s)
    (fun i j hij hjn hys ↦ (hy (Set.mem_Iic.2 (hij.trans hjn.le)) (Set.mem_Iic.2 hjn.le) hij).trans
      hys)
    (fun _ _ h ↦ h) (fun _ _ h ↦ le_of_not_ge h)

/-- **Quadrature under node discrepancy (FTC form)**: for any monotone mesh `y : ℕ → ℝ` on
`0..n` (`0 < n`) with `y 0 = 0`, `y n = 1`, and node discrepancy `|y i - i / n| ≤ Δ`, and any
`g, g' : ℝ → ℝ` with `g'` interval-integrable on `[0, 1]` satisfying
`g t - g 0 = ∫ s in 0..t, g' s` for all `t ∈ [0, 1]`,
`|(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (y i)) - ∫ t in 0..1, g t| ≤
  (Δ + (n : ℝ)⁻¹) * ∫ t in 0..1, |g' t|`. -/
theorem abs_avg_sub_integral_le_of_ftc {n : ℕ} (hn : 0 < n) {y : ℕ → ℝ}
    (hy : MonotoneOn y (Set.Iic n)) (hy0 : y 0 = 0) (hyn : y n = 1)
    {Δ : ℝ} (hΔ : ∀ i ≤ n, |y i - (i : ℝ) / n| ≤ Δ) {g g' : ℝ → ℝ}
    (hg' : IntervalIntegrable g' MeasureTheory.volume 0 1)
    (hftc : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t - g 0 = ∫ s in (0 : ℝ)..t, g' s) :
    |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (y i)) - ∫ t in (0 : ℝ)..1, g t| ≤
      (Δ + (n : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, |g' t| := by
  classical
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hg'_μ : Integrable g' μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg'
  have hslice_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      g t - g 0 = ∫ s, (Set.Iic t).indicator g' s ∂μ := by
    rw [hftc t ht, intervalIntegral.integral_of_le ht.1,
      MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hset : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic t = Set.Ioc (0 : ℝ) t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [hset]
  have hy_mem (i : ℕ) (hi : i ≤ n) : y i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hy0 ▸ hy (Set.mem_Iic.2 (Nat.zero_le n)) (Set.mem_Iic.2 hi) (Nat.zero_le i),
      hyn ▸ hy (Set.mem_Iic.2 hi) (Set.mem_Iic.2 le_rfl) hi⟩
  have hsum_ind : ∀ s, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Set.Iic (y i)).indicator g' s =
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if s ≤ y i then (1 : ℝ) else 0) * g' s := fun s ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Iic]; split_ifs <;> ring
  have hdisc_sum : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (y i) - g 0) =
      ∫ s, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if s ≤ y i then (1 : ℝ) else 0) * g' s ∂μ := by
    rw [Finset.sum_congr rfl (fun i hi ↦ hslice_eq (y i) (hy_mem i (Finset.mem_range.1 hi).le)),
      ← MeasureTheory.integral_finsetSum (Finset.range n)
        (fun i _ ↦ hg'_μ.indicator measurableSet_Iic), ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall hsum_ind)
  let H : ℝ × ℝ → ℝ := Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ g' p.1)
  have hH : Integrable H (μ.prod μ) :=
    ((hg'_μ.mul_prod (integrable_const (1 : ℝ))).congr
      (Eventually.of_forall fun p ↦ mul_one (g' p.1))).indicator
      (isClosed_le continuous_fst continuous_snd).measurableSet
  have hfub := MeasureTheory.integral_integral_swap (f := fun s t ↦ H (s, t)) hH
  have hfub_rhs : (∫ t, ∫ s, H (s, t) ∂μ ∂μ) = ∫ t in (0 : ℝ)..1, (g t - g 0) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [show (fun s ↦ H (s, t)) = (Set.Iic t).indicator g' by ext s; simp [H, Set.indicator_apply],
      ← hslice_eq t ⟨ht.1.le, ht.2⟩]
  have hfub_lhs : (∫ s, ∫ t, H (s, t) ∂μ ∂μ) = ∫ s, (1 - s) * g' s ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [show (fun t ↦ H (s, t)) = (Set.Ici s).indicator (fun _ ↦ g' s) by
      ext t; simp [H, Set.indicator_apply], MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici s = Set.Icc s 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_of_lt_of_le hs.1 h.1, h.2⟩, h.1⟩⟩
    rw [hset, MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hs.2]
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hcont_int : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g' s) (Set.Icc 0 1) := by
      simpa only [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hg' Set.left_mem_uIcc
    refine ((continuousOn_const (c := g 0)).add hcont_int).congr fun t ht ↦ ?_
    dsimp only [Pi.add_apply]; linarith [hftc t ht]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have havg_shift : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (y i) - g 0) =
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (y i)) - g 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hint_shift : ∫ t in (0 : ℝ)..1, (g t - g 0) = (∫ t in (0 : ℝ)..1, g t) - g 0 := by
    rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
  let R : ℝ → ℝ := fun s ↦ s - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if y i < s then (1 : ℝ) else 0
  have hint1 : Integrable
      (fun s ↦ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if s ≤ y i then (1 : ℝ) else 0) * g' s) μ :=
    ((integrable_finsetSum _ fun i _ ↦ hg'_μ.indicator measurableSet_Iic).const_mul
      (n : ℝ)⁻¹).congr (Eventually.of_forall hsum_ind)
  have hint2 : Integrable (fun s ↦ (1 - s) * g' s) μ := by
    refine hg'_μ.bdd_mul (continuous_const.sub continuous_id).aestronglyMeasurable (c := 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
  have hsub_id : ∀ s, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if s ≤ y i then (1 : ℝ) else 0) * g' s -
      (1 - s) * g' s = R s * g' s := fun s ↦ by
    dsimp only [R]
    have h1_each : ∀ i ∈ Finset.range n,
        (if s ≤ y i then (1 : ℝ) else 0) + (if y i < s then (1 : ℝ) else 0) = 1 := fun i _ ↦ by
      rcases le_or_gt s (y i) with hle | hlt
      · simp [hle, not_lt.2 hle]
      · simp [hlt, not_le.2 hlt]
    have hcomp : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, if s ≤ y i then (1 : ℝ) else 0) +
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, if y i < s then (1 : ℝ) else 0) = 1 := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl h1_each,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0]
    linear_combination hcomp * g' s
  have hintR : Integrable (fun s ↦ R s * g' s) μ :=
    (hint1.sub hint2).congr (Eventually.of_forall hsub_id)
  have hdiff_eq : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (y i)) - ∫ t in (0 : ℝ)..1, g t =
      ∫ s, R s * g' s ∂μ := by
    have h1 : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (y i)) - ∫ t in (0 : ℝ)..1, g t =
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (g (y i) - g 0)) -
          ∫ t in (0 : ℝ)..1, (g t - g 0) := by rw [havg_shift, hint_shift]; ring
    rw [h1, hdisc_sum, ← hfub_rhs, ← hfub, hfub_lhs, ← MeasureTheory.integral_sub hint1 hint2]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall hsub_id)
  have hR_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, |R s| ≤ Δ + (n : ℝ)⁻¹ := fun s hs ↦ by
    rw [show R s = s - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if y i < s then 1 else 0 from rfl,
      abs_sub_comm]
    exact abs_downward_indicator_avg_sub_le hn hy0 hΔ hs (fun i ↦ y i < s)
      (fun i j hij hjn hys ↦ lt_of_le_of_lt
        (hy (Set.mem_Iic.2 (hij.trans hjn.le)) (Set.mem_Iic.2 hjn.le) hij) hys)
      (fun _ _ h ↦ h.le) (fun _ _ h ↦ le_of_not_gt h)
  rw [hdiff_eq, intervalIntegral.integral_of_le zero_le_one]
  calc
    |∫ s, R s * g' s ∂μ| ≤ ∫ s, |R s * g' s| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun s ↦ R s * g' s)
    _ ≤ ∫ s, (Δ + (n : ℝ)⁻¹) * |g' s| ∂μ := by
      refine MeasureTheory.integral_mono_ae hintR.abs (hg'_μ.abs.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hR_le s ⟨hs.1.le, hs.2⟩) (abs_nonneg _)
    _ = (Δ + (n : ℝ)⁻¹) * ∫ s in Set.Ioc (0 : ℝ) 1, |g' s| := MeasureTheory.integral_const_mul _ _

/-- **Periodic quadrature under node discrepancy (`C^1` form)**: specialization of
`abs_avg_sub_integral_le_of_ftc` to functions `g` continuous on `[0, 1]` with continuous
derivative `g'` on `[0, 1]` satisfying `HasDerivAt g (g' t) t` on `(0, 1)`. -/
theorem quadrature_discrepancy_contDiff {n : ℕ} (hn : 0 < n) {y : ℕ → ℝ}
    (hy : MonotoneOn y (Set.Iic n)) (hy0 : y 0 = 0) (hyn : y n = 1)
    {Δ : ℝ} (hΔ : ∀ i ≤ n, |y i - (i : ℝ) / n| ≤ Δ) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hg' : ContinuousOn g' (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) :
    |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, g (y i)) - ∫ t in (0 : ℝ)..1, g t| ≤
      (Δ + (n : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, |g' t| := by
  refine abs_avg_sub_integral_le_of_ftc hn hy hy0 hyn hΔ
    (hg'.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl ht.2
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hg.mono hsub)
    (fun s hs ↦ hderiv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
    ((hg'.mono hsub).intervalIntegrable_of_Icc ht.1)).symm

/-- **Scaled `[0, S]` quadrature under node discrepancy**: for `0 < S`, any monotone mesh
`s : ℕ → ℝ` with `s 0 = 0`, `s n = S` (`0 < n`), and `∀ i ≤ n, |s i / S - i / n| ≤ Δ`, and any
`f, f' : ℝ → ℝ` with `f'` interval-integrable on `[0, S]` satisfying
`f t - f 0 = ∫ u in 0..t, f' u` for `t ∈ [0, S]`,
`|(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, f (s i)) - S⁻¹ * ∫ t in 0..S, f t| ≤
  (Δ + (n : ℝ)⁻¹) * ∫ t in 0..S, |f' t|`. -/
theorem abs_avg_sub_inv_mul_integral_le_of_ftc {S : ℝ} (hS : 0 < S) {n : ℕ} (hn : 0 < n)
    {s : ℕ → ℝ} (hs : MonotoneOn s (Set.Iic n)) (hs0 : s 0 = 0) (hsn : s n = S)
    {Δ : ℝ} (hΔ : ∀ i ≤ n, |s i / S - (i : ℝ) / n| ≤ Δ) {f f' : ℝ → ℝ}
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 S)
    (hftc : ∀ t ∈ Set.Icc (0 : ℝ) S, f t - f 0 = ∫ u in (0 : ℝ)..t, f' u) :
    |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, f (s i)) - S⁻¹ * ∫ t in (0 : ℝ)..S, f t| ≤
      (Δ + (n : ℝ)⁻¹) * ∫ t in (0 : ℝ)..S, |f' t| := by
  let y : ℕ → ℝ := fun i ↦ s i / S
  let g : ℝ → ℝ := fun t ↦ f (S * t)
  let g' : ℝ → ℝ := fun t ↦ S * f' (S * t)
  have hy : MonotoneOn y (Set.Iic n) := fun i hi j hj hij ↦
    div_le_div_of_nonneg_right (hs hi hj hij) hS.le
  have hy0 : y 0 = 0 := by simp [y, hs0]
  have hyn : y n = 1 := by simp [y, hsn, div_self hS.ne']
  have hg' : IntervalIntegrable g' MeasureTheory.volume 0 1 := by
    have h1 := (show IntervalIntegrable f' MeasureTheory.volume (S * 0) (S * 1) by
      simpa only [mul_zero, mul_one] using hf').comp_mul_left (c := S)
    have hcomp : IntervalIntegrable (fun t ↦ f' (S * t)) MeasureTheory.volume 0 1 := by
      simpa only [mul_zero, mul_one, zero_div, div_self hS.ne'] using h1
    exact hcomp.const_mul S
  have hftc_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t - g 0 = ∫ u in (0 : ℝ)..t, g' u := fun t ht ↦ by
    have h1 : g t - g 0 = ∫ u in (0 : ℝ)..(S * t), f' u := by
      simpa [g, mul_zero] using hftc (S * t) ⟨mul_nonneg hS.le ht.1,
        mul_le_of_le_one_right hS.le ht.2⟩
    have hsub := intervalIntegral.integral_comp_mul_left (f := f') (a := 0) (b := t) hS.ne'
    simp only [mul_zero, smul_eq_mul] at hsub
    rw [h1, intervalIntegral.integral_const_mul S _, hsub, ← mul_assoc, mul_inv_cancel₀ hS.ne',
      one_mul]
  have hbound := abs_avg_sub_integral_le_of_ftc hn hy hy0 hyn hΔ hg' hftc_g
  have hsum_eq : ∑ i ∈ Finset.range n, g (y i) = ∑ i ∈ Finset.range n, f (s i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [g, y, mul_div_cancel₀ _ hS.ne']
  have hint_g : ∫ t in (0 : ℝ)..1, g t = S⁻¹ * ∫ t in (0 : ℝ)..S, f t := by
    simpa [g, mul_zero, mul_one, smul_eq_mul] using
      intervalIntegral.integral_comp_mul_left (f := f) (a := 0) (b := 1) hS.ne'
  have hint_g' : ∫ t in (0 : ℝ)..1, |g' t| = ∫ t in (0 : ℝ)..S, |f' t| := by
    have h := intervalIntegral.integral_comp_mul_left (f := fun x ↦ |f' x|) (a := 0) (b := 1)
      hS.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    rw [show (fun t ↦ |g' t|) = fun t ↦ S * |f' (S * t)| by
        ext t; simp [g', abs_mul, abs_of_pos hS],
      intervalIntegral.integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
  rwa [hsum_eq, hint_g, hint_g'] at hbound

end Quadrature


end Papers.arxiv_2605_24479

end
