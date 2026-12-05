module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Xuan Di, Adam N.
   Elmachtoub, "Simple vs. Optimal Congestion Pricing", arXiv:2602.21495 (v3),
   https://arxiv.org/abs/2602.21495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21495.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Revenue-Optimal Dynamic Tolls in Vickrey's Bottleneck Model

This module formalizes the characterization and optimality of revenue-maximizing dynamic tolls
in Vickrey's bottleneck model with a public-transit outside option (`μ < λ`, `z_T ≥ z_C`).

## Main declarations
- `Papers.arxiv_2602_21495.BottleneckTolledEq.zeroWaitLift`: eliminates queuing delay by
  replacing `τ` with `w + τ` while preserving equilibrium structure and weakly increasing revenue.
- `Papers.arxiv_2602_21495.dynamicRevOfFrac`: reduced single-variable quadratic revenue
  objective `R(f)` as a function of the middle plateau fraction `f` (`eq:rev-exp-f`).
- `Papers.arxiv_2602_21495.optDynamicFrac`: optimal plateau fraction `f*` solving the
  constrained quadratic program (`eq:constrained-dynamic-rev-opt`).
- `Papers.arxiv_2602_21495.optDynamicToll`, `Papers.arxiv_2602_21495.optDynamicEq`:
  explicit trapezoidal revenue-optimal dynamic tolling policy (with linear extensions to zero
  outside `[tA*, tD*]`) and its induced zero-wait equilibrium schedule
  (`thm:rev-opt-dynamic-tolls`).
- `Papers.arxiv_2602_21495.optDynamicToll_lt_tA`,
  `Papers.arxiv_2602_21495.optDynamicToll_gt_tD`: linear-to-zero extensions of
  `optDynamicToll` for `t < tA*` and `t > tD*` (`arxiv_oct2026.tex:664`).
- `Papers.arxiv_2602_21495.optDynamicRev`: two-regime closed-form optimal dynamic revenue
  (`eq:dynamic-opt-rev`).
- `Papers.arxiv_2602_21495.optDynamicEq_maximizes_revenue`: global revenue optimality of
  `optDynamicEq` over all admissible `BottleneckTolledEq` schedules (`thm:rev-opt-dynamic-tolls`).
- `Papers.arxiv_2602_21495.optDynamicEq_revenue_eq_revenueDesired`: equivalence between
  crossing-time and desired-time revenue integrals (Section 2.3, `subsec:perf-metrics`).
- `Papers.arxiv_2602_21495.optDynamicEq_global_user_optimal`: global Wardrop user
  optimality of `optDynamicEq` and `optDynamicToll` across all `s : ℝ`.

## Source correspondence
Formalizes Section 3.2 (`subsec:rev-opt-dynamic`, Theorem `thm:rev-opt-dynamic-tolls`,
`arxiv_oct2026.tex:657-677`, equations `eq:dynamic-opt-rev`, `eq:rev-exp-f`,
`eq:constrained-dynamic-rev-opt`) and the desired-time revenue identity of Section 2.3
(`subsec:perf-metrics`, `arxiv_oct2026.tex:380-383`) of `arXiv:2602.21495v3`.
-/

public section

namespace Papers.arxiv_2602_21495

open MeasureTheory

/-! ### Private integration helpers -/

private lemma integral_sub_right_linear (a b c k : ℝ) :
    ∫ t in a..b, (c - k * (b - t)) = c * (b - a) - k * (b - a) ^ 2 / 2 := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ k * (b - t)) volume a b :=
    ((continuous_const.sub continuous_id).const_mul k).intervalIntegrable a b
  have hint_id : IntervalIntegrable (fun x : ℝ ↦ x) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hint_id,
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  ring

private lemma integral_sub_left_linear (a b c k : ℝ) :
    ∫ t in a..b, (c - k * (t - a)) = c * (b - a) - k * (b - a) ^ 2 / 2 := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ k * (t - a)) volume a b :=
    ((continuous_id.sub continuous_const).const_mul k).intervalIntegrable a b
  have hint_id : IntervalIntegrable (fun x : ℝ ↦ x) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_id intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  ring

private lemma trapezoid_profile_continuous (p e L tB tC : ℝ) :
    Continuous (fun t : ℝ ↦ p - e * max (tB - t) 0 - L * max (t - tC) 0) :=
  (continuous_const.sub
    (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))).sub
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))

private lemma BottleneckTolledEq.sum_eq_trapezoid {B : Bottleneck} (E : BottleneckTolledEq B)
    {t : ℝ} (ht : t ∈ Set.Icc E.tA E.tD) :
    E.wait t + E.toll t =
      E.peakCost - B.earlyPenalty * max (E.tB - t) 0 - B.latePenalty * max (t - E.tC) 0 := by
  by_cases h1 : t ≤ E.tB
  · have h2 : t ≤ E.tC := h1.trans E.htB_le_tC
    rw [E.hSum_early t ⟨ht.1, h1⟩, max_eq_left (sub_nonneg.mpr h1),
      max_eq_right (sub_nonpos.mpr h2)]
    ring
  · push Not at h1
    by_cases h2 : t ≤ E.tC
    · rw [E.hSum_mid t ⟨h1.le, h2⟩, max_eq_right (sub_nonpos.mpr h1.le),
        max_eq_right (sub_nonpos.mpr h2)]
      ring
    · push Not at h2
      rw [E.hSum_late t ⟨h2.le, ht.2⟩, max_eq_right (sub_nonpos.mpr h1.le),
        max_eq_left (sub_nonneg.mpr h2.le)]
      ring

/-! ### Zero-waiting-time dominance and revenue reduction -/

namespace BottleneckTolledEq

variable {B : Bottleneck}

/-- Zero-wait lift of an admissible tolled equilibrium schedule `E`, replacing waiting times by
zero and setting the toll equal to the combined waiting-plus-toll profile `w + τ` on
`[tA, tD]`. -/
noncomputable def zeroWaitLift (E : BottleneckTolledEq B) : BottleneckTolledEq B where
  wait := fun _ ↦ 0
  toll := fun t ↦
    E.peakCost - B.earlyPenalty * max (E.tB - t) 0 - B.latePenalty * max (t - E.tC) 0
  tA := E.tA
  tB := E.tB
  tC := E.tC
  tD := E.tD
  peakCost := E.peakCost
  htA_le_t₁ := E.htA_le_t₁
  ht₁_le_tB := E.ht₁_le_tB
  htB_le_tC := E.htB_le_tC
  htC_le_t₂ := E.htC_le_t₂
  ht₂_le_tD := E.ht₂_le_tD
  hPeak_le := E.hPeak_le
  hPeak_eq_of_lt := E.hPeak_eq_of_lt
  hWait_nonneg := fun _ _ ↦ le_rfl
  hToll_nonneg := fun t ht ↦ by
    rw [← E.sum_eq_trapezoid ht]
    exact add_nonneg (E.hWait_nonneg t ht) (E.hToll_nonneg t ht)
  hSum_early := fun t ht ↦ by
    have h2 : t ≤ E.tC := ht.2.trans E.htB_le_tC
    rw [zero_add, max_eq_left (sub_nonneg.mpr ht.2), max_eq_right (sub_nonpos.mpr h2)]
    ring
  hSum_mid := fun t ht ↦ by
    rw [zero_add, max_eq_right (sub_nonpos.mpr ht.1), max_eq_right (sub_nonpos.mpr ht.2)]
    ring
  hSum_late := fun t ht ↦ by
    have h1 : E.tB ≤ t := E.htB_le_tC.trans ht.1
    rw [zero_add, max_eq_right (sub_nonpos.mpr h1), max_eq_left (sub_nonneg.mpr ht.1)]
    ring
  hMass_early := E.hMass_early
  hMass_late := E.hMass_late
  hToll_int := (trapezoid_profile_continuous E.peakCost B.earlyPenalty B.latePenalty
    E.tB E.tC).intervalIntegrable E.tA E.tD

lemma zeroWaitLift_wait (E : BottleneckTolledEq B) (t : ℝ) :
    E.zeroWaitLift.wait t = 0 := by rfl

lemma zeroWaitLift_toll_eq_sum (E : BottleneckTolledEq B) {t : ℝ}
    (ht : t ∈ Set.Icc E.tA E.tD) :
    E.zeroWaitLift.toll t = E.wait t + E.toll t :=
  (E.sum_eq_trapezoid ht).symm

lemma zeroWaitLift_midFrac (E : BottleneckTolledEq B) :
    E.zeroWaitLift.midFrac = E.midFrac := by
  rw [midFrac_def, midFrac_def]
  rfl

/-- Eliminating waiting times by absorbing `w` into `τ` weakly increases toll revenue. -/
theorem revenue_le_zeroWaitLift (E : BottleneckTolledEq B) :
    E.revenue ≤ E.zeroWaitLift.revenue := by
  rw [revenue_def, revenue_def]
  exact intervalIntegral.integral_mono_on E.tA_le_tD
    (E.hToll_int.const_mul B.capacity)
    (E.zeroWaitLift.hToll_int.const_mul B.capacity)
    (fun t ht ↦ by
      rw [E.zeroWaitLift_toll_eq_sum ht]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (E.hWait_nonneg t ht))
        B.hCapacity_pos.le)

/-- Exact closed-form revenue for any equilibrium schedule with zero waiting times on
`[tA, tD]`. -/
theorem revenue_eq_of_zero_wait (E : BottleneckTolledEq B)
    (hw : ∀ t ∈ Set.Icc E.tA E.tD, E.wait t = 0) :
    E.revenue =
      B.capacity *
        (E.peakCost * (E.tD - E.tA) -
          B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 -
          B.latePenalty * (E.tD - E.tC) ^ 2 / 2) := by
  rw [revenue_def, intervalIntegral.integral_const_mul]
  congr 1
  have hAB : E.tA ≤ E.tB := E.tA_le_tB
  have hBC : E.tB ≤ E.tC := E.htB_le_tC
  have hCD : E.tC ≤ E.tD := E.tC_le_tD
  have hAD : E.tA ≤ E.tD := E.tA_le_tD
  have hint_AB : IntervalIntegrable E.toll volume E.tA E.tB :=
    E.hToll_int.mono_set (by
      rw [Set.uIcc_of_le hAB, Set.uIcc_of_le hAD]
      exact Set.Icc_subset_Icc_right (hBC.trans hCD))
  have hint_BC : IntervalIntegrable E.toll volume E.tB E.tC :=
    E.hToll_int.mono_set (by
      rw [Set.uIcc_of_le hBC, Set.uIcc_of_le hAD]
      exact Set.Icc_subset_Icc hAB hCD)
  have hint_CD : IntervalIntegrable E.toll volume E.tC E.tD :=
    E.hToll_int.mono_set (by
      rw [Set.uIcc_of_le hCD, Set.uIcc_of_le hAD]
      exact Set.Icc_subset_Icc_left (hAB.trans hBC))
  have hint_AC : IntervalIntegrable E.toll volume E.tA E.tC :=
    hint_AB.trans hint_BC
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_AC hint_CD,
    ← intervalIntegral.integral_add_adjacent_intervals hint_AB hint_BC]
  have hI1 : ∫ t in E.tA..E.tB, E.toll t =
      E.peakCost * (E.tB - E.tA) - B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 := by
    rw [← integral_sub_right_linear E.tA E.tB E.peakCost B.earlyPenalty]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hAB] at ht
    have hsum := E.hSum_early t ht
    rw [hw t ⟨ht.1, ht.2.trans (hBC.trans hCD)⟩, zero_add] at hsum
    exact hsum
  have hI2 : ∫ t in E.tB..E.tC, E.toll t = E.peakCost * (E.tC - E.tB) := by
    have : ∫ t in E.tB..E.tC, E.toll t = ∫ _ in E.tB..E.tC, E.peakCost := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hBC] at ht
      have hsum := E.hSum_mid t ht
      rw [hw t ⟨hAB.trans ht.1, ht.2.trans hCD⟩, zero_add] at hsum
      exact hsum
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI3 : ∫ t in E.tC..E.tD, E.toll t =
      E.peakCost * (E.tD - E.tC) - B.latePenalty * (E.tD - E.tC) ^ 2 / 2 := by
    rw [← integral_sub_left_linear E.tC E.tD E.peakCost B.latePenalty]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hCD] at ht
    have hsum := E.hSum_late t ht
    rw [hw t ⟨(hAB.trans hBC).trans ht.1, ht.2⟩, zero_add] at hsum
    exact hsum
  rw [hI1, hI2, hI3]
  ring

/-- Total car volume served across `[tA, tD]` expressed in terms of the middle fraction `f`. -/
lemma capacity_mul_total_duration (E : BottleneckTolledEq B) :
    B.capacity * (E.tD - E.tA) =
      E.midFrac * B.totalDemand * B.capacityRatio + (1 - E.midFrac) * B.totalDemand := by
  have hsplit : E.tD - E.tA = (E.tC - E.tB) + ((E.tB - E.tA) + (E.tD - E.tC)) := by ring
  rw [hsplit, mul_add, E.early_add_late_duration,
    mul_div_cancel₀ _ B.hCapacity_pos.ne']
  congr 1
  rw [midFrac_def, Bottleneck.capacityRatio_def, ← B.demand_div_arrivalRate]
  have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
  have hLam : B.totalDemand ≠ 0 := B.hDemand_pos.ne'
  field_simp

private lemma quad_penalty_diff (E : BottleneckTolledEq B) :
    B.capacity *
        (B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
          B.latePenalty * (E.tD - E.tC) ^ 2 / 2) -
      B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - E.midFrac) ^ 2 =
    B.capacity * (B.earlyPenalty * (E.tB - E.tA) - B.latePenalty * (E.tD - E.tC)) ^ 2 /
      (2 * (B.earlyPenalty + B.latePenalty)) := by
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  have hxy : (1 - E.midFrac) * B.totalDemand =
      B.capacity * ((E.tB - E.tA) + (E.tD - E.tC)) := by
    rw [E.early_add_late_duration, mul_div_cancel₀ _ hμ]
  rw [Bottleneck.schedCoeff_def]
  have hterm :
      B.totalDemand ^ 2 / (2 * B.capacity) *
          (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)) *
          (1 - E.midFrac) ^ 2 =
        ((1 - E.midFrac) * B.totalDemand) ^ 2 * (B.earlyPenalty * B.latePenalty) /
          (2 * B.capacity * (B.earlyPenalty + B.latePenalty)) := by
    field_simp
  rw [hterm, hxy]
  field_simp
  ring

/-- Quadratic schedule-delay penalty minimization over the early/late split for fixed total
early-plus-late crossing duration `(1 - f) Λ / μ`. -/
theorem quad_penalty_ge (E : BottleneckTolledEq B) :
    B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - E.midFrac) ^ 2 ≤
      B.capacity *
        (B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
          B.latePenalty * (E.tD - E.tC) ^ 2 / 2) := by
  have hdiff := E.quad_penalty_diff
  have hnonneg :
      0 ≤ B.capacity * (B.earlyPenalty * (E.tB - E.tA) - B.latePenalty * (E.tD - E.tC)) ^ 2 /
        (2 * (B.earlyPenalty + B.latePenalty)) :=
    div_nonneg (mul_nonneg B.hCapacity_pos.le (sq_nonneg _))
      (mul_nonneg (by norm_num) B.early_add_late_pos.le)
  linarith

/-- Equality holds in `quad_penalty_ge` iff early and late crossing durations are split in the
inverse ratio `L : e` of their schedule-delay penalties. -/
theorem quad_penalty_eq_iff (E : BottleneckTolledEq B) :
    B.capacity *
        (B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
          B.latePenalty * (E.tD - E.tC) ^ 2 / 2) =
      B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - E.midFrac) ^ 2 ↔
      E.tB - E.tA =
          B.latePenalty / (B.earlyPenalty + B.latePenalty) *
            ((1 - E.midFrac) * B.totalDemand / B.capacity) ∧
        E.tD - E.tC =
          B.earlyPenalty / (B.earlyPenalty + B.latePenalty) *
            ((1 - E.midFrac) * B.totalDemand / B.capacity) := by
  set x := E.tB - E.tA
  set y := E.tD - E.tC
  set S := (1 - E.midFrac) * B.totalDemand / B.capacity
  have hsum : x + y = S := E.early_add_late_duration
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  have hdiff_id := E.quad_penalty_diff
  constructor
  · intro heq
    have hzero : B.capacity * (B.earlyPenalty * x - B.latePenalty * y) ^ 2 /
        (2 * (B.earlyPenalty + B.latePenalty)) = 0 := by linarith
    have hnum : B.capacity * (B.earlyPenalty * x - B.latePenalty * y) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (mul_ne_zero two_ne_zero heL)
    have hsq0 : (B.earlyPenalty * x - B.latePenalty * y) ^ 2 = 0 :=
      (mul_eq_zero.mp hnum).resolve_left hμ
    have hlin : B.earlyPenalty * x = B.latePenalty * y := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    constructor
    · have : (B.earlyPenalty + B.latePenalty) * x = B.latePenalty * S := by
        rw [← hsum]; linarith
      field_simp
      linarith
    · have : (B.earlyPenalty + B.latePenalty) * y = B.earlyPenalty * S := by
        rw [← hsum]; linarith
      field_simp
      linarith
  · rintro ⟨hx, hy⟩
    have hlin : B.earlyPenalty * x - B.latePenalty * y = 0 := by
      rw [hx, hy]
      ring
    rw [hlin, zero_pow two_ne_zero, mul_zero, zero_div] at hdiff_id
    linarith

/-- Nonnegativity of tolls and waiting times enforces the lower bound
`1 - min ((z_T - z_C) / T_C) 1 ≤ f` on the middle plateau fraction `f`
(constraint in equation `eq:constrained-dynamic-rev-opt`). -/
theorem midFrac_ge_constraint (E : BottleneckTolledEq B) :
    1 - min (B.costDiff / B.maxWaitNoOutside) 1 ≤ E.midFrac := by
  have hA : 0 ≤ E.peakCost - B.earlyPenalty * (E.tB - E.tA) := by
    have htA : E.tA ∈ Set.Icc E.tA E.tD := ⟨le_rfl, E.tA_le_tD⟩
    rw [← E.hSum_early E.tA ⟨le_rfl, E.tA_le_tB⟩]
    exact add_nonneg (E.hWait_nonneg E.tA htA) (E.hToll_nonneg E.tA htA)
  have hD : 0 ≤ E.peakCost - B.latePenalty * (E.tD - E.tC) := by
    have htD : E.tD ∈ Set.Icc E.tA E.tD := ⟨E.tA_le_tD, le_rfl⟩
    rw [← E.hSum_late E.tD ⟨E.tC_le_tD, le_rfl⟩]
    exact add_nonneg (E.hWait_nonneg E.tD htD) (E.hToll_nonneg E.tD htD)
  have hE_le : E.tB - E.tA ≤ B.costDiff / B.earlyPenalty := by
    rw [le_div_iff₀ B.hEarly_pos]
    linarith [E.hPeak_le]
  have hL_le : E.tD - E.tC ≤ B.costDiff / B.latePenalty := by
    rw [le_div_iff₀ B.hLate_pos]
    linarith [E.hPeak_le]
  have hsum_le : (1 - E.midFrac) * B.totalDemand / B.capacity ≤
      B.costDiff * B.schedCoeff⁻¹ := by
    rw [← E.early_add_late_duration, B.inv_schedCoeff]
    calc
      (E.tB - E.tA) + (E.tD - E.tC) ≤
          B.costDiff / B.earlyPenalty + B.costDiff / B.latePenalty := add_le_add hE_le hL_le
      _ = B.costDiff * (1 / B.earlyPenalty + 1 / B.latePenalty) := by ring
  have h1 : 1 - E.midFrac ≤ B.costDiff / B.maxWaitNoOutside := by
    rw [le_div_iff₀ B.maxWaitNoOutside_pos, B.maxWaitNoOutside_eq_mul_schedCoeff]
    have h := mul_le_mul_of_nonneg_right hsum_le B.schedCoeff_pos.le
    rw [mul_assoc, inv_mul_cancel₀ B.schedCoeff_pos.ne', mul_one] at h
    calc
      (1 - E.midFrac) * (B.totalDemand / B.capacity * B.schedCoeff) =
          (1 - E.midFrac) * B.totalDemand / B.capacity * B.schedCoeff := by ring
      _ ≤ B.costDiff := h
  have h2 : 1 - E.midFrac ≤ 1 := by linarith [E.midFrac_nonneg]
  linarith [le_min h1 h2]

end BottleneckTolledEq

/-! ### Reduced single-variable objective `R(f)` and optimal fraction `f*` -/

/-- Reduced dynamic revenue objective `R(f)` as a quadratic function of the middle plateau
fraction `f` (equation `eq:rev-exp-f`). -/
noncomputable def dynamicRevOfFrac (B : Bottleneck) (f : ℝ) : ℝ :=
  B.costDiff * (f * B.totalDemand * B.capacityRatio + (1 - f) * B.totalDemand) -
    B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - f) ^ 2

lemma dynamicRevOfFrac_def (B : Bottleneck) (f : ℝ) :
    dynamicRevOfFrac B f =
      B.costDiff * (f * B.totalDemand * B.capacityRatio + (1 - f) * B.totalDemand) -
        B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - f) ^ 2 := by rfl

/-- Every admissible tolled equilibrium schedule has revenue bounded above by
`dynamicRevOfFrac B E.midFrac`. -/
theorem BottleneckTolledEq.revenue_le_dynamicRevOfFrac {B : Bottleneck}
    (E : BottleneckTolledEq B) :
    E.revenue ≤ dynamicRevOfFrac B E.midFrac := by
  have h1 : E.revenue ≤ E.zeroWaitLift.revenue := E.revenue_le_zeroWaitLift
  have h2 : E.zeroWaitLift.revenue =
      B.capacity *
        (E.peakCost * (E.tD - E.tA) -
          B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 -
          B.latePenalty * (E.tD - E.tC) ^ 2 / 2) :=
    E.zeroWaitLift.revenue_eq_of_zero_wait (fun _ _ ↦ rfl)
  have hdur : 0 ≤ B.capacity * (E.tD - E.tA) :=
    mul_nonneg B.hCapacity_pos.le (sub_nonneg.mpr E.tA_le_tD)
  have hpeak : E.peakCost * (B.capacity * (E.tD - E.tA)) ≤
      B.costDiff * (B.capacity * (E.tD - E.tA)) :=
    mul_le_mul_of_nonneg_right E.hPeak_le hdur
  rw [E.capacity_mul_total_duration] at hpeak
  have hquad := E.quad_penalty_ge
  rw [dynamicRevOfFrac_def]
  have hrew :
      B.capacity *
          (E.peakCost * (E.tD - E.tA) -
            B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 -
            B.latePenalty * (E.tD - E.tC) ^ 2 / 2) =
        E.peakCost * (B.capacity * (E.tD - E.tA)) -
          B.capacity *
            (B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
              B.latePenalty * (E.tD - E.tC) ^ 2 / 2) := by ring
  rw [E.capacity_mul_total_duration] at hrew
  linarith

/-- Optimal middle-plateau fraction `f*` in Theorem `thm:rev-opt-dynamic-tolls`. -/
noncomputable def optDynamicFrac (B : Bottleneck) : ℝ :=
  max
    (1 - B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) /
        (B.totalDemand * B.earlyPenalty * B.latePenalty) *
        (1 - B.capacity / B.arrivalRate))
    0

lemma optDynamicFrac_def (B : Bottleneck) :
    optDynamicFrac B =
      max
        (1 - B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) /
            (B.totalDemand * B.earlyPenalty * B.latePenalty) *
            (1 - B.capacity / B.arrivalRate))
        0 := by rfl

/-- Unconstrained optimal non-plateau share `1 - f_0 = (z_T - z_C) / dynamicThreshold`. -/
private lemma unconstrained_share_eq_div_threshold (B : Bottleneck) (hc : B.IsCongested) :
    B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) /
        (B.totalDemand * B.earlyPenalty * B.latePenalty) *
        (1 - B.capacity / B.arrivalRate) =
      B.costDiff / B.dynamicThreshold := by
  rw [B.dynamicThreshold_eq_maxWait_div hc, Bottleneck.maxWaitNoOutside_def,
    Bottleneck.capacityRatio_def]
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
  have hLam : B.totalDemand ≠ 0 := B.hDemand_pos.ne'
  have he : B.earlyPenalty ≠ 0 := B.hEarly_pos.ne'
  have hL : B.latePenalty ≠ 0 := B.hLate_pos.ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  have hsub : 1 - B.capacity / B.arrivalRate ≠ 0 := by
    rw [← Bottleneck.capacityRatio_def]
    exact (B.one_sub_capacityRatio_pos hc).ne'
  field_simp

private lemma dynamicThreshold_pos (B : Bottleneck) (hc : B.IsCongested) :
    0 < B.dynamicThreshold := by
  rw [B.dynamicThreshold_eq_maxWait_div hc]
  exact div_pos B.maxWaitNoOutside_pos (B.one_sub_capacityRatio_pos hc)

lemma optDynamicFrac_eq_max_div (B : Bottleneck) (hc : B.IsCongested) :
    optDynamicFrac B = max (1 - B.costDiff / B.dynamicThreshold) 0 := by
  rw [optDynamicFrac_def, unconstrained_share_eq_div_threshold B hc]

lemma optDynamicFrac_nonneg (B : Bottleneck) : 0 ≤ optDynamicFrac B := by
  rw [optDynamicFrac_def]
  exact le_max_right _ _

lemma optDynamicFrac_le_one (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff) :
    optDynamicFrac B ≤ 1 := by
  rw [optDynamicFrac_eq_max_div B hc]
  exact max_le (sub_le_self 1 (div_nonneg hdiff (dynamicThreshold_pos B hc).le)) zero_le_one

lemma one_sub_optDynamicFrac_eq_min (B : Bottleneck) (hc : B.IsCongested) :
    1 - optDynamicFrac B = min (B.costDiff / B.dynamicThreshold) 1 := by
  rw [optDynamicFrac_eq_max_div B hc]
  by_cases h : B.costDiff / B.dynamicThreshold ≤ 1
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]
    ring
  · push Not at h
    rw [max_eq_right (sub_nonpos.mpr h.le), min_eq_right h.le]
    ring

/-- The optimal fraction `f*` satisfies the toll-nonnegativity lower bound of equation
`eq:constrained-dynamic-rev-opt`. -/
lemma optDynamicFrac_ge_constraint (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    1 - min (B.costDiff / B.maxWaitNoOutside) 1 ≤ optDynamicFrac B := by
  have hmin : 1 - optDynamicFrac B ≤ min (B.costDiff / B.maxWaitNoOutside) 1 := by
    rw [one_sub_optDynamicFrac_eq_min B hc]
    refine min_le_min ?_ le_rfl
    rw [B.dynamicThreshold_eq_maxWait_div hc, div_div_eq_mul_div,
      mul_div_right_comm]
    exact mul_le_of_le_one_right (div_nonneg hdiff B.maxWaitNoOutside_pos.le)
      (by linarith [B.capacityRatio_pos])
  linarith

/-- Global optimality of `optDynamicFrac B` for the reduced quadratic objective
`dynamicRevOfFrac B` over all `f ≥ 0`. -/
theorem dynamicRevOfFrac_le_opt (B : Bottleneck) (hc : B.IsCongested) {f : ℝ} (hf : 0 ≤ f) :
    dynamicRevOfFrac B f ≤ dynamicRevOfFrac B (optDynamicFrac B) := by
  set u := 1 - f
  set u₀ := B.costDiff / B.dynamicThreshold
  set uStar := 1 - optDynamicFrac B
  have huStar : uStar = min u₀ 1 := one_sub_optDynamicFrac_eq_min B hc
  have hB_pos : 0 < B.totalDemand * B.maxWaitNoOutside :=
    mul_pos B.hDemand_pos B.maxWaitNoOutside_pos
  have hquad_id : ∀ x : ℝ,
      dynamicRevOfFrac B x =
        B.costDiff * B.totalDemand * B.capacityRatio +
          (B.totalDemand * B.maxWaitNoOutside) * (u₀ * (1 - x) - (1 - x) ^ 2 / 2) := by
    intro x
    rw [dynamicRevOfFrac_def, B.maxWaitNoOutside_eq_mul_schedCoeff]
    have hcoeff : B.costDiff * B.totalDemand * (1 - B.capacityRatio) =
        B.totalDemand * (B.totalDemand / B.capacity * B.schedCoeff) * u₀ := by
      dsimp only [u₀]
      rw [B.dynamicThreshold_eq_maxWait_div hc, B.maxWaitNoOutside_eq_mul_schedCoeff]
      have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
      have hLam : B.totalDemand ≠ 0 := B.hDemand_pos.ne'
      have hs : B.schedCoeff ≠ 0 := B.schedCoeff_pos.ne'
      field_simp
    calc
      B.costDiff * (x * B.totalDemand * B.capacityRatio + (1 - x) * B.totalDemand) -
          B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - x) ^ 2 =
        B.costDiff * B.totalDemand * B.capacityRatio +
          (B.costDiff * B.totalDemand * (1 - B.capacityRatio)) * (1 - x) -
          B.totalDemand * (B.totalDemand / B.capacity * B.schedCoeff) * ((1 - x) ^ 2 / 2) := by
        ring
      _ = B.costDiff * B.totalDemand * B.capacityRatio +
          B.totalDemand * (B.totalDemand / B.capacity * B.schedCoeff) *
            (u₀ * (1 - x) - (1 - x) ^ 2 / 2) := by
        rw [hcoeff]
        ring
  rw [hquad_id f, hquad_id (optDynamicFrac B)]
  have hdiff_quad :
      (u₀ * uStar - uStar ^ 2 / 2) - (u₀ * u - u ^ 2 / 2) =
        ((uStar - u) ^ 2 + 2 * (u₀ - uStar) * (uStar - u)) / 2 := by ring
  have hnonneg : 0 ≤ (uStar - u) ^ 2 + 2 * (u₀ - uStar) * (uStar - u) := by
    by_cases h : u₀ ≤ 1
    · have : uStar = u₀ := by rw [huStar, min_eq_left h]
      rw [this]
      nlinarith
    · push Not at h
      have h1 : uStar = 1 := by rw [huStar, min_eq_right h.le]
      have hu_le : u ≤ 1 := by dsimp only [u]; linarith
      rw [h1]
      nlinarith
  have hge : u₀ * u - u ^ 2 / 2 ≤ u₀ * uStar - uStar ^ 2 / 2 := by
    linarith [div_nonneg hnonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

/-! ### Explicit optimal dynamic tolling schedule (`thm:rev-opt-dynamic-tolls`) -/

/-- Optimal early crossing duration `tB* - tA* = (L / (e + L)) ((1 - f*) Λ / μ)`. -/
noncomputable def optDynamicEarlyDur (B : Bottleneck) : ℝ :=
  B.latePenalty / (B.earlyPenalty + B.latePenalty) *
    ((1 - optDynamicFrac B) * B.totalDemand / B.capacity)

lemma optDynamicEarlyDur_def (B : Bottleneck) :
    optDynamicEarlyDur B =
      B.latePenalty / (B.earlyPenalty + B.latePenalty) *
        ((1 - optDynamicFrac B) * B.totalDemand / B.capacity) := by rfl

/-- Optimal late crossing duration `tD* - tC* = (e / (e + L)) ((1 - f*) Λ / μ)`. -/
noncomputable def optDynamicLateDur (B : Bottleneck) : ℝ :=
  B.earlyPenalty / (B.earlyPenalty + B.latePenalty) *
    ((1 - optDynamicFrac B) * B.totalDemand / B.capacity)

lemma optDynamicLateDur_def (B : Bottleneck) :
    optDynamicLateDur B =
      B.earlyPenalty / (B.earlyPenalty + B.latePenalty) *
        ((1 - optDynamicFrac B) * B.totalDemand / B.capacity) := by rfl

/-- Start `tB*` of the optimal dynamic toll plateau. -/
noncomputable def optDynamicTB (B : Bottleneck) : ℝ :=
  B.t₁ + B.capacityRatio * optDynamicEarlyDur B

lemma optDynamicTB_def (B : Bottleneck) :
    optDynamicTB B = B.t₁ + B.capacityRatio * optDynamicEarlyDur B := by rfl

/-- First crossing time `tA*` under the revenue-optimal dynamic toll. -/
noncomputable def optDynamicTA (B : Bottleneck) : ℝ :=
  optDynamicTB B - optDynamicEarlyDur B

lemma optDynamicTA_def (B : Bottleneck) :
    optDynamicTA B = optDynamicTB B - optDynamicEarlyDur B := by rfl

/-- End `tC*` of the optimal dynamic toll plateau. -/
noncomputable def optDynamicTC (B : Bottleneck) : ℝ :=
  B.t₂ - B.capacityRatio * optDynamicLateDur B

lemma optDynamicTC_def (B : Bottleneck) :
    optDynamicTC B = B.t₂ - B.capacityRatio * optDynamicLateDur B := by rfl

/-- Last crossing time `tD*` under the revenue-optimal dynamic toll. -/
noncomputable def optDynamicTD (B : Bottleneck) : ℝ :=
  optDynamicTC B + optDynamicLateDur B

lemma optDynamicTD_def (B : Bottleneck) :
    optDynamicTD B = optDynamicTC B + optDynamicLateDur B := by rfl

lemma optDynamicEarlyDur_nonneg (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    0 ≤ optDynamicEarlyDur B := by
  rw [optDynamicEarlyDur_def]
  exact mul_nonneg (div_nonneg B.hLate_pos.le B.early_add_late_pos.le)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr (optDynamicFrac_le_one B hc hdiff))
      B.hDemand_pos.le) B.hCapacity_pos.le)

lemma optDynamicLateDur_nonneg (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    0 ≤ optDynamicLateDur B := by
  rw [optDynamicLateDur_def]
  exact mul_nonneg (div_nonneg B.hEarly_pos.le B.early_add_late_pos.le)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr (optDynamicFrac_le_one B hc hdiff))
      B.hDemand_pos.le) B.hCapacity_pos.le)

lemma optDynamicTB_sub_tA (B : Bottleneck) :
    optDynamicTB B - optDynamicTA B = optDynamicEarlyDur B := by
  rw [optDynamicTA_def]
  ring

lemma optDynamicTD_sub_tC (B : Bottleneck) :
    optDynamicTD B - optDynamicTC B = optDynamicLateDur B := by
  rw [optDynamicTD_def]
  ring

lemma optDynamicTC_sub_tB (B : Bottleneck) :
    optDynamicTC B - optDynamicTB B = optDynamicFrac B * B.rushDuration := by
  rw [optDynamicTC_def, optDynamicTB_def, optDynamicEarlyDur_def, optDynamicLateDur_def,
    Bottleneck.capacityRatio_def, ← B.demand_div_arrivalRate]
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  have hd : B.t₂ - B.t₁ = B.totalDemand / B.arrivalRate := by
    rw [← Bottleneck.rushDuration_def, B.demand_div_arrivalRate]
  calc
    B.t₂ - B.capacity / B.arrivalRate *
        (B.earlyPenalty / (B.earlyPenalty + B.latePenalty) *
          ((1 - optDynamicFrac B) * B.totalDemand / B.capacity)) -
      (B.t₁ + B.capacity / B.arrivalRate *
        (B.latePenalty / (B.earlyPenalty + B.latePenalty) *
          ((1 - optDynamicFrac B) * B.totalDemand / B.capacity))) =
      (B.t₂ - B.t₁) -
        B.capacity / B.arrivalRate *
          ((B.earlyPenalty + B.latePenalty) / (B.earlyPenalty + B.latePenalty)) *
          ((1 - optDynamicFrac B) * B.totalDemand / B.capacity) := by ring
    _ = B.totalDemand / B.arrivalRate -
          (1 - optDynamicFrac B) * (B.totalDemand / B.arrivalRate) := by
      rw [hd]
      field_simp
    _ = optDynamicFrac B * (B.totalDemand / B.arrivalRate) := by ring

/-- The plateau `[tB*, tC*]` occupies exact fraction `f*` of `[t₁, t₂]`. -/
lemma optDynamic_plateau_frac (B : Bottleneck) :
    (optDynamicTC B - optDynamicTB B) / (B.t₂ - B.t₁) = optDynamicFrac B := by
  rw [optDynamicTC_sub_tB, Bottleneck.rushDuration_def,
    mul_div_cancel_right₀ _ (sub_pos.mpr B.ht_lt).ne']

/-- Revenue-optimal dynamic tolling policy `τ_d*(t)` (`thm:rev-opt-dynamic-tolls`,
`arxiv_oct2026.tex:657-665`): constant at `z_T - z_C` on `[tB*, tC*]`, linearly decreasing
with slopes `e` for `t < tB*` and `-L` for `t > tC*` until reaching zero, and zero
thereafter:
`τ_d*(t) = max 0 (z_T - z_C - e (tB* - t)_+ - L (t - tC*)_+)`. -/
noncomputable def optDynamicToll (B : Bottleneck) (t : ℝ) : ℝ :=
  max 0
    (B.costDiff - B.earlyPenalty * max (optDynamicTB B - t) 0 -
      B.latePenalty * max (t - optDynamicTC B) 0)

lemma optDynamicToll_def (B : Bottleneck) (t : ℝ) :
    optDynamicToll B t =
      max 0
        (B.costDiff - B.earlyPenalty * max (optDynamicTB B - t) 0 -
          B.latePenalty * max (t - optDynamicTC B) 0) := by rfl

private lemma optDynamic_breakpoints_ordered (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    optDynamicTA B ≤ B.t₁ ∧ B.t₁ ≤ optDynamicTB B ∧
      optDynamicTB B ≤ optDynamicTC B ∧ optDynamicTC B ≤ B.t₂ ∧
      B.t₂ ≤ optDynamicTD B := by
  have hdE := optDynamicEarlyDur_nonneg B hc hdiff
  have hdL := optDynamicLateDur_nonneg B hc hdiff
  have hr_pos := B.capacityRatio_pos
  have h1r_pos := B.one_sub_capacityRatio_pos hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [optDynamicTA_def, optDynamicTB_def]
    nlinarith
  · rw [optDynamicTB_def]
    nlinarith
  · have h := optDynamicTC_sub_tB B
    have hnn : 0 ≤ optDynamicFrac B * B.rushDuration :=
      mul_nonneg (optDynamicFrac_nonneg B) B.rushDuration_pos.le
    linarith
  · rw [optDynamicTC_def]
    nlinarith
  · rw [optDynamicTD_def, optDynamicTC_def]
    nlinarith

private lemma optDynamicToll_trap_nonneg (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) {t : ℝ} (ht : t ∈ Set.Icc (optDynamicTA B) (optDynamicTD B)) :
    0 ≤ B.costDiff - B.earlyPenalty * max (optDynamicTB B - t) 0 -
      B.latePenalty * max (t - optDynamicTC B) 0 := by
  have hbound : (1 - optDynamicFrac B) * B.maxWaitNoOutside ≤ B.costDiff := by
    have h1 : 1 - optDynamicFrac B ≤ B.costDiff / B.dynamicThreshold := by
      rw [one_sub_optDynamicFrac_eq_min B hc]
      exact min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 B.maxWaitNoOutside_pos.le
    rw [B.dynamicThreshold_eq_maxWait_div hc, div_div_eq_mul_div,
      div_mul_cancel₀ _ B.maxWaitNoOutside_pos.ne'] at h2
    have h3 : B.costDiff * (1 - B.capacityRatio) ≤ B.costDiff :=
      mul_le_of_le_one_right hdiff (by linarith [B.capacityRatio_pos])
    exact h2.trans h3
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  have hE_eq : B.earlyPenalty * optDynamicEarlyDur B =
      (1 - optDynamicFrac B) * B.maxWaitNoOutside := by
    rw [optDynamicEarlyDur_def, Bottleneck.maxWaitNoOutside_def]
    field_simp
  have hL_eq : B.latePenalty * optDynamicLateDur B =
      (1 - optDynamicFrac B) * B.maxWaitNoOutside := by
    rw [optDynamicLateDur_def, Bottleneck.maxWaitNoOutside_def]
    field_simp
  obtain ⟨_, _, hBC, _, _⟩ := optDynamic_breakpoints_ordered B hc hdiff
  by_cases h1 : t ≤ optDynamicTB B
  · rw [max_eq_left (sub_nonneg.mpr h1),
      max_eq_right (sub_nonpos.mpr (h1.trans hBC))]
    have hle : optDynamicTB B - t ≤ optDynamicEarlyDur B := by
      rw [← optDynamicTB_sub_tA]; linarith [ht.1]
    nlinarith [B.hEarly_pos]
  · push Not at h1
    by_cases h2 : t ≤ optDynamicTC B
    · rw [max_eq_right (sub_nonpos.mpr h1.le), max_eq_right (sub_nonpos.mpr h2)]
      linarith
    · push Not at h2
      rw [max_eq_right (sub_nonpos.mpr h1.le), max_eq_left (sub_nonneg.mpr h2.le)]
      have hle : t - optDynamicTC B ≤ optDynamicLateDur B := by
        rw [← optDynamicTD_sub_tC]; linarith [ht.2]
      nlinarith [B.hLate_pos]

private lemma optDynamicToll_eq_trap (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) {t : ℝ} (ht : t ∈ Set.Icc (optDynamicTA B) (optDynamicTD B)) :
    optDynamicToll B t =
      B.costDiff - B.earlyPenalty * max (optDynamicTB B - t) 0 -
        B.latePenalty * max (t - optDynamicTC B) 0 := by
  rw [optDynamicToll_def, max_eq_right (optDynamicToll_trap_nonneg B hc hdiff ht)]

lemma optDynamicToll_early (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff)
    {t : ℝ} (ht : t ∈ Set.Icc (optDynamicTA B) (optDynamicTB B)) :
    optDynamicToll B t = B.costDiff - B.earlyPenalty * (optDynamicTB B - t) := by
  obtain ⟨_, _, hBC, hC2, h2D⟩ := optDynamic_breakpoints_ordered B hc hdiff
  have htAD : t ∈ Set.Icc (optDynamicTA B) (optDynamicTD B) :=
    ⟨ht.1, ht.2.trans (hBC.trans (hC2.trans h2D))⟩
  rw [optDynamicToll_eq_trap B hc hdiff htAD,
    max_eq_left (sub_nonneg.mpr ht.2),
    max_eq_right (sub_nonpos.mpr (ht.2.trans hBC))]
  ring

lemma optDynamicToll_mid (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff)
    {t : ℝ} (ht : t ∈ Set.Icc (optDynamicTB B) (optDynamicTC B)) :
    optDynamicToll B t = B.costDiff := by
  obtain ⟨hA1, h1B, _, hC2, h2D⟩ := optDynamic_breakpoints_ordered B hc hdiff
  have htAD : t ∈ Set.Icc (optDynamicTA B) (optDynamicTD B) :=
    ⟨(hA1.trans h1B).trans ht.1, ht.2.trans (hC2.trans h2D)⟩
  rw [optDynamicToll_eq_trap B hc hdiff htAD,
    max_eq_right (sub_nonpos.mpr ht.1),
    max_eq_right (sub_nonpos.mpr ht.2)]
  ring

lemma optDynamicToll_late (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff)
    {t : ℝ} (ht : t ∈ Set.Icc (optDynamicTC B) (optDynamicTD B)) :
    optDynamicToll B t = B.costDiff - B.latePenalty * (t - optDynamicTC B) := by
  obtain ⟨hA1, h1B, hBC, _, _⟩ := optDynamic_breakpoints_ordered B hc hdiff
  have htAD : t ∈ Set.Icc (optDynamicTA B) (optDynamicTD B) :=
    ⟨((hA1.trans h1B).trans hBC).trans ht.1, ht.2⟩
  rw [optDynamicToll_eq_trap B hc hdiff htAD,
    max_eq_right (sub_nonpos.mpr (hBC.trans ht.1)),
    max_eq_left (sub_nonneg.mpr ht.1)]
  ring

/-- Linear extension of `optDynamicToll` for `t < tA*` (`arxiv_oct2026.tex:664`): decreases
linearly leftward with slope `e` until reaching `0`, and stays `0` thereafter. -/
lemma optDynamicToll_lt_tA (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff)
    {t : ℝ} (ht : t < optDynamicTA B) :
    optDynamicToll B t = max 0 (B.costDiff - B.earlyPenalty * (optDynamicTB B - t)) := by
  obtain ⟨_, _, hBC, _, _⟩ := optDynamic_breakpoints_ordered B hc hdiff
  have hAB : optDynamicTA B ≤ optDynamicTB B := by
    rw [optDynamicTA_def]
    exact sub_le_self _ (optDynamicEarlyDur_nonneg B hc hdiff)
  have htB : t ≤ optDynamicTB B := ht.le.trans hAB
  have htC : t ≤ optDynamicTC B := htB.trans hBC
  rw [optDynamicToll_def, max_eq_left (sub_nonneg.mpr htB),
    max_eq_right (sub_nonpos.mpr htC), mul_zero, sub_zero]

/-- Linear extension of `optDynamicToll` for `t > tD*` (`arxiv_oct2026.tex:664`): decreases
linearly rightward with slope `-L` until reaching `0`, and stays `0` thereafter. -/
lemma optDynamicToll_gt_tD (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff)
    {t : ℝ} (ht : optDynamicTD B < t) :
    optDynamicToll B t = max 0 (B.costDiff - B.latePenalty * (t - optDynamicTC B)) := by
  obtain ⟨_, _, hBC, _, _⟩ := optDynamic_breakpoints_ordered B hc hdiff
  have hCD : optDynamicTC B ≤ optDynamicTD B := by
    rw [optDynamicTD_def]
    exact le_add_of_nonneg_right (optDynamicLateDur_nonneg B hc hdiff)
  have htC : optDynamicTC B ≤ t := hCD.trans ht.le
  have htB : optDynamicTB B ≤ t := hBC.trans htC
  rw [optDynamicToll_def, max_eq_right (sub_nonpos.mpr htB), mul_zero, sub_zero,
    max_eq_left (sub_nonneg.mpr htC)]

lemma optDynamicToll_nonneg (B : Bottleneck) (t : ℝ) :
    0 ≤ optDynamicToll B t := by
  rw [optDynamicToll_def]
  exact le_max_left _ _

/-- Admissible zero-wait equilibrium schedule induced by `optDynamicToll B`
(Theorem `thm:rev-opt-dynamic-tolls`). -/
noncomputable def optDynamicEq (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) : BottleneckTolledEq B where
  wait := fun _ ↦ 0
  toll := optDynamicToll B
  tA := optDynamicTA B
  tB := optDynamicTB B
  tC := optDynamicTC B
  tD := optDynamicTD B
  peakCost := B.costDiff
  htA_le_t₁ := (optDynamic_breakpoints_ordered B hc hdiff).1
  ht₁_le_tB := (optDynamic_breakpoints_ordered B hc hdiff).2.1
  htB_le_tC := (optDynamic_breakpoints_ordered B hc hdiff).2.2.1
  htC_le_t₂ := (optDynamic_breakpoints_ordered B hc hdiff).2.2.2.1
  ht₂_le_tD := (optDynamic_breakpoints_ordered B hc hdiff).2.2.2.2
  hPeak_le := le_rfl
  hPeak_eq_of_lt := fun _ ↦ rfl
  hWait_nonneg := fun _ _ ↦ le_rfl
  hToll_nonneg := fun t _ ↦ optDynamicToll_nonneg B t
  hSum_early := fun t ht ↦ by rw [zero_add, optDynamicToll_early B hc hdiff ht]
  hSum_mid := fun t ht ↦ by rw [zero_add, optDynamicToll_mid B hc hdiff ht]
  hSum_late := fun t ht ↦ by rw [zero_add, optDynamicToll_late B hc hdiff ht]
  hMass_early := by
    rw [optDynamicTB_sub_tA, optDynamicTB_def, add_sub_cancel_left,
      Bottleneck.capacityRatio_def, ← mul_assoc,
      mul_div_cancel₀ _ B.arrivalRate_pos.ne']
  hMass_late := by
    rw [optDynamicTD_sub_tC, optDynamicTC_def, sub_sub_cancel,
      Bottleneck.capacityRatio_def, ← mul_assoc,
      mul_div_cancel₀ _ B.arrivalRate_pos.ne']
  hToll_int :=
    (continuous_const.max
      (trapezoid_profile_continuous B.costDiff B.earlyPenalty B.latePenalty
        (optDynamicTB B) (optDynamicTC B))).intervalIntegrable _ _

lemma optDynamicEq_midFrac (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff) :
    (optDynamicEq B hc hdiff).midFrac = optDynamicFrac B := by
  rw [BottleneckTolledEq.midFrac_def, Bottleneck.rushDuration_def]
  exact optDynamic_plateau_frac B

/-- Exact revenue of `optDynamicEq` equals `dynamicRevOfFrac B (optDynamicFrac B)`. -/
theorem optDynamicEq_revenue_eq_dynamicRevOfFrac (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    (optDynamicEq B hc hdiff).revenue = dynamicRevOfFrac B (optDynamicFrac B) := by
  set E := optDynamicEq B hc hdiff
  have hrev : E.revenue =
      B.capacity *
        (E.peakCost * (E.tD - E.tA) -
          B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 -
          B.latePenalty * (E.tD - E.tC) ^ 2 / 2) :=
    E.revenue_eq_of_zero_wait (fun _ _ ↦ rfl)
  have hquad :
      B.capacity *
          (B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
            B.latePenalty * (E.tD - E.tC) ^ 2 / 2) =
        B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - E.midFrac) ^ 2 := by
    rw [E.quad_penalty_eq_iff, optDynamicEq_midFrac B hc hdiff]
    exact ⟨optDynamicTB_sub_tA B, optDynamicTD_sub_tC B⟩
  have hdur : B.capacity * (E.tD - E.tA) =
      E.midFrac * B.totalDemand * B.capacityRatio + (1 - E.midFrac) * B.totalDemand :=
    E.capacity_mul_total_duration
  rw [hrev, dynamicRevOfFrac_def, ← optDynamicEq_midFrac B hc hdiff]
  have hpeak : E.peakCost = B.costDiff := rfl
  rw [hpeak]
  have hrew :
      B.capacity *
          (B.costDiff * (E.tD - E.tA) -
            B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 -
            B.latePenalty * (E.tD - E.tC) ^ 2 / 2) =
        B.costDiff * (B.capacity * (E.tD - E.tA)) -
          B.capacity *
            (B.earlyPenalty * (E.tB - E.tA) ^ 2 / 2 +
              B.latePenalty * (E.tD - E.tC) ^ 2 / 2) := by ring
  rw [hrew, hdur, hquad]

/-- **Theorem `thm:rev-opt-dynamic-tolls` (Global Optimality):** Among all admissible tolled
equilibrium schedules `E : BottleneckTolledEq B`, `optDynamicEq B hc hdiff` maximizes
cumulative toll revenue. -/
theorem optDynamicEq_maximizes_revenue (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) (E : BottleneckTolledEq B) :
    E.revenue ≤ (optDynamicEq B hc hdiff).revenue := by
  rw [optDynamicEq_revenue_eq_dynamicRevOfFrac B hc hdiff]
  exact E.revenue_le_dynamicRevOfFrac.trans
    (dynamicRevOfFrac_le_opt B hc E.midFrac_nonneg)

/-! ### Two-regime closed-form optimal revenue (`eq:dynamic-opt-rev`) -/

/-- Closed-form two-regime revenue `R*` of the optimal dynamic tolling policy
(equation `eq:dynamic-opt-rev`). -/
noncomputable def optDynamicRev (B : Bottleneck) : ℝ :=
  if B.costDiff ≤ B.dynamicThreshold then
    B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) +
      B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
        (2 * B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) ^ 2
  else
    B.costDiff * B.totalDemand -
      B.totalDemand ^ 2 / (2 * B.capacity) *
        (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty))

lemma optDynamicRev_def (B : Bottleneck) :
    optDynamicRev B =
      if B.costDiff ≤ B.dynamicThreshold then
        B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) +
          B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
            (2 * B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) ^ 2
      else
        B.costDiff * B.totalDemand -
          B.totalDemand ^ 2 / (2 * B.capacity) *
            (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by rfl

/-- In the interior regime `z_T - z_C ≤ dynamicThreshold`, the optimal dynamic revenue equals the
first branch of equation `eq:dynamic-opt-rev`. -/
theorem optDynamicEq_revenue_of_le_threshold (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) (hle : B.costDiff ≤ B.dynamicThreshold) :
    (optDynamicEq B hc hdiff).revenue =
      B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) +
        B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
          (2 * B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) ^ 2 := by
  rw [optDynamicEq_revenue_eq_dynamicRevOfFrac B hc hdiff, dynamicRevOfFrac_def]
  have h1f : 1 - optDynamicFrac B = B.costDiff / B.dynamicThreshold := by
    rw [one_sub_optDynamicFrac_eq_min B hc,
      min_eq_left ((div_le_one (dynamicThreshold_pos B hc)).mpr hle)]
  have hf : optDynamicFrac B = 1 - B.costDiff / B.dynamicThreshold := by linarith
  rw [h1f, hf, B.dynamicThreshold_eq_maxWait_div hc, Bottleneck.maxWaitNoOutside_def,
    Bottleneck.capacityRatio_def, Bottleneck.schedCoeff_def]
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
  have hLam : B.totalDemand ≠ 0 := B.hDemand_pos.ne'
  have he : B.earlyPenalty ≠ 0 := B.hEarly_pos.ne'
  have hL : B.latePenalty ≠ 0 := B.hLate_pos.ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  have hsub : 1 - B.capacity / B.arrivalRate ≠ 0 := by
    rw [← Bottleneck.capacityRatio_def]
    exact (B.one_sub_capacityRatio_pos hc).ne'
  field_simp
  ring

/-- In the boundary regime `dynamicThreshold < z_T - z_C`, the plateau vanishes (`f* = 0`) and
the optimal dynamic revenue equals the second branch of equation `eq:dynamic-opt-rev`. -/
theorem optDynamicEq_revenue_of_threshold_lt (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) (hlt : B.dynamicThreshold < B.costDiff) :
    (optDynamicEq B hc hdiff).revenue =
      B.costDiff * B.totalDemand -
        B.totalDemand ^ 2 / (2 * B.capacity) *
          (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by
  rw [optDynamicEq_revenue_eq_dynamicRevOfFrac B hc hdiff, dynamicRevOfFrac_def]
  have hf : optDynamicFrac B = 0 := by
    rw [optDynamicFrac_eq_max_div B hc,
      max_eq_right (sub_nonpos.mpr ((one_lt_div (dynamicThreshold_pos B hc)).mpr hlt).le)]
  rw [hf, Bottleneck.schedCoeff_def]
  ring

/-- **Theorem `thm:rev-opt-dynamic-tolls` (Closed-Form Revenue):** The revenue of
`optDynamicEq B hc hdiff` equals the two-regime formula `optDynamicRev B`
(equation `eq:dynamic-opt-rev`). -/
theorem optDynamicEq_revenue_eq_optDynamicRev (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    (optDynamicEq B hc hdiff).revenue = optDynamicRev B := by
  rw [optDynamicRev_def]
  split_ifs with h
  · exact optDynamicEq_revenue_of_le_threshold B hc hdiff h
  · exact optDynamicEq_revenue_of_threshold_lt B hc hdiff (lt_of_not_ge h)

/-- The two-regime formula `optDynamicRev B` equals `dynamicRevOfFrac B (optDynamicFrac B)`. -/
lemma optDynamicRev_eq_dynamicRevOfFrac (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    optDynamicRev B = dynamicRevOfFrac B (optDynamicFrac B) := by
  rw [← optDynamicEq_revenue_eq_optDynamicRev B hc hdiff,
    optDynamicEq_revenue_eq_dynamicRevOfFrac B hc hdiff]

/-- The constrained optimal dynamic revenue `optDynamicRev B` is always bounded above by the
unconstrained quadratic optimum (the first branch of equation `eq:dynamic-opt-rev`). -/
theorem optDynamicRev_le_unconstrained (B : Bottleneck) :
    optDynamicRev B ≤
      B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) +
        B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
          (2 * B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) ^ 2 := by
  rw [optDynamicRev_def]
  split_ifs with h
  · exact le_rfl
  · have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
    have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
    have he : B.earlyPenalty ≠ 0 := B.hEarly_pos.ne'
    have hL : B.latePenalty ≠ 0 := B.hLate_pos.ne'
    have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
    have hdiff_id :
        (B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) +
            B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
              (2 * B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) ^ 2) -
          (B.costDiff * B.totalDemand -
            B.totalDemand ^ 2 / (2 * B.capacity) *
              (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty))) =
        (B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) *
              (1 - B.capacity / B.arrivalRate) -
            B.totalDemand * B.earlyPenalty * B.latePenalty) ^ 2 /
          (2 * B.capacity * B.earlyPenalty * B.latePenalty *
            (B.earlyPenalty + B.latePenalty)) := by
      field_simp
      ring
    have hden_pos :
        0 < 2 * B.capacity * B.earlyPenalty * B.latePenalty *
          (B.earlyPenalty + B.latePenalty) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) B.hCapacity_pos) B.hEarly_pos)
        B.hLate_pos) B.early_add_late_pos
    have hnn : 0 ≤ (B.costDiff * B.capacity * (B.earlyPenalty + B.latePenalty) *
          (1 - B.capacity / B.arrivalRate) -
        B.totalDemand * B.earlyPenalty * B.latePenalty) ^ 2 /
      (2 * B.capacity * B.earlyPenalty * B.latePenalty * (B.earlyPenalty + B.latePenalty)) :=
      div_nonneg (sq_nonneg _) hden_pos.le
    linarith

/-! ### Desired-time revenue equivalence (Section 2.3, `subsec:perf-metrics`) -/

/-- Equilibrium car-mode share `x_C*(t*)` under the revenue-optimal dynamic toll: all early and
late users drive (`1`), while on the plateau `(tB*, tC*)` a fraction `μ / λ` drives and
`1 - μ / λ` uses transit. -/
noncomputable def optDynamicCarShare (B : Bottleneck) (tStar : ℝ) : ℝ :=
  if optDynamicTB B < tStar ∧ tStar < optDynamicTC B then B.capacityRatio else 1

lemma optDynamicCarShare_def (B : Bottleneck) (tStar : ℝ) :
    optDynamicCarShare B tStar =
      if optDynamicTB B < tStar ∧ tStar < optDynamicTC B then B.capacityRatio else 1 := by rfl

/-- Equilibrium bottleneck crossing time `t*(t*)` for a car user with desired crossing time
`t* ∈ [t₁, t₂]` under the revenue-optimal dynamic toll (Figure
`fig:arrival_profile_dynamic_opt_combined`). -/
noncomputable def optDynamicCrossTime (B : Bottleneck) (tStar : ℝ) : ℝ :=
  if tStar ≤ optDynamicTB B then
    optDynamicTB B - (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar)
  else if tStar ≤ optDynamicTC B then
    tStar
  else
    optDynamicTC B + (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B)

lemma optDynamicCrossTime_def (B : Bottleneck) (tStar : ℝ) :
    optDynamicCrossTime B tStar =
      if tStar ≤ optDynamicTB B then
        optDynamicTB B - (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar)
      else if tStar ≤ optDynamicTC B then
        tStar
      else
        optDynamicTC B + (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B) := by rfl

/-- Under `optDynamicEq`, the desired-time revenue integral `B.revenueDesired` (Section 2.3,
`subsec:perf-metrics`) equals the crossing-time revenue `(optDynamicEq B hc hdiff).revenue`. -/
theorem optDynamicEq_revenue_eq_revenueDesired (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    B.revenueDesired (optDynamicCarShare B) (optDynamicCrossTime B) (optDynamicToll B) =
      (optDynamicEq B hc hdiff).revenue := by
  obtain ⟨hA1, h1B, hBC, hC2, h2D⟩ := optDynamic_breakpoints_ordered B hc hdiff
  rw [Bottleneck.revenueDesired_def]
  set f := fun tStar : ℝ ↦
    B.arrivalRate * optDynamicCarShare B tStar * optDynamicToll B (optDynamicCrossTime B tStar)
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
  have hf_early : ∀ tStar ∈ Set.Icc B.t₁ (optDynamicTB B),
      f tStar =
        B.arrivalRate *
          (B.costDiff -
            B.earlyPenalty * (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar)) := by
    intro tStar ht
    dsimp only [f]
    have hsh : optDynamicCarShare B tStar = 1 := by
      rw [optDynamicCarShare_def,
        ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr ht.2 h.1).elim)]
    have hcr : optDynamicCrossTime B tStar =
        optDynamicTB B - (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar) := by
      rw [optDynamicCrossTime_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ht.2 hn)]
    have hcr_mem : optDynamicCrossTime B tStar ∈ Set.Icc (optDynamicTA B) (optDynamicTB B) := by
      rw [hcr]
      constructor
      · have hmass : (B.arrivalRate / B.capacity) * (optDynamicTB B - B.t₁) =
            optDynamicTB B - optDynamicTA B := by
          rw [optDynamicTB_sub_tA, optDynamicTB_def, add_sub_cancel_left,
            Bottleneck.capacityRatio_def]
          field_simp
        have hstep : (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar) ≤
            (B.arrivalRate / B.capacity) * (optDynamicTB B - B.t₁) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.1])
            (div_nonneg B.arrivalRate_pos.le B.hCapacity_pos.le)
        linarith
      · have hnn : 0 ≤ (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar) :=
          mul_nonneg (div_nonneg B.arrivalRate_pos.le B.hCapacity_pos.le)
            (sub_nonneg.mpr ht.2)
        linarith
    rw [hsh, mul_one, optDynamicToll_early B hc hdiff hcr_mem, hcr]
    ring
  have hf_mid : ∀ tStar ∈ Set.Ioo (optDynamicTB B) (optDynamicTC B),
      f tStar = B.capacity * B.costDiff := by
    intro tStar ht
    dsimp only [f]
    have hsh : optDynamicCarShare B tStar = B.capacityRatio := by
      rw [optDynamicCarShare_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨ht.1, ht.2⟩ hn)]
    have hcr : optDynamicCrossTime B tStar = tStar := by
      rw [optDynamicCrossTime_def,
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr ht.1 h).elim),
        ite_eq_left_iff.mpr (fun hn ↦ absurd ht.2.le hn)]
    rw [hsh, hcr, optDynamicToll_mid B hc hdiff ⟨ht.1.le, ht.2.le⟩,
      Bottleneck.capacityRatio_def, mul_div_cancel₀ _ hlam]
  have hf_late : ∀ tStar ∈ Set.Ioc (optDynamicTC B) B.t₂,
      f tStar =
        B.arrivalRate *
          (B.costDiff -
            B.latePenalty * (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B)) := by
    intro tStar ht
    dsimp only [f]
    have hsh : optDynamicCarShare B tStar = 1 := by
      rw [optDynamicCarShare_def,
        ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr ht.1.le h.2).elim)]
    have hcr : optDynamicCrossTime B tStar =
        optDynamicTC B + (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B) := by
      rw [optDynamicCrossTime_def,
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr (hBC.trans_lt ht.1) h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr ht.1 h).elim)]
    have hcr_mem : optDynamicCrossTime B tStar ∈ Set.Icc (optDynamicTC B) (optDynamicTD B) := by
      rw [hcr]
      constructor
      · have hnn : 0 ≤ (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B) :=
          mul_nonneg (div_nonneg B.arrivalRate_pos.le B.hCapacity_pos.le)
            (sub_nonneg.mpr ht.1.le)
        linarith
      · have hmass : (B.arrivalRate / B.capacity) * (B.t₂ - optDynamicTC B) =
            optDynamicTD B - optDynamicTC B := by
          rw [optDynamicTD_sub_tC, optDynamicTC_def, sub_sub_cancel,
            Bottleneck.capacityRatio_def]
          field_simp
        have hstep : (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B) ≤
            (B.arrivalRate / B.capacity) * (B.t₂ - optDynamicTC B) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2])
            (div_nonneg B.arrivalRate_pos.le B.hCapacity_pos.le)
        linarith
    rw [hsh, mul_one, optDynamicToll_late B hc hdiff hcr_mem, hcr]
    ring
  have hint_early : IntervalIntegrable f volume B.t₁ (optDynamicTB B) := by
    have hcont : IntervalIntegrable
        (fun tStar : ℝ ↦ B.arrivalRate *
          (B.costDiff -
            B.earlyPenalty * (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar)))
        volume B.t₁ (optDynamicTB B) :=
      (continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _
    refine hcont.congr fun tStar ht ↦ ?_
    rw [Set.uIoc_of_le h1B] at ht
    exact (hf_early tStar ⟨ht.1.le, ht.2⟩).symm
  have hint_mid : IntervalIntegrable f volume (optDynamicTB B) (optDynamicTC B) := by
    have hcont : IntervalIntegrable (fun _ : ℝ ↦ B.capacity * B.costDiff)
        volume (optDynamicTB B) (optDynamicTC B) := intervalIntegrable_const
    refine hcont.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
      Set.uIoc_of_le hBC]
    have hne : ∀ᵐ tStar ∂volume, tStar ≠ optDynamicTC B := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [hne] with tStar hne_C ht
    exact (hf_mid tStar ⟨ht.1, lt_of_le_of_ne ht.2 hne_C⟩).symm
  have hint_late : IntervalIntegrable f volume (optDynamicTC B) B.t₂ := by
    have hcont : IntervalIntegrable
        (fun tStar : ℝ ↦ B.arrivalRate *
          (B.costDiff -
            B.latePenalty * (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B)))
        volume (optDynamicTC B) B.t₂ :=
      (continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _
    refine hcont.congr fun tStar ht ↦ ?_
    rw [Set.uIoc_of_le hC2] at ht
    exact (hf_late tStar ht).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_early.trans hint_mid) hint_late,
    ← intervalIntegral.integral_add_adjacent_intervals hint_early hint_mid]
  have hI1 : ∫ tStar in B.t₁..optDynamicTB B, f tStar =
      B.capacity * (B.costDiff * (optDynamicTB B - optDynamicTA B) -
        B.earlyPenalty * (optDynamicTB B - optDynamicTA B) ^ 2 / 2) := by
    have hcongr : ∫ tStar in B.t₁..optDynamicTB B, f tStar =
        ∫ tStar in B.t₁..optDynamicTB B,
          B.arrivalRate * (B.costDiff -
            B.earlyPenalty * (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar)) :=
      intervalIntegral.integral_congr fun tStar ht ↦ by
        rw [Set.uIcc_of_le h1B] at ht
        exact hf_early tStar ht
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_sub_right_linear B.t₁ (optDynamicTB B) B.costDiff
        (B.earlyPenalty * (B.arrivalRate / B.capacity))]
    have hmass : B.arrivalRate * (optDynamicTB B - B.t₁) =
        B.capacity * (optDynamicTB B - optDynamicTA B) :=
      (optDynamicEq B hc hdiff).hMass_early.symm
    field_simp
    rw [hmass]
    ring
  have hI2 : ∫ tStar in optDynamicTB B..optDynamicTC B, f tStar =
      B.capacity * (B.costDiff * (optDynamicTC B - optDynamicTB B)) := by
    have hcongr : ∫ tStar in optDynamicTB B..optDynamicTC B, f tStar =
        ∫ _ in optDynamicTB B..optDynamicTC B, B.capacity * B.costDiff := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ tStar ∂volume, tStar ≠ optDynamicTC B := by
        simp [MeasureTheory.ae_iff]
      filter_upwards [hne] with tStar hne_C ht
      rw [Set.uIoc_of_le hBC] at ht
      exact hf_mid tStar ⟨ht.1, lt_of_le_of_ne ht.2 hne_C⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI3 : ∫ tStar in optDynamicTC B..B.t₂, f tStar =
      B.capacity * (B.costDiff * (optDynamicTD B - optDynamicTC B) -
        B.latePenalty * (optDynamicTD B - optDynamicTC B) ^ 2 / 2) := by
    have hcongr : ∫ tStar in optDynamicTC B..B.t₂, f tStar =
        ∫ tStar in optDynamicTC B..B.t₂,
          B.arrivalRate * (B.costDiff -
            B.latePenalty * (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with tStar ht
      rw [Set.uIoc_of_le hC2] at ht
      exact hf_late tStar ht
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_sub_left_linear (optDynamicTC B) B.t₂ B.costDiff
        (B.latePenalty * (B.arrivalRate / B.capacity))]
    have hmass : B.arrivalRate * (B.t₂ - optDynamicTC B) =
        B.capacity * (optDynamicTD B - optDynamicTC B) :=
      (optDynamicEq B hc hdiff).hMass_late.symm
    field_simp
    rw [hmass]
    ring
  rw [hI1, hI2, hI3, (optDynamicEq B hc hdiff).revenue_eq_of_zero_wait (fun _ _ ↦ rfl)]
  change _ = B.capacity *
    (B.costDiff * (optDynamicTD B - optDynamicTA B) -
      B.earlyPenalty * (optDynamicTB B - optDynamicTA B) ^ 2 / 2 -
      B.latePenalty * (optDynamicTD B - optDynamicTC B) ^ 2 / 2)
  ring

/-- **Global Wardrop User Optimality (`thm:rev-opt-dynamic-tolls`, `arxiv_oct2026.tex:664`):**
Under the extended trapezoidal policy `optDynamicToll B`, for every candidate crossing time
`s : ℝ` (including `s < tA*` and `s > tD*`), the plateau-envelope car cost
`z_C + w(s) + e (tB* - s)_+ + L (s - tC*)_+ + τ_d*(s)` is at least `z_T` (and equals `z_T`
on `[tA*, tD*]`); every user `t* ∈ [t₁, t₂]` crosses within `[tA*, tD*]` at cost at most
`z_T` and cannot improve `normUserCost` by deviating to any `s : ℝ`; and every user
`t* ∈ [tB*, tC*]` incurs cost at least `z_T` from driving at any `s : ℝ`. -/
theorem optDynamicEq_global_user_optimal (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    (∀ s : ℝ,
      B.transitCost ≤
        B.carCost + (optDynamicEq B hc hdiff).wait s +
          B.earlyPenalty * max (optDynamicTB B - s) 0 +
          B.latePenalty * max (s - optDynamicTC B) 0 + optDynamicToll B s) ∧
    (∀ s ∈ Set.Icc (optDynamicTA B) (optDynamicTD B),
      B.carCost + (optDynamicEq B hc hdiff).wait s +
        B.earlyPenalty * max (optDynamicTB B - s) 0 +
        B.latePenalty * max (s - optDynamicTC B) 0 + optDynamicToll B s = B.transitCost) ∧
    (∀ tStar ∈ Set.Icc B.t₁ B.t₂,
      optDynamicCrossTime B tStar ∈ Set.Icc (optDynamicTA B) (optDynamicTD B) ∧
      B.normUserCost (optDynamicEq B hc hdiff).wait (optDynamicToll B)
        (optDynamicCrossTime B tStar) tStar ≤ B.transitCost ∧
      ∀ s : ℝ,
        B.normUserCost (optDynamicEq B hc hdiff).wait (optDynamicToll B)
          (optDynamicCrossTime B tStar) tStar ≤
          B.normUserCost (optDynamicEq B hc hdiff).wait (optDynamicToll B) s tStar) ∧
    (∀ tStar ∈ Set.Icc (optDynamicTB B) (optDynamicTC B), ∀ s : ℝ,
      B.transitCost ≤
        B.normUserCost (optDynamicEq B hc hdiff).wait (optDynamicToll B) s tStar) := by
  obtain ⟨hA1, h1B, hBC, hC2, h2D⟩ := optDynamic_breakpoints_ordered B hc hdiff
  have hCD : optDynamicTC B ≤ optDynamicTD B := hC2.trans h2D
  have hAB : optDynamicTA B ≤ optDynamicTB B := hA1.trans h1B
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
  have hrat_ge : 1 ≤ B.arrivalRate / B.capacity :=
    (one_le_div B.hCapacity_pos).mpr (B.isCongested_iff.mp hc).le
  have hlower : ∀ s u : ℝ,
      B.transitCost + B.earlyPenalty * (max (u - s) 0 - max (optDynamicTB B - s) 0) +
        B.latePenalty * (max (s - u) 0 - max (s - optDynamicTC B) 0) ≤
        B.normUserCost (optDynamicEq B hc hdiff).wait (optDynamicToll B) s u := by
    intro s u
    rw [Bottleneck.normUserCost_def]
    have hwait : (optDynamicEq B hc hdiff).wait s = 0 := rfl
    have htoll : B.costDiff - B.earlyPenalty * max (optDynamicTB B - s) 0 -
        B.latePenalty * max (s - optDynamicTC B) 0 ≤ optDynamicToll B s := by
      rw [optDynamicToll_def]
      exact le_max_right _ _
    have hcd := Bottleneck.costDiff_def B
    linarith
  refine ⟨fun s ↦ ?_, fun s hs ↦ ?_, fun tStar htStar ↦ ?_, fun tStar htStar s ↦ ?_⟩
  · have hwait : (optDynamicEq B hc hdiff).wait s = 0 := rfl
    have htoll : B.costDiff - B.earlyPenalty * max (optDynamicTB B - s) 0 -
        B.latePenalty * max (s - optDynamicTC B) 0 ≤ optDynamicToll B s := by
      rw [optDynamicToll_def]
      exact le_max_right _ _
    have hcd := Bottleneck.costDiff_def B
    linarith
  · have hwait : (optDynamicEq B hc hdiff).wait s = 0 := rfl
    rw [hwait, optDynamicToll_eq_trap B hc hdiff hs, Bottleneck.costDiff_def]
    ring
  · by_cases htB : tStar ≤ optDynamicTB B
    · have hcr : optDynamicCrossTime B tStar =
          optDynamicTB B - (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar) := by
        rw [optDynamicCrossTime_def, ite_eq_left_iff.mpr (fun hn ↦ absurd htB hn)]
      have hcr_AB : optDynamicCrossTime B tStar ∈ Set.Icc (optDynamicTA B) (optDynamicTB B) := by
        rw [hcr]
        constructor
        · have hmass : (B.arrivalRate / B.capacity) * (optDynamicTB B - B.t₁) =
              optDynamicTB B - optDynamicTA B := by
            rw [optDynamicTB_sub_tA, optDynamicTB_def, add_sub_cancel_left,
              Bottleneck.capacityRatio_def]
            field_simp
          have hle_diff : optDynamicTB B - tStar ≤ optDynamicTB B - B.t₁ := by
            linarith [htStar.1]
          have hstep := mul_le_mul_of_nonneg_left hle_diff
            (div_nonneg B.arrivalRate_pos.le B.hCapacity_pos.le)
          linarith
        · have hnn := mul_nonneg (div_nonneg B.arrivalRate_pos.le B.hCapacity_pos.le)
            (sub_nonneg.mpr htB)
          linarith
      have hcr_AD : optDynamicCrossTime B tStar ∈ Set.Icc (optDynamicTA B) (optDynamicTD B) :=
        ⟨hcr_AB.1, hcr_AB.2.trans (hBC.trans hCD)⟩
      have hle_star : optDynamicCrossTime B tStar ≤ tStar := by
        have hstep : optDynamicTB B - tStar ≤
            (B.arrivalRate / B.capacity) * (optDynamicTB B - tStar) := by
          simpa [one_mul] using mul_le_mul_of_nonneg_right hrat_ge (sub_nonneg.mpr htB)
        rw [hcr]
        linarith
      have hcost_eq :
          B.normUserCost (optDynamicEq B hc hdiff).wait (optDynamicToll B)
            (optDynamicCrossTime B tStar) tStar =
            B.transitCost - B.earlyPenalty * (optDynamicTB B - tStar) := by
        have hwait : (optDynamicEq B hc hdiff).wait (optDynamicCrossTime B tStar) = 0 := rfl
        rw [Bottleneck.normUserCost_eq_add_scheduleDelay, hwait, add_zero,
          Bottleneck.scheduleDelay_early B hle_star, optDynamicToll_early B hc hdiff hcr_AB,
          Bottleneck.costDiff_def]
        ring
      refine ⟨hcr_AD, ?_, fun s ↦ ?_⟩
      · rw [hcost_eq]
        linarith [mul_nonneg B.hEarly_pos.le (sub_nonneg.mpr htB)]
      · have hs1 : tStar - optDynamicTB B ≤
            max (tStar - s) 0 - max (optDynamicTB B - s) 0 := by
          by_cases hsb : s ≤ optDynamicTB B
          · rw [max_eq_left (sub_nonneg.mpr hsb)]
            linarith [le_max_left (tStar - s) 0]
          · push Not at hsb
            rw [max_eq_right (sub_nonpos.mpr hsb.le)]
            linarith [le_max_right (tStar - s) 0]
        have hs2 : 0 ≤ max (s - tStar) 0 - max (s - optDynamicTC B) 0 := by
          have h : s - optDynamicTC B ≤ s - tStar := by linarith [htB.trans hBC]
          linarith [max_le_max_right (0 : ℝ) h]
        have hlow := hlower s tStar
        have h1 := mul_le_mul_of_nonneg_left hs1 B.hEarly_pos.le
        have h2 := mul_le_mul_of_nonneg_left hs2 B.hLate_pos.le
        rw [hcost_eq]
        linarith
    · push Not at htB
      by_cases htC : tStar ≤ optDynamicTC B
      · have hcr : optDynamicCrossTime B tStar = tStar := by
          rw [optDynamicCrossTime_def,
            ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr htB h).elim),
            ite_eq_left_iff.mpr (fun hn ↦ absurd htC hn)]
        have hcr_AD : optDynamicCrossTime B tStar ∈ Set.Icc (optDynamicTA B) (optDynamicTD B) := by
          rw [hcr]
          exact ⟨hAB.trans htB.le, htC.trans hCD⟩
        have hcost_eq :
            B.normUserCost (optDynamicEq B hc hdiff).wait (optDynamicToll B)
              (optDynamicCrossTime B tStar) tStar = B.transitCost := by
          have hwait : (optDynamicEq B hc hdiff).wait (optDynamicCrossTime B tStar) = 0 := rfl
          rw [Bottleneck.normUserCost_eq_add_scheduleDelay, hwait, add_zero, hcr,
            Bottleneck.scheduleDelay_self, add_zero,
            optDynamicToll_mid B hc hdiff ⟨htB.le, htC⟩, Bottleneck.costDiff_def]
          ring
        refine ⟨hcr_AD, hcost_eq.le, fun s ↦ ?_⟩
        rw [hcost_eq]
        have hs1 : 0 ≤ max (tStar - s) 0 - max (optDynamicTB B - s) 0 := by
          have h : optDynamicTB B - s ≤ tStar - s := by linarith
          linarith [max_le_max_right (0 : ℝ) h]
        have hs2 : 0 ≤ max (s - tStar) 0 - max (s - optDynamicTC B) 0 := by
          have h : s - optDynamicTC B ≤ s - tStar := by linarith
          linarith [max_le_max_right (0 : ℝ) h]
        have hlow := hlower s tStar
        have h1 := mul_le_mul_of_nonneg_left hs1 B.hEarly_pos.le
        have h2 := mul_le_mul_of_nonneg_left hs2 B.hLate_pos.le
        linarith
      · push Not at htC
        have hcr : optDynamicCrossTime B tStar =
            optDynamicTC B + (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B) := by
          rw [optDynamicCrossTime_def,
            ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr (hBC.trans_lt htC) h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr htC h).elim)]
        have hcr_CD : optDynamicCrossTime B tStar ∈ Set.Icc (optDynamicTC B) (optDynamicTD B) := by
          rw [hcr]
          constructor
          · have hnn := mul_nonneg (div_nonneg B.arrivalRate_pos.le B.hCapacity_pos.le)
              (sub_nonneg.mpr htC.le)
            linarith
          · have hmass : (B.arrivalRate / B.capacity) * (B.t₂ - optDynamicTC B) =
                optDynamicTD B - optDynamicTC B := by
              rw [optDynamicTD_sub_tC, optDynamicTC_def, sub_sub_cancel,
                Bottleneck.capacityRatio_def]
              field_simp
            have hle_diff : tStar - optDynamicTC B ≤ B.t₂ - optDynamicTC B := by
              linarith [htStar.2]
            have hstep := mul_le_mul_of_nonneg_left hle_diff
              (div_nonneg B.arrivalRate_pos.le B.hCapacity_pos.le)
            linarith
        have hcr_AD : optDynamicCrossTime B tStar ∈ Set.Icc (optDynamicTA B) (optDynamicTD B) :=
          ⟨(hAB.trans hBC).trans hcr_CD.1, hcr_CD.2⟩
        have hstar_le : tStar ≤ optDynamicCrossTime B tStar := by
          have hstep : tStar - optDynamicTC B ≤
              (B.arrivalRate / B.capacity) * (tStar - optDynamicTC B) := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right hrat_ge (sub_nonneg.mpr htC.le)
          rw [hcr]
          linarith
        have hcost_eq :
            B.normUserCost (optDynamicEq B hc hdiff).wait (optDynamicToll B)
              (optDynamicCrossTime B tStar) tStar =
              B.transitCost - B.latePenalty * (tStar - optDynamicTC B) := by
          have hwait : (optDynamicEq B hc hdiff).wait (optDynamicCrossTime B tStar) = 0 := rfl
          rw [Bottleneck.normUserCost_eq_add_scheduleDelay, hwait, add_zero,
            Bottleneck.scheduleDelay_late B hstar_le, optDynamicToll_late B hc hdiff hcr_CD,
            Bottleneck.costDiff_def]
          ring
        refine ⟨hcr_AD, ?_, fun s ↦ ?_⟩
        · rw [hcost_eq]
          linarith [mul_nonneg B.hLate_pos.le (sub_nonneg.mpr htC.le)]
        · have hs1 : 0 ≤ max (tStar - s) 0 - max (optDynamicTB B - s) 0 := by
            have h : optDynamicTB B - s ≤ tStar - s := by linarith [hBC.trans_lt htC]
            linarith [max_le_max_right (0 : ℝ) h]
          have hs2 : optDynamicTC B - tStar ≤
              max (s - tStar) 0 - max (s - optDynamicTC B) 0 := by
            by_cases hsc : optDynamicTC B ≤ s
            · rw [max_eq_left (sub_nonneg.mpr hsc)]
              linarith [le_max_left (s - tStar) 0]
            · push Not at hsc
              rw [max_eq_right (sub_nonpos.mpr hsc.le)]
              linarith [le_max_right (s - tStar) 0]
          have hlow := hlower s tStar
          have h1 := mul_le_mul_of_nonneg_left hs1 B.hEarly_pos.le
          have h2 := mul_le_mul_of_nonneg_left hs2 B.hLate_pos.le
          rw [hcost_eq]
          linarith
  · have hs1 : 0 ≤ max (tStar - s) 0 - max (optDynamicTB B - s) 0 := by
      have h : optDynamicTB B - s ≤ tStar - s := by linarith [htStar.1]
      linarith [max_le_max_right (0 : ℝ) h]
    have hs2 : 0 ≤ max (s - tStar) 0 - max (s - optDynamicTC B) 0 := by
      have h : s - optDynamicTC B ≤ s - tStar := by linarith [htStar.2]
      linarith [max_le_max_right (0 : ℝ) h]
    have hlow := hlower s tStar
    have h1 := mul_le_mul_of_nonneg_left hs1 B.hEarly_pos.le
    have h2 := mul_le_mul_of_nonneg_left hs2 B.hLate_pos.le
    linarith

end Papers.arxiv_2602_21495

end
