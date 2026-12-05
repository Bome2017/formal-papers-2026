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
public import Papers.arxiv_2602_21495.BottleneckEquilibrium
public import Papers.arxiv_2602_21495.DynamicBottleneck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Revenue Comparison for Static vs. Dynamic Revenue-Optimal Tolls

This module formalizes the worst-case revenue ratio comparison between static and dynamic
revenue-optimal tolling policies in Vickrey's bottleneck model with a public-transit outside
option (`μ < λ`, `z_T ≥ z_C`).

## Main declarations
- `Papers.arxiv_2602_21495.revCompSlack`: dimensionless threshold-to-cost-advantage ratio
  `s = Λ e L / ((z_T - z_C)(λ - μ)(e + L))`.
- `Papers.arxiv_2602_21495.revCompLowerBound`: three-regime piecewise lower bound on the
  static-to-dynamic optimal revenue ratio in Theorem `thm:rev-comp-static-v-dynamic`.
- `Papers.arxiv_2602_21495.optDynamicRev_pos`: strict positivity of the optimal dynamic
  revenue when `μ < λ` and `0 < z_T - z_C`.
- `Papers.arxiv_2602_21495.rev_comp_regime_one`,
  `Papers.arxiv_2602_21495.rev_comp_regime_two`,
  `Papers.arxiv_2602_21495.rev_comp_regime_three`: regime-by-regime revenue comparison bounds
  in multiplicative and ratio forms.
- `Papers.arxiv_2602_21495.revenue_ratio_static_vs_dynamic`,
  `Papers.arxiv_2602_21495.revenue_ratio_static_vs_dynamic_eq`: unified Theorem
  `thm:rev-comp-static-v-dynamic` comparing `staticRevenue B (optStaticToll B)` against
  `optDynamicRev B` and `(optDynamicEq B hc hdiff.le).revenue`.
- `Papers.arxiv_2602_21495.half_le_revCompLowerBound`,
  `Papers.arxiv_2602_21495.half_le_revenue_ratio_static_vs_dynamic`,
  `Papers.arxiv_2602_21495.two_thirds_le_revenue_ratio_outer_regimes`: global `1 / 2` and
  outer-regime `2 / 3` worst-case revenue guarantees.

## Source correspondence
Formalizes Section `subsec:rev-comp-static-dynamic` (Theorem `thm:rev-comp-static-v-dynamic`)
and Appendix C.1 (`apdx:rev-comp-stativ-v-dynamic`) of `arXiv:2602.21495v3`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21495

/-! ### Private Algebraic Helpers -/

private lemma bottleneck_basic_ne_zero (B : Bottleneck) :
    B.totalDemand ≠ 0 ∧ B.capacity ≠ 0 ∧ B.arrivalRate ≠ 0 ∧
      B.earlyPenalty ≠ 0 ∧ B.latePenalty ≠ 0 ∧ B.earlyPenalty + B.latePenalty ≠ 0 :=
  ⟨B.hDemand_pos.ne', B.hCapacity_pos.ne', B.arrivalRate_pos.ne',
    B.hEarly_pos.ne', B.hLate_pos.ne', B.early_add_late_pos.ne'⟩

private lemma quad_sched_term_eq (B : Bottleneck) :
    B.totalDemand ^ 2 / (2 * B.capacity) *
        (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)) =
      B.totalDemand * B.maxWaitNoOutside / 2 := by
  rw [Bottleneck.maxWaitNoOutside_def]
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  field_simp

private lemma dynamic_quad_term_nonneg (B : Bottleneck) :
    0 ≤ B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
      (2 * B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) ^ 2 := by
  have hnum : 0 ≤ B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) B.hCapacity_pos.le) B.early_add_late_pos.le
  have hden : 0 ≤ 2 * B.earlyPenalty * B.latePenalty :=
    mul_nonneg (mul_nonneg two_pos.le B.hEarly_pos.le) B.hLate_pos.le
  exact mul_nonneg (div_nonneg hnum hden) (sq_nonneg _)

/-! ### Dimensionless Slack Ratio and Three-Regime Lower Bound -/

/-- Dimensionless threshold-to-cost-advantage slack ratio
`s = Λ e L / ((z_T - z_C)(λ - μ)(e + L)) = staticLowerThreshold / (z_T - z_C)`
appearing in Theorem `thm:rev-comp-static-v-dynamic`. -/
noncomputable def revCompSlack (B : Bottleneck) : ℝ :=
  B.staticLowerThreshold / B.costDiff

lemma revCompSlack_def (B : Bottleneck) :
    revCompSlack B = B.staticLowerThreshold / B.costDiff := by rfl

lemma revCompSlack_eq_div (B : Bottleneck) :
    revCompSlack B =
      B.totalDemand * B.earlyPenalty * B.latePenalty /
        (B.costDiff * (B.arrivalRate - B.capacity) * (B.earlyPenalty + B.latePenalty)) := by
  rw [revCompSlack_def, Bottleneck.staticLowerThreshold_def, div_div]
  ring

lemma revCompSlack_nonneg (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff) :
    0 ≤ revCompSlack B := by
  rw [revCompSlack_def]
  exact div_nonneg (B.staticLowerThreshold_pos hc).le hdiff

lemma revCompSlack_pos (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 < B.costDiff) :
    0 < revCompSlack B := by
  rw [revCompSlack_def]
  exact div_pos (B.staticLowerThreshold_pos hc) hdiff

lemma revCompSlack_mul_costDiff (B : Bottleneck) (hdiff : B.costDiff ≠ 0) :
    revCompSlack B * B.costDiff = B.staticLowerThreshold := by
  rw [revCompSlack_def]
  exact div_mul_cancel₀ B.staticLowerThreshold hdiff

lemma one_le_revCompSlack (B : Bottleneck) (hdiff : 0 < B.costDiff)
    (hle : B.costDiff ≤ B.staticLowerThreshold) :
    1 ≤ revCompSlack B := by
  rw [revCompSlack_def]
  exact (one_le_div hdiff).mpr hle

lemma revCompSlack_le_one (B : Bottleneck) (hc : B.IsCongested)
    (hlo : B.staticLowerThreshold ≤ B.costDiff) :
    revCompSlack B ≤ 1 := by
  have hdiff : 0 < B.costDiff := lt_of_lt_of_le (B.staticLowerThreshold_pos hc) hlo
  rw [revCompSlack_def]
  exact (div_le_one hdiff).mpr hlo

/-- Three-regime piecewise lower bound on the ratio `R(τ_s^*) / R(τ_d^*(·))` of static to
dynamic optimal toll revenue in Theorem `thm:rev-comp-static-v-dynamic`. -/
noncomputable def revCompLowerBound (B : Bottleneck) : ℝ :=
  if B.costDiff < B.staticLowerThreshold then
    2 / (3 - B.capacityRatio)
  else if B.costDiff ≤ B.staticUpperThreshold then
    min ((2 + revCompSlack B) / 4) (1 / (2 * (1 - B.capacityRatio)))
  else
    (2 : ℝ) / 3

lemma revCompLowerBound_def (B : Bottleneck) :
    revCompLowerBound B =
      if B.costDiff < B.staticLowerThreshold then
        2 / (3 - B.capacityRatio)
      else if B.costDiff ≤ B.staticUpperThreshold then
        min ((2 + revCompSlack B) / 4) (1 / (2 * (1 - B.capacityRatio)))
      else
        (2 : ℝ) / 3 := by rfl

lemma revCompLowerBound_of_lt_lower (B : Bottleneck)
    (hlt : B.costDiff < B.staticLowerThreshold) :
    revCompLowerBound B = 2 / (3 - B.capacityRatio) := by
  rw [revCompLowerBound_def, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]

lemma revCompLowerBound_of_mem (B : Bottleneck)
    (hlo : B.staticLowerThreshold ≤ B.costDiff)
    (hhi : B.costDiff ≤ B.staticUpperThreshold) :
    revCompLowerBound B =
      min ((2 + revCompSlack B) / 4) (1 / (2 * (1 - B.capacityRatio))) := by
  rw [revCompLowerBound_def,
    ite_eq_right_iff.mpr (fun h ↦ ((not_lt.mpr hlo) h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hhi).elim)]

lemma revCompLowerBound_of_upper_lt (B : Bottleneck)
    (hgt : B.staticUpperThreshold < B.costDiff) :
    revCompLowerBound B = (2 : ℝ) / 3 := by
  have hlt_thresh : B.staticLowerThreshold < B.staticUpperThreshold := by
    rw [Bottleneck.staticLowerThreshold_def, Bottleneck.staticUpperThreshold_def,
      Bottleneck.schedCoeff_def]
    have hdiff_id :
        B.totalDemand * (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)) *
            (1 / (B.arrivalRate - B.capacity) + 2 / B.capacity) -
          B.totalDemand * B.earlyPenalty * B.latePenalty /
            ((B.arrivalRate - B.capacity) * (B.earlyPenalty + B.latePenalty)) =
        B.totalDemand * (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)) *
          (2 / B.capacity) := by
      have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
      by_cases hsub : B.arrivalRate - B.capacity = 0
      · simp [hsub]
      · field_simp
        ring
    have hpos :
        0 < B.totalDemand * (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)) *
          (2 / B.capacity) := by
      have hs : 0 < B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty) := by
        rw [← Bottleneck.schedCoeff_def]
        exact B.schedCoeff_pos
      exact mul_pos (mul_pos B.hDemand_pos hs) (div_pos two_pos B.hCapacity_pos)
    linarith
  rw [revCompLowerBound_def,
    ite_eq_right_iff.mpr (fun h ↦ ((not_lt.mpr (lt_trans hlt_thresh hgt).le) h).elim),
    ite_eq_right_iff.mpr (fun h ↦ ((not_le.mpr hgt) h).elim)]

/-! ### Threshold Ordering and Optimal Dynamic Revenue Positivity -/

lemma staticLowerThreshold_lt_dynamicThreshold (B : Bottleneck) (hc : B.IsCongested) :
    B.staticLowerThreshold < B.dynamicThreshold := by
  rw [B.dynamicThreshold_eq hc]
  linarith [B.maxWaitNoOutside_pos]

lemma dynamicThreshold_lt_staticUpperThreshold (B : Bottleneck) (hc : B.IsCongested) :
    B.dynamicThreshold < B.staticUpperThreshold := by
  rw [B.dynamicThreshold_eq hc, B.staticUpperThreshold_eq hc]
  linarith [B.maxWaitNoOutside_pos]

lemma staticLowerThreshold_lt_staticUpperThreshold (B : Bottleneck) (hc : B.IsCongested) :
    B.staticLowerThreshold < B.staticUpperThreshold :=
  lt_trans (staticLowerThreshold_lt_dynamicThreshold B hc)
    (dynamicThreshold_lt_staticUpperThreshold B hc)

lemma optDynamicRev_nonneg (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff) :
    0 ≤ optDynamicRev B := by
  rw [optDynamicRev_def]
  split_ifs with h
  · have h1 : 0 ≤ B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) :=
      mul_nonneg (mul_nonneg hdiff B.hDemand_pos.le)
        (div_nonneg B.hCapacity_pos.le B.arrivalRate_pos.le)
    exact add_nonneg h1 (dynamic_quad_term_nonneg B)
  · push Not at h
    rw [quad_sched_term_eq B]
    have hTC_lt : B.maxWaitNoOutside < B.costDiff := by
      have hdyn := B.dynamicThreshold_eq hc
      have hthr := B.staticLowerThreshold_pos hc
      linarith
    have hsub : 0 ≤ B.costDiff - B.maxWaitNoOutside / 2 := by
      linarith [B.maxWaitNoOutside_pos]
    calc
      0 ≤ B.totalDemand * (B.costDiff - B.maxWaitNoOutside / 2) :=
        mul_nonneg B.hDemand_pos.le hsub
      _ = B.costDiff * B.totalDemand - B.totalDemand * B.maxWaitNoOutside / 2 := by ring

/-- When `μ < λ` and `0 < z_T - z_C`, the optimal dynamic toll revenue `optDynamicRev B` is
strictly positive. -/
theorem optDynamicRev_pos (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 < B.costDiff) :
    0 < optDynamicRev B := by
  rw [optDynamicRev_def]
  split_ifs with h
  · have h1 : 0 < B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) :=
      mul_pos (mul_pos hdiff B.hDemand_pos) (div_pos B.hCapacity_pos B.arrivalRate_pos)
    linarith [dynamic_quad_term_nonneg B]
  · push Not at h
    rw [quad_sched_term_eq B]
    have hTC_lt : B.maxWaitNoOutside < B.costDiff := by
      have hdyn := B.dynamicThreshold_eq hc
      have hthr := B.staticLowerThreshold_pos hc
      linarith
    have hsub : 0 < B.costDiff - B.maxWaitNoOutside / 2 := by
      linarith [B.maxWaitNoOutside_pos]
    calc
      0 < B.totalDemand * (B.costDiff - B.maxWaitNoOutside / 2) :=
        mul_pos B.hDemand_pos hsub
      _ = B.costDiff * B.totalDemand - B.totalDemand * B.maxWaitNoOutside / 2 := by ring

/-! ### Regime-by-Regime Revenue Ratio Bounds -/

/-- **Regime (i)** (`0 ≤ z_T - z_C < staticLowerThreshold`): multiplicative comparison
`revCompLowerBound B * optDynamicRev B ≤ staticRevenue B (optStaticToll B)`. -/
theorem rev_comp_regime_one (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff)
    (hlt : B.costDiff < B.staticLowerThreshold) :
    revCompLowerBound B * optDynamicRev B ≤ staticRevenue B (optStaticToll B) := by
  have hstat := staticRevenue_opt_regime_one B hlt
  have hdyn_lt : B.costDiff < B.dynamicThreshold :=
    lt_trans hlt (staticLowerThreshold_lt_dynamicThreshold B hc)
  have hdyn : optDynamicRev B =
      B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) +
        B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
          (2 * B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) ^ 2 := by
    rw [optDynamicRev_def, ite_eq_left_iff.mpr (fun h ↦ (h hdyn_lt.le).elim)]
  rcases eq_or_lt_of_le hdiff with hzero | hpos
  · rw [hstat, hdyn, ← hzero]
    simp
  · obtain ⟨hLam, hμ, hlam, he, hL, heL⟩ := bottleneck_basic_ne_zero B
    have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
    have hdiff_ne : B.costDiff ≠ 0 := hpos.ne'
    have hdyn_factor :
        optDynamicRev B =
          staticRevenue B (optStaticToll B) *
            (1 + (1 - B.capacityRatio) / (2 * revCompSlack B)) := by
      rw [hdyn, hstat, revCompSlack_def, Bottleneck.staticLowerThreshold_def,
        Bottleneck.capacityRatio_def]
      field_simp
    have hs_ge : 1 ≤ revCompSlack B := one_le_revCompSlack B hpos hlt.le
    have hs_pos : 0 < revCompSlack B := lt_of_lt_of_le zero_lt_one hs_ge
    have hr_pos : 0 < 1 - B.capacityRatio := B.one_sub_capacityRatio_pos hc
    have hden_pos : 0 < 3 - B.capacityRatio := by linarith
    have h2s_pos : 0 < 2 * revCompSlack B := by linarith
    have hprod_le :
        (2 / (3 - B.capacityRatio)) * (1 + (1 - B.capacityRatio) / (2 * revCompSlack B)) ≤ 1 := by
      have hid :
          (2 / (3 - B.capacityRatio)) * (1 + (1 - B.capacityRatio) / (2 * revCompSlack B)) =
            (2 * revCompSlack B + (1 - B.capacityRatio)) /
              (2 * revCompSlack B + revCompSlack B * (1 - B.capacityRatio)) := by
        field_simp
        ring
      rw [hid, div_le_one (by nlinarith)]
      nlinarith
    have hstat_nonneg : 0 ≤ staticRevenue B (optStaticToll B) := by
      rw [hstat]
      exact mul_nonneg (mul_nonneg hdiff B.hDemand_pos.le)
        (div_nonneg B.hCapacity_pos.le B.arrivalRate_pos.le)
    rw [revCompLowerBound_of_lt_lower B hlt, hdyn_factor,
      mul_comm (staticRevenue B (optStaticToll B)), ← mul_assoc]
    calc
      (2 / (3 - B.capacityRatio) * (1 + (1 - B.capacityRatio) / (2 * revCompSlack B))) *
          staticRevenue B (optStaticToll B)
        ≤ 1 * staticRevenue B (optStaticToll B) :=
          mul_le_mul_of_nonneg_right hprod_le hstat_nonneg
      _ = staticRevenue B (optStaticToll B) := one_mul _

/-- **Regime (i)** (`0 < z_T - z_C < staticLowerThreshold`) in ratio form. -/
theorem rev_comp_regime_one_ratio (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 < B.costDiff)
    (hlt : B.costDiff < B.staticLowerThreshold) :
    revCompLowerBound B ≤ staticRevenue B (optStaticToll B) / optDynamicRev B :=
  (le_div_iff₀ (optDynamicRev_pos B hc hdiff)).mpr (rev_comp_regime_one B hc hdiff.le hlt)

/-- **Regime (ii)** (`staticLowerThreshold ≤ z_T - z_C ≤ staticUpperThreshold`): multiplicative
comparison `revCompLowerBound B * optDynamicRev B ≤ staticRevenue B (optStaticToll B)`. -/
theorem rev_comp_regime_two (B : Bottleneck) (hc : B.IsCongested)
    (hlo : B.staticLowerThreshold ≤ B.costDiff) (hhi : B.costDiff ≤ B.staticUpperThreshold) :
    revCompLowerBound B * optDynamicRev B ≤ staticRevenue B (optStaticToll B) := by
  have hdiff : 0 < B.costDiff := lt_of_lt_of_le (B.staticLowerThreshold_pos hc) hlo
  obtain ⟨hLam, hμ, hlam, he, hL, heL⟩ := bottleneck_basic_ne_zero B
  have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
  have hr_pos : 0 < 1 - B.capacityRatio := B.one_sub_capacityRatio_pos hc
  have hratio_ne : 1 - B.capacity / B.arrivalRate ≠ 0 := by
    rw [← Bottleneck.capacityRatio_def]
    exact hr_pos.ne'
  have hdiff_ne : B.costDiff ≠ 0 := hdiff.ne'
  set X : ℝ := B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate)
  set Y : ℝ :=
    B.costDiff ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
      (2 * B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) ^ 2
  have hstat_decomp :
      staticRevenue B (optStaticToll B) =
        ((2 + revCompSlack B) / 4) * X + (1 / (2 * (1 - B.capacityRatio))) * Y := by
    rw [staticRevenue_opt_regime_two B hc hlo hhi]
    dsimp only [X, Y]
    rw [revCompSlack_def, Bottleneck.staticLowerThreshold_def, Bottleneck.capacityRatio_def]
    field_simp
    ring
  have hX_nonneg : 0 ≤ X :=
    mul_nonneg (mul_nonneg hdiff.le B.hDemand_pos.le)
      (div_nonneg B.hCapacity_pos.le B.arrivalRate_pos.le)
  have hY_nonneg : 0 ≤ Y := dynamic_quad_term_nonneg B
  set m : ℝ := min ((2 + revCompSlack B) / 4) (1 / (2 * (1 - B.capacityRatio)))
  have hs_nonneg : 0 ≤ revCompSlack B := revCompSlack_nonneg B hc hdiff.le
  have hm_nonneg : 0 ≤ m :=
    le_min (by linarith) (div_nonneg zero_le_one (by linarith))
  have hm_le_left : m ≤ (2 + revCompSlack B) / 4 := min_le_left _ _
  have hm_le_right : m ≤ 1 / (2 * (1 - B.capacityRatio)) := min_le_right _ _
  have hunc : optDynamicRev B ≤ X + Y := optDynamicRev_le_unconstrained B
  rw [revCompLowerBound_of_mem B hlo hhi]
  calc
    m * optDynamicRev B ≤ m * (X + Y) := mul_le_mul_of_nonneg_left hunc hm_nonneg
    _ = m * X + m * Y := by ring
    _ ≤ ((2 + revCompSlack B) / 4) * X + (1 / (2 * (1 - B.capacityRatio))) * Y :=
        add_le_add (mul_le_mul_of_nonneg_right hm_le_left hX_nonneg)
          (mul_le_mul_of_nonneg_right hm_le_right hY_nonneg)
    _ = staticRevenue B (optStaticToll B) := hstat_decomp.symm

/-- **Regime (ii)** (`staticLowerThreshold ≤ z_T - z_C ≤ staticUpperThreshold`) in ratio form. -/
theorem rev_comp_regime_two_ratio (B : Bottleneck) (hc : B.IsCongested)
    (hlo : B.staticLowerThreshold ≤ B.costDiff) (hhi : B.costDiff ≤ B.staticUpperThreshold) :
    revCompLowerBound B ≤ staticRevenue B (optStaticToll B) / optDynamicRev B := by
  have hdiff : 0 < B.costDiff := lt_of_lt_of_le (B.staticLowerThreshold_pos hc) hlo
  exact (le_div_iff₀ (optDynamicRev_pos B hc hdiff)).mpr (rev_comp_regime_two B hc hlo hhi)

/-- **Regime (iii)** (`staticUpperThreshold < z_T - z_C`) in ratio form, following the algebraic
chain of Appendix C.1 (`apdx:rev-comp-stativ-v-dynamic`). -/
theorem rev_comp_regime_three_ratio (B : Bottleneck) (hc : B.IsCongested)
    (hgt : B.staticUpperThreshold < B.costDiff) :
    revCompLowerBound B ≤ staticRevenue B (optStaticToll B) / optDynamicRev B := by
  have hdyn_lt_up : B.dynamicThreshold < B.staticUpperThreshold :=
    dynamicThreshold_lt_staticUpperThreshold B hc
  have hdyn_lt : B.dynamicThreshold < B.costDiff := lt_trans hdyn_lt_up hgt
  have hdiff : 0 < B.costDiff :=
    lt_trans (B.staticLowerThreshold_pos hc)
      (lt_trans (staticLowerThreshold_lt_dynamicThreshold B hc) hdyn_lt)
  obtain ⟨hLam, hμ, hlam, he, hL, heL⟩ := bottleneck_basic_ne_zero B
  have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
  have hTC_pos : 0 < B.maxWaitNoOutside := B.maxWaitNoOutside_pos
  have hTC_ne : B.maxWaitNoOutside ≠ 0 := hTC_pos.ne'
  have hdyn_rev :
      optDynamicRev B = B.costDiff * B.totalDemand - B.totalDemand * B.maxWaitNoOutside / 2 := by
    rw [optDynamicRev_def, ite_eq_right_iff.mpr (fun h ↦ ((not_le.mpr hdyn_lt) h).elim),
      quad_sched_term_eq B]
  have hstat_rev :
      staticRevenue B (optStaticToll B) =
        B.costDiff * B.totalDemand - B.totalDemand * B.maxWaitNoOutside := by
    rw [staticRevenue_opt_regime_three B hc hgt, Bottleneck.maxWaitNoOutside_def]
    field_simp
  have hdyn_pos : 0 < optDynamicRev B := optDynamicRev_pos B hc hdiff
  have hden_pos : 0 < 2 * B.costDiff / B.maxWaitNoOutside - 1 := by
    have hprod : 0 < B.maxWaitNoOutside * (2 * B.costDiff / B.maxWaitNoOutside - 1) := by
      have hid :
          B.maxWaitNoOutside * (2 * B.costDiff / B.maxWaitNoOutside - 1) =
            2 * (B.costDiff - B.maxWaitNoOutside / 2) := by
        field_simp
      rw [hid]
      have hsub_pos : 0 < B.costDiff - B.maxWaitNoOutside / 2 := by
        have h1 : B.maxWaitNoOutside < B.dynamicThreshold := by
          rw [B.dynamicThreshold_eq hc]
          linarith [B.staticLowerThreshold_pos hc]
        linarith
      linarith
    exact pos_of_mul_pos_right hprod hTC_pos.le
  have hratio_id :
      staticRevenue B (optStaticToll B) / optDynamicRev B =
        1 - 1 / (2 * B.costDiff / B.maxWaitNoOutside - 1) := by
    rw [hstat_rev, hdyn_rev]
    have hrev_ne :
        B.costDiff * B.totalDemand - B.totalDemand * B.maxWaitNoOutside / 2 ≠ 0 := by
      linarith [hdyn_rev, hdyn_pos]
    have hden_ne : 2 * B.costDiff / B.maxWaitNoOutside - 1 ≠ 0 := hden_pos.ne'
    have h2_ne : B.costDiff * 2 - B.maxWaitNoOutside ≠ 0 := by
      have h1 : B.maxWaitNoOutside < B.dynamicThreshold := by
        rw [B.dynamicThreshold_eq hc]
        linarith [B.staticLowerThreshold_pos hc]
      linarith
    field_simp
    ring
  have hthresh_ratio :
      2 * B.staticUpperThreshold / B.maxWaitNoOutside - 1 =
        (3 * B.arrivalRate - B.capacity) / (B.arrivalRate - B.capacity) := by
    rw [B.staticUpperThreshold_def, B.maxWaitNoOutside_eq_mul_schedCoeff, Bottleneck.schedCoeff_def]
    field_simp
    ring
  have hden_ge :
      (3 * B.arrivalRate - B.capacity) / (B.arrivalRate - B.capacity) ≤
        2 * B.costDiff / B.maxWaitNoOutside - 1 := by
    rw [← hthresh_ratio]
    have hdiv : 2 * B.staticUpperThreshold / B.maxWaitNoOutside ≤
        2 * B.costDiff / B.maxWaitNoOutside :=
      div_le_div_of_nonneg_right (by linarith) hTC_pos.le
    linarith
  have hnum_pos : 0 < 3 * B.arrivalRate - B.capacity := by
    linarith [B.hCapacity_pos, B.isCongested_iff.mp hc]
  have hsub_pos : 0 < B.arrivalRate - B.capacity := sub_pos.mpr (B.isCongested_iff.mp hc)
  have hfrac_pos : 0 < (3 * B.arrivalRate - B.capacity) / (B.arrivalRate - B.capacity) :=
    div_pos hnum_pos hsub_pos
  have hinv_le :
      1 / (2 * B.costDiff / B.maxWaitNoOutside - 1) ≤
        (B.arrivalRate - B.capacity) / (3 * B.arrivalRate - B.capacity) := by
    calc
      1 / (2 * B.costDiff / B.maxWaitNoOutside - 1)
        ≤ 1 / ((3 * B.arrivalRate - B.capacity) / (B.arrivalRate - B.capacity)) :=
          one_div_le_one_div_of_le hfrac_pos hden_ge
      _ = (B.arrivalRate - B.capacity) / (3 * B.arrivalRate - B.capacity) := one_div_div _ _
  have hthird_le :
      (B.arrivalRate - B.capacity) / (3 * B.arrivalRate - B.capacity) ≤ (1 : ℝ) / 3 := by
    rw [div_le_div_iff₀ hnum_pos three_pos]
    linarith [B.hCapacity_pos]
  rw [revCompLowerBound_of_upper_lt B hgt, hratio_id]
  linarith

/-- **Regime (iii)** (`staticUpperThreshold < z_T - z_C`) in multiplicative form. -/
theorem rev_comp_regime_three (B : Bottleneck) (hc : B.IsCongested)
    (hgt : B.staticUpperThreshold < B.costDiff) :
    revCompLowerBound B * optDynamicRev B ≤ staticRevenue B (optStaticToll B) := by
  have hdiff : 0 < B.costDiff :=
    lt_trans (B.staticLowerThreshold_pos hc)
      (lt_trans (staticLowerThreshold_lt_staticUpperThreshold B hc) hgt)
  exact (le_div_iff₀ (optDynamicRev_pos B hc hdiff)).mp (rev_comp_regime_three_ratio B hc hgt)

/-! ### Unified Theorem 2 and Global Worst-Case Guarantees -/

/-- **Theorem `thm:rev-comp-static-v-dynamic` (Multiplicative Form):** For all `μ < λ` and
`z_T ≥ z_C`, `revCompLowerBound B * optDynamicRev B ≤ staticRevenue B (optStaticToll B)`. -/
theorem rev_comp_static_vs_dynamic_mul (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) :
    revCompLowerBound B * optDynamicRev B ≤ staticRevenue B (optStaticToll B) := by
  by_cases h1 : B.costDiff < B.staticLowerThreshold
  · exact rev_comp_regime_one B hc hdiff h1
  · push Not at h1
    by_cases h2 : B.costDiff ≤ B.staticUpperThreshold
    · exact rev_comp_regime_two B hc h1 h2
    · push Not at h2
      exact rev_comp_regime_three B hc h2

/-- **Theorem `thm:rev-comp-static-v-dynamic` (Ratio Form):** For `μ < λ` and `z_T > z_C`,
the ratio of static to dynamic optimal revenue satisfies
`revCompLowerBound B ≤ staticRevenue B (optStaticToll B) / optDynamicRev B`. -/
theorem revenue_ratio_static_vs_dynamic (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 < B.costDiff) :
    revCompLowerBound B ≤ staticRevenue B (optStaticToll B) / optDynamicRev B :=
  (le_div_iff₀ (optDynamicRev_pos B hc hdiff)).mpr
    (rev_comp_static_vs_dynamic_mul B hc hdiff.le)

/-- **Theorem `thm:rev-comp-static-v-dynamic` (Equilibrium Revenue Form):** Direct comparison
against the equilibrium revenue `(optDynamicEq B hc hdiff.le).revenue` of the optimal dynamic
tolling schedule. -/
theorem revenue_ratio_static_vs_dynamic_eq (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 < B.costDiff) :
    revCompLowerBound B ≤
      staticRevenue B (optStaticToll B) / (optDynamicEq B hc hdiff.le).revenue := by
  rw [optDynamicEq_revenue_eq_optDynamicRev B hc hdiff.le]
  exact revenue_ratio_static_vs_dynamic B hc hdiff

/-- Across all parameter regimes with `μ < λ` and `z_T > z_C`, the piecewise lower bound
`revCompLowerBound B` is at least `1 / 2`. -/
theorem half_le_revCompLowerBound (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 < B.costDiff) :
    (1 : ℝ) / 2 ≤ revCompLowerBound B := by
  by_cases h1 : B.costDiff < B.staticLowerThreshold
  · rw [revCompLowerBound_of_lt_lower B h1]
    have hr_pos : 0 < B.capacityRatio := B.capacityRatio_pos
    have hr_lt : B.capacityRatio < 1 := B.capacityRatio_lt_one hc
    have hden_pos : 0 < 3 - B.capacityRatio := by linarith
    rw [le_div_iff₀ hden_pos]
    linarith
  · push Not at h1
    by_cases h2 : B.costDiff ≤ B.staticUpperThreshold
    · rw [revCompLowerBound_of_mem B h1 h2]
      refine le_min ?_ ?_
      · have hs : 0 ≤ revCompSlack B := revCompSlack_nonneg B hc hdiff.le
        linarith
      · have hr_pos : 0 < B.capacityRatio := B.capacityRatio_pos
        have hr_lt : B.capacityRatio < 1 := B.capacityRatio_lt_one hc
        have hden_pos : 0 < 2 * (1 - B.capacityRatio) := by linarith
        rw [le_div_iff₀ hden_pos]
        linarith
    · push Not at h2
      rw [revCompLowerBound_of_upper_lt B h2]
      norm_num

/-- **Global `1 / 2` Worst-Case Guarantee:** Under `μ < λ` and `z_T > z_C`, static
revenue-optimal tolls always achieve at least half of the optimal dynamic revenue. -/
theorem half_le_revenue_ratio_static_vs_dynamic (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 < B.costDiff) :
    (1 : ℝ) / 2 ≤ staticRevenue B (optStaticToll B) / (optDynamicEq B hc hdiff.le).revenue :=
  le_trans (half_le_revCompLowerBound B hc hdiff)
    (revenue_ratio_static_vs_dynamic_eq B hc hdiff)

/-- In the outer regimes (`z_T - z_C < staticLowerThreshold` or
`staticUpperThreshold < z_T - z_C`), `revCompLowerBound B` is at least `2 / 3`. -/
theorem two_thirds_le_revCompLowerBound_outer_regimes (B : Bottleneck) (hc : B.IsCongested)
    (houter : B.costDiff < B.staticLowerThreshold ∨ B.staticUpperThreshold < B.costDiff) :
    (2 : ℝ) / 3 ≤ revCompLowerBound B := by
  rcases houter with hlt | hgt
  · rw [revCompLowerBound_of_lt_lower B hlt]
    have hr_pos : 0 < B.capacityRatio := B.capacityRatio_pos
    have hr_lt : B.capacityRatio < 1 := B.capacityRatio_lt_one hc
    have hden_pos : 0 < 3 - B.capacityRatio := by linarith
    rw [div_le_div_iff₀ three_pos hden_pos]
    linarith
  · rw [revCompLowerBound_of_upper_lt B hgt]

/-- **Outer-Regime `2 / 3` Worst-Case Guarantee:** Whenever `z_T - z_C` lies strictly below
`staticLowerThreshold` or strictly above `staticUpperThreshold` (with `μ < λ` and `z_T > z_C`),
static revenue-optimal tolls achieve at least two-thirds of the optimal dynamic revenue. -/
theorem two_thirds_le_revenue_ratio_outer_regimes (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 < B.costDiff)
    (houter : B.costDiff < B.staticLowerThreshold ∨ B.staticUpperThreshold < B.costDiff) :
    (2 : ℝ) / 3 ≤ staticRevenue B (optStaticToll B) / (optDynamicEq B hc hdiff.le).revenue :=
  le_trans (two_thirds_le_revCompLowerBound_outer_regimes B hc houter)
    (revenue_ratio_static_vs_dynamic_eq B hc hdiff)

end Papers.arxiv_2602_21495

end
