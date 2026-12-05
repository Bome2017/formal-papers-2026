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

public import Papers.arxiv_2602_21495.SystemCost
import all Papers.arxiv_2602_21495.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total System Cost Bounds and Unbounded Ratios in Vickrey's Bottleneck Model

This module formalizes the minimum achievable total system cost benchmark `SC*`
(Gonzales and Daganzo 2012), variational optimality over all admissible tolled equilibria and
static tolls, constant-factor `2`-approximation system cost bounds (`thm:sc-comp-static-v-dynamic`),
and unbounded static-vs-optimal system cost ratios (`prop:unbounded-sc-ratios`).

## Main declarations
- `Papers.arxiv_2602_21495.gonzalesDaganzoObj`,
  `Papers.arxiv_2602_21495.optTransitWindow`,
  `Papers.arxiv_2602_21495.minSystemCost`: minimum achievable total system cost `SC*`
  (Gonzales and Daganzo 2012; Appendix C.2, `apdx:pf-sc-comp`).
- `Papers.arxiv_2602_21495.minSystemCost_le_gonzalesDaganzo`,
  `Papers.arxiv_2602_21495.minSystemCost_le_eq_systemCost`,
  `Papers.arxiv_2602_21495.minSystemCost_le_staticSystemCost`: variational optimality of `SC*`
  over all admissible tolled equilibria and static tolls.
- `Papers.arxiv_2602_21495.dynamic_systemCost_le_two_opt`,
  `Papers.arxiv_2602_21495.static_systemCost_le_two_opt`,
  `Papers.arxiv_2602_21495.systemCost_comp_static_vs_dynamic`,
  `Papers.arxiv_2602_21495.dynamic_systemCost_ratio_le_two`,
  `Papers.arxiv_2602_21495.static_systemCost_ratio_le_two`,
  `Papers.arxiv_2602_21495.bayBridge_systemCost_comp_witness`: `2`-approximation system cost
  guarantees and calibrated Bay Bridge non-vacuity witness (`thm:sc-comp-static-v-dynamic`).
- `Papers.arxiv_2602_21495.unbounded_sc_ratio_identity`,
  `Papers.arxiv_2602_21495.tendsto_unbounded_sc_ratio`,
  `Papers.arxiv_2602_21495.tendsto_bottleneck_sc_ratio_atTop`,
  `Papers.arxiv_2602_21495.tendsto_bottleneck_sc_ratio_atTop_explicit`,
  `Papers.arxiv_2602_21495.fixed_zT_regime_one_near_capacity`: unbounded system cost ratio
  identity and asymptotic divergence (`prop:unbounded-sc-ratios`).

## Source correspondence
Formalizes Section `subsec:system-cost-bottleneck-comp` (`thm:sc-comp-static-v-dynamic`,
`prop:unbounded-sc-ratios`, `arxiv_oct2026.tex:1140-1143`), Appendix C.2 (`apdx:pf-sc-comp`,
`arxiv_oct2026.tex:1998`), and Appendix C.3 (`apdx:unbounded-sc-ratios`,
`arxiv_oct2026.tex:2033-2040`) of `arXiv:2602.21495v3`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21495

open Filter Topology

private lemma syscost_ne_zero (B : Bottleneck) :
    B.totalDemand ≠ 0 ∧ B.capacity ≠ 0 ∧ B.arrivalRate ≠ 0 ∧
      B.earlyPenalty ≠ 0 ∧ B.latePenalty ≠ 0 ∧ B.earlyPenalty + B.latePenalty ≠ 0 :=
  ⟨B.hDemand_pos.ne', B.hCapacity_pos.ne', B.arrivalRate_pos.ne',
    B.hEarly_pos.ne', B.hLate_pos.ne', B.early_add_late_pos.ne'⟩

/-! ### Minimum Achievable System Cost `SC*` (Gonzales and Daganzo 2012) -/

/-- Variational objective of Gonzales and Daganzo (2012) as a function of the transit service
window `t_T ∈ [0, Λ / λ]` (Appendix C.2, `apdx:pf-sc-comp`, `arxiv_oct2026.tex:1998`). -/
noncomputable def gonzalesDaganzoObj (B : Bottleneck) (tT : ℝ) : ℝ :=
  B.transitCost * ((B.arrivalRate - B.capacity) * tT) +
    B.carCost * (B.totalDemand - (B.arrivalRate - B.capacity) * tT) +
    B.schedCoeff / 2 * (B.totalDemand - B.arrivalRate * tT) ^ 2 *
      (1 / B.capacity - 1 / B.arrivalRate)

lemma gonzalesDaganzoObj_def (B : Bottleneck) (tT : ℝ) :
    gonzalesDaganzoObj B tT =
      B.transitCost * ((B.arrivalRate - B.capacity) * tT) +
        B.carCost * (B.totalDemand - (B.arrivalRate - B.capacity) * tT) +
        B.schedCoeff / 2 * (B.totalDemand - B.arrivalRate * tT) ^ 2 *
          (1 / B.capacity - 1 / B.arrivalRate) := by rfl

/-- Optimal transit service window `t_T^* ∈ [0, Λ / λ]` (Appendix C.2, `apdx:pf-sc-comp`). -/
noncomputable def optTransitWindow (B : Bottleneck) : ℝ :=
  if B.costDiff ≤ 0 then B.rushDuration
  else if B.costDiff < B.maxWaitNoOutside then
    B.rushDuration - B.costDiff * (B.capacity / B.arrivalRate) / B.schedCoeff
  else 0

lemma optTransitWindow_def (B : Bottleneck) :
    optTransitWindow B =
      if B.costDiff ≤ 0 then B.rushDuration
      else if B.costDiff < B.maxWaitNoOutside then
        B.rushDuration - B.costDiff * (B.capacity / B.arrivalRate) / B.schedCoeff
      else 0 := by rfl

lemma optTransitWindow_mem (B : Bottleneck) : optTransitWindow B ∈ Set.Icc 0 B.rushDuration := by
  rw [optTransitWindow_def]
  split_ifs with h1 h2
  · exact ⟨B.rushDuration_pos.le, le_rfl⟩
  · push Not at h1
    have hsub_nn := div_nonneg (mul_nonneg h1.le
      (div_nonneg B.hCapacity_pos.le B.arrivalRate_pos.le)) B.schedCoeff_pos.le
    have hsub_lt : B.costDiff * (B.capacity / B.arrivalRate) / B.schedCoeff < B.rushDuration := by
      rw [B.maxWaitNoOutside_eq_mul_schedCoeff] at h2
      have h1' := div_lt_div_of_pos_right h2 B.schedCoeff_pos
      rw [mul_div_cancel_right₀ _ B.schedCoeff_pos.ne'] at h1'
      have h2' := mul_lt_mul_of_pos_right h1' (div_pos B.hCapacity_pos B.arrivalRate_pos)
      have hμ := B.hCapacity_pos.ne'; have hlam := B.arrivalRate_pos.ne'
      have hrew : B.totalDemand / B.capacity * (B.capacity / B.arrivalRate) = B.rushDuration := by
        rw [← B.demand_div_arrivalRate]; field_simp
      rwa [hrew, div_mul_eq_mul_div] at h2'
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, B.rushDuration_pos.le⟩

/-- Minimum achievable total system cost `SC*` across all feasible schedules
(Appendix C.2, `apdx:pf-sc-comp`). -/
noncomputable def minSystemCost (B : Bottleneck) : ℝ :=
  if B.costDiff ≤ 0 then B.transitCost * B.totalDemand
  else if B.costDiff < B.maxWaitNoOutside then
    B.carCost * B.totalDemand + (1 - B.capacityRatio) * B.totalDemand * B.costDiff -
      (1 - B.capacityRatio) * (B.capacity / (2 * B.schedCoeff)) * B.costDiff ^ 2
  else
    B.carCost * B.totalDemand +
      (B.schedCoeff / 2) * B.totalDemand ^ 2 * (1 / B.capacity - 1 / B.arrivalRate)

lemma minSystemCost_def (B : Bottleneck) :
    minSystemCost B =
      if B.costDiff ≤ 0 then B.transitCost * B.totalDemand
      else if B.costDiff < B.maxWaitNoOutside then
        B.carCost * B.totalDemand + (1 - B.capacityRatio) * B.totalDemand * B.costDiff -
          (1 - B.capacityRatio) * (B.capacity / (2 * B.schedCoeff)) * B.costDiff ^ 2
      else
        B.carCost * B.totalDemand +
          (B.schedCoeff / 2) * B.totalDemand ^ 2 * (1 / B.capacity - 1 / B.arrivalRate) := by rfl

lemma minSystemCost_of_le_zero (B : Bottleneck) (h : B.costDiff ≤ 0) :
    minSystemCost B = B.transitCost * B.totalDemand := by
  rw [minSystemCost_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

lemma minSystemCost_of_between (B : Bottleneck) (hpos : 0 < B.costDiff)
    (hlt : B.costDiff < B.maxWaitNoOutside) :
    minSystemCost B =
      B.carCost * B.totalDemand + (1 - B.capacityRatio) * B.totalDemand * B.costDiff -
        (1 - B.capacityRatio) * (B.capacity / (2 * B.schedCoeff)) * B.costDiff ^ 2 := by
  rw [minSystemCost_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hpos h).elim),
    ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn)]

lemma minSystemCost_of_ge_maxWait (B : Bottleneck) (hge : B.maxWaitNoOutside ≤ B.costDiff) :
    minSystemCost B =
      B.carCost * B.totalDemand +
        (B.schedCoeff / 2) * B.totalDemand ^ 2 * (1 / B.capacity - 1 / B.arrivalRate) := by
  have hnot : ¬(B.costDiff ≤ 0) := by linarith [B.maxWaitNoOutside_pos]
  rw [minSystemCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hge h).elim)]

private lemma minSystemCost_between_factor (B : Bottleneck) :
    B.carCost * B.totalDemand + (1 - B.capacityRatio) * B.totalDemand * B.costDiff -
        (1 - B.capacityRatio) * (B.capacity / (2 * B.schedCoeff)) * B.costDiff ^ 2 =
      B.carCost * B.totalDemand +
        (1 - B.capacityRatio) * B.totalDemand * B.costDiff *
          (1 - B.costDiff / (2 * B.maxWaitNoOutside)) := by
  rw [B.maxWaitNoOutside_eq_mul_schedCoeff]
  have hμ := B.hCapacity_pos.ne'; have hs := B.schedCoeff_pos.ne'; have hD := B.hDemand_pos.ne'
  field_simp; ring

lemma minSystemCost_nonneg (B : Bottleneck) (hc : B.IsCongested) (hcar : 0 ≤ B.carCost)
    (hdiff : 0 ≤ B.costDiff) : 0 ≤ minSystemCost B := by
  rw [minSystemCost_def]
  split_ifs with h1 h2
  · exact mul_nonneg (by rw [Bottleneck.costDiff_def] at hdiff; linarith) B.hDemand_pos.le
  · push Not at h1
    rw [minSystemCost_between_factor]
    have hlt2 : B.costDiff / (2 * B.maxWaitNoOutside) ≤ 1 := by
      rw [div_le_one (mul_pos two_pos B.maxWaitNoOutside_pos)]; linarith [B.maxWaitNoOutside_pos]
    exact add_nonneg (mul_nonneg hcar B.hDemand_pos.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (B.one_sub_capacityRatio_pos hc).le B.hDemand_pos.le)
        h1.le) (sub_nonneg.mpr hlt2))
  · exact add_nonneg (mul_nonneg hcar B.hDemand_pos.le)
      (mul_nonneg (mul_nonneg (div_nonneg B.schedCoeff_pos.le two_pos.le) (sq_nonneg _))
        (sub_nonneg.mpr (one_div_le_one_div_of_le B.hCapacity_pos (B.isCongested_iff.mp hc).le)))

lemma minSystemCost_pos (B : Bottleneck) (hc : B.IsCongested) (hcar : 0 ≤ B.carCost)
    (hdiff : 0 ≤ B.costDiff) (hne : 0 < B.carCost ∨ 0 < B.costDiff) :
    0 < minSystemCost B := by
  rw [minSystemCost_def]
  split_ifs with h1 h2
  · have heq := le_antisymm h1 hdiff
    have htr : 0 < B.transitCost := by
      rcases hne with hc_pos | hd_pos
      · rw [Bottleneck.costDiff_def] at heq; linarith
      · linarith
    exact mul_pos htr B.hDemand_pos
  · push Not at h1
    rw [minSystemCost_between_factor]
    have hlt2 : B.costDiff / (2 * B.maxWaitNoOutside) < 1 := by
      rw [div_lt_one (mul_pos two_pos B.maxWaitNoOutside_pos)]; linarith [B.maxWaitNoOutside_pos]
    have hpos2 := mul_pos (mul_pos (mul_pos (B.one_sub_capacityRatio_pos hc) B.hDemand_pos) h1)
      (sub_pos.mpr hlt2)
    linarith [mul_nonneg hcar B.hDemand_pos.le]
  · have hpos2 := mul_pos (mul_pos (div_pos B.schedCoeff_pos two_pos) (sq_pos_of_pos B.hDemand_pos))
      (sub_pos.mpr (one_div_lt_one_div_of_lt B.hCapacity_pos (B.isCongested_iff.mp hc)))
    linarith [mul_nonneg hcar B.hDemand_pos.le]

/-- Lower bound `minSystemCost B ≤ gonzalesDaganzoObj B tT` for all `tT ∈ [0, Λ / λ]`. -/
theorem minSystemCost_le_gonzalesDaganzo (B : Bottleneck) (hc : B.IsCongested)
    {tT : ℝ} (htT : tT ∈ Set.Icc 0 B.rushDuration) :
    minSystemCost B ≤ gonzalesDaganzoObj B tT := by
  obtain ⟨hD, hμ, hlam, _, _, _⟩ := syscost_ne_zero B
  have hs := B.schedCoeff_pos.ne'
  have hc_lt := B.isCongested_iff.mp hc
  have hinv_pos : 0 < 1 / B.capacity - 1 / B.arrivalRate :=
    sub_pos.mpr (one_div_lt_one_div_of_lt B.hCapacity_pos hc_lt)
  rw [minSystemCost_def]
  split_ifs with h1 h2
  · rw [gonzalesDaganzoObj_def]
    have hcar_ge : B.transitCost ≤ B.carCost := by rw [Bottleneck.costDiff_def] at h1; linarith
    have hmass_nn : 0 ≤ B.totalDemand - (B.arrivalRate - B.capacity) * tT := by
      have h1' := mul_le_mul_of_nonneg_left htT.2 (sub_pos.mpr hc_lt).le
      have h2' : (B.arrivalRate - B.capacity) * B.rushDuration =
          B.totalDemand - B.capacity * B.rushDuration := by
        rw [sub_mul, B.arrivalRate_mul_rushDuration]
      linarith [mul_pos B.hCapacity_pos B.rushDuration_pos]
    have hquad_nn := mul_nonneg (mul_nonneg (div_nonneg B.schedCoeff_pos.le two_pos.le)
      (sq_nonneg (B.totalDemand - B.arrivalRate * tT))) hinv_pos.le
    calc B.transitCost * B.totalDemand
        = B.transitCost * ((B.arrivalRate - B.capacity) * tT) +
            B.transitCost * (B.totalDemand - (B.arrivalRate - B.capacity) * tT) := by ring
      _ ≤ B.transitCost * ((B.arrivalRate - B.capacity) * tT) +
            B.carCost * (B.totalDemand - (B.arrivalRate - B.capacity) * tT) := by
          linarith [mul_le_mul_of_nonneg_right hcar_ge hmass_nn]
      _ ≤ gonzalesDaganzoObj B tT := by rw [gonzalesDaganzoObj_def]; linarith
  · push Not at h1
    have hsq : gonzalesDaganzoObj B tT -
        (B.carCost * B.totalDemand + (1 - B.capacityRatio) * B.totalDemand * B.costDiff -
          (1 - B.capacityRatio) * (B.capacity / (2 * B.schedCoeff)) * B.costDiff ^ 2) =
        B.schedCoeff / 2 * (1 / B.capacity - 1 / B.arrivalRate) *
          (B.arrivalRate * tT - (B.totalDemand - B.costDiff * B.capacity / B.schedCoeff)) ^ 2 := by
      rw [gonzalesDaganzoObj_def, Bottleneck.costDiff_def, Bottleneck.capacityRatio_def]
      field_simp; ring
    have hnn := mul_nonneg (mul_nonneg (div_nonneg B.schedCoeff_pos.le two_pos.le) hinv_pos.le)
      (sq_nonneg (B.arrivalRate * tT - (B.totalDemand - B.costDiff * B.capacity / B.schedCoeff)))
    linarith
  · push Not at h2
    have hgap : gonzalesDaganzoObj B tT -
        (B.carCost * B.totalDemand +
          (B.schedCoeff / 2) * B.totalDemand ^ 2 * (1 / B.capacity - 1 / B.arrivalRate)) =
        B.arrivalRate * tT * (1 - B.capacityRatio) * (B.costDiff - B.maxWaitNoOutside) +
          B.schedCoeff / 2 * (B.arrivalRate * tT) ^ 2 *
            (1 / B.capacity - 1 / B.arrivalRate) := by
      rw [gonzalesDaganzoObj_def, Bottleneck.costDiff_def, Bottleneck.capacityRatio_def,
        B.maxWaitNoOutside_eq_mul_schedCoeff]; field_simp; ring
    have hnn := add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg B.arrivalRate_pos.le htT.1)
        (B.one_sub_capacityRatio_pos hc).le) (sub_nonneg.mpr h2))
      (mul_nonneg (mul_nonneg (div_nonneg B.schedCoeff_pos.le two_pos.le)
        (sq_nonneg (B.arrivalRate * tT))) hinv_pos.le)
    linarith

/-- Attainment of `minSystemCost B` at `optTransitWindow B` whenever `0 ≤ z_T - z_C`. -/
theorem gonzalesDaganzoObj_optTransitWindow (B : Bottleneck) (hdiff : 0 ≤ B.costDiff) :
    gonzalesDaganzoObj B (optTransitWindow B) = minSystemCost B := by
  obtain ⟨hD, hμ, hlam, _, _, _⟩ := syscost_ne_zero B
  have hs := B.schedCoeff_pos.ne'
  rw [optTransitWindow_def, minSystemCost_def, gonzalesDaganzoObj_def]
  split_ifs with h1 h2
  · have htc : B.carCost = B.transitCost := by
      have := le_antisymm h1 hdiff; rw [Bottleneck.costDiff_def] at this; linarith
    rw [B.arrivalRate_mul_rushDuration, sub_self, zero_pow two_ne_zero, mul_zero,
      zero_mul, add_zero, htc]; ring
  · rw [B.demand_div_arrivalRate.symm, Bottleneck.costDiff_def, Bottleneck.capacityRatio_def]
    field_simp; ring
  · ring

/-- Variational optimality of `minSystemCost B`: every admissible tolled equilibrium schedule
`E : BottleneckTolledEq B` incurs total system cost at least `minSystemCost B`. -/
theorem minSystemCost_le_eq_systemCost (B : Bottleneck) (hc : B.IsCongested)
    (E : BottleneckTolledEq B) :
    minSystemCost B ≤ E.systemCost := by
  obtain ⟨hD, hμ, hlam, _, _, _⟩ := syscost_ne_zero B
  set tT := E.tC - E.tB
  have htT_mem : tT ∈ Set.Icc 0 B.rushDuration :=
    ⟨sub_nonneg.mpr E.htB_le_tC,
      by rw [Bottleneck.rushDuration_def]; linarith [E.ht₁_le_tB, E.htC_le_t₂]⟩
  have hcar_mass : B.capacity * (E.tD - E.tA) =
      B.totalDemand - (B.arrivalRate - B.capacity) * tT := by
    have hsplit : E.tD - E.tA = tT + ((E.tB - E.tA) + (E.tD - E.tC)) := by dsimp only [tT]; ring
    rw [hsplit, mul_add, mul_add, E.hMass_early, E.hMass_late]
    have hsum : B.arrivalRate * (E.tB - B.t₁) + B.arrivalRate * (B.t₂ - E.tC) =
        B.arrivalRate * B.rushDuration - B.arrivalRate * tT := by
      rw [Bottleneck.rushDuration_def]; dsimp only [tT]; ring
    rw [hsum, B.arrivalRate_mul_rushDuration]; ring
  have hdemand_rem : (1 - E.midFrac) * B.totalDemand = B.totalDemand - B.arrivalRate * tT := by
    rw [BottleneckTolledEq.midFrac_def, ← B.arrivalRate_mul_rushDuration]
    have hr := B.rushDuration_pos.ne'; dsimp only [tT]; field_simp
  have hquad_lb :
      B.schedCoeff / 2 * (B.totalDemand - B.arrivalRate * tT) ^ 2 *
          (1 / B.capacity - 1 / B.arrivalRate) ≤ E.schedCost := by
    have hmul := mul_le_mul_of_nonneg_left E.quad_penalty_ge (B.one_sub_capacityRatio_pos hc).le
    have hrew : (1 - B.capacityRatio) *
        (B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff * (1 - E.midFrac) ^ 2) =
        B.schedCoeff / 2 * ((1 - E.midFrac) * B.totalDemand) ^ 2 *
          (1 / B.capacity - 1 / B.arrivalRate) := by
      rw [Bottleneck.capacityRatio_def]; field_simp
    rw [hrew, hdemand_rem] at hmul; rw [BottleneckTolledEq.schedCost_def]; linarith
  have h2 : gonzalesDaganzoObj B tT ≤ E.systemCost := by
    rw [gonzalesDaganzoObj_def, ← hcar_mass]; linarith [E.systemCost_ge_noWait]
  exact (minSystemCost_le_gonzalesDaganzo B hc htT_mem).trans h2

private lemma minSystemCost_le_mixedStaticSystemCost (B : Bottleneck) (hc : B.IsCongested)
    {τ : ℝ} (hlo : B.costDiff - B.maxWaitNoOutside ≤ τ) (hhi : τ ≤ B.costDiff) :
    minSystemCost B ≤ mixedStaticSystemCost B τ := by
  obtain ⟨hD, hμ, hlam, he, hL, heL⟩ := syscost_ne_zero B
  set w := B.costDiff - τ
  have hw0 : 0 ≤ w := sub_nonneg.mpr hhi
  have hw1 : w ≤ B.maxWaitNoOutside := by dsimp only [w]; linarith
  set tT := (1 - w / B.maxWaitNoOutside) * B.rushDuration
  have htT_mem : tT ∈ Set.Icc 0 B.rushDuration := by
    have hq_nn := div_nonneg hw0 B.maxWaitNoOutside_pos.le
    have hq_le := (div_le_one B.maxWaitNoOutside_pos).mpr hw1
    exact ⟨mul_nonneg (sub_nonneg.mpr hq_le) B.rushDuration_pos.le,
      mul_le_of_le_one_left B.rushDuration_pos.le (sub_le_self 1 hq_nn)⟩
  have hid : mixedStaticSystemCost B τ =
      gonzalesDaganzoObj B tT +
        w * ((1 - w / B.maxWaitNoOutside) * (B.totalDemand * B.capacity / B.arrivalRate) +
          B.capacity * w / 2 * (1 / B.earlyPenalty + 1 / B.latePenalty)) := by
    rw [mixedStaticSystemCost_eq_normalized, gonzalesDaganzoObj_def]
    dsimp only [tT, w]
    rw [← B.demand_div_arrivalRate, Bottleneck.maxWaitNoOutside_def, Bottleneck.schedCoeff_def]
    field_simp; ring
  have h2 := mul_nonneg hw0 (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ((div_le_one B.maxWaitNoOutside_pos).mpr hw1))
      (div_nonneg (mul_nonneg B.hDemand_pos.le B.hCapacity_pos.le) B.arrivalRate_pos.le))
    (mul_nonneg (div_nonneg (mul_nonneg B.hCapacity_pos.le hw0) two_pos.le)
      (add_nonneg (one_div_nonneg.mpr B.hEarly_pos.le) (one_div_nonneg.mpr B.hLate_pos.le))))
  linarith [minSystemCost_le_gonzalesDaganzo B hc htT_mem]

/-- `minSystemCost B` lower-bounds `staticSystemCost B τ` for every static toll `τ : ℝ`. -/
theorem minSystemCost_le_staticSystemCost (B : Bottleneck) (hc : B.IsCongested) (τ : ℝ) :
    minSystemCost B ≤ staticSystemCost B τ := by
  by_cases hgt : B.costDiff < τ
  · rw [staticSystemCost_of_gt B hgt]
    by_cases h0 : B.costDiff ≤ 0
    · rw [minSystemCost_of_le_zero B h0]
    · push Not at h0
      have hcar_le : B.carCost ≤ B.transitCost := by rw [Bottleneck.costDiff_def] at h0; linarith
      have hgd : gonzalesDaganzoObj B B.rushDuration ≤ B.transitCost * B.totalDemand := by
        rw [gonzalesDaganzoObj_def, B.arrivalRate_mul_rushDuration, sub_self,
          zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
        have hmass : B.totalDemand - (B.arrivalRate - B.capacity) * B.rushDuration =
            B.capacity * B.rushDuration := by
          rw [sub_mul, B.arrivalRate_mul_rushDuration]; ring
        have hstep := mul_le_mul_of_nonneg_right hcar_le
          (mul_nonneg B.hCapacity_pos.le B.rushDuration_pos.le)
        have hsum : B.transitCost * ((B.arrivalRate - B.capacity) * B.rushDuration) +
            B.transitCost * (B.capacity * B.rushDuration) = B.transitCost * B.totalDemand := by
          calc B.transitCost * ((B.arrivalRate - B.capacity) * B.rushDuration) +
                B.transitCost * (B.capacity * B.rushDuration)
              = B.transitCost * (B.arrivalRate * B.rushDuration) := by ring
            _ = B.transitCost * B.totalDemand := by rw [B.arrivalRate_mul_rushDuration]
        rw [hmass]; linarith
      exact (minSystemCost_le_gonzalesDaganzo B hc ⟨B.rushDuration_pos.le, le_rfl⟩).trans hgd
  · push Not at hgt
    by_cases hlt : τ < B.costDiff - B.maxWaitNoOutside
    · rw [staticSystemCost_of_lt_allCar B hlt]
      exact minSystemCost_le_mixedStaticSystemCost B hc le_rfl
        (by linarith [B.maxWaitNoOutside_pos])
    · push Not at hlt
      rw [staticSystemCost_of_mem B hlt hgt]
      exact minSystemCost_le_mixedStaticSystemCost B hc hlt hgt

/-! ### System Cost Comparison Bounds (`thm:sc-comp-static-v-dynamic`) -/

/-- When `0 ≤ z_C` and `0 ≤ z_T - z_C ≤ T_C`, the mixed-regime cap
`z_C Λ (μ / λ) + z_T (1 - μ / λ) Λ` is at most `2 SC*`. -/
lemma cap_le_two_minSystemCost (B : Bottleneck) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_nn : 0 ≤ B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) :
    B.carCost * B.totalDemand * B.capacityRatio +
      B.transitCost * (1 - B.capacityRatio) * B.totalDemand ≤ 2 * minSystemCost B := by
  have hcap_rew :
      B.carCost * B.totalDemand * B.capacityRatio +
        B.transitCost * (1 - B.capacityRatio) * B.totalDemand =
      B.carCost * B.totalDemand + (1 - B.capacityRatio) * B.totalDemand * B.costDiff := by
    rw [Bottleneck.costDiff_def]; ring
  rw [hcap_rew, minSystemCost_def]
  split_ifs with h1 h2
  · have heq := le_antisymm h1 hdiff_nn
    have htr : B.transitCost = B.carCost := by rw [Bottleneck.costDiff_def] at heq; linarith
    rw [heq, htr]; linarith [mul_nonneg hcar B.hDemand_pos.le]
  · push Not at h1
    have hgap :
        2 * (B.carCost * B.totalDemand + (1 - B.capacityRatio) * B.totalDemand * B.costDiff -
            (1 - B.capacityRatio) * (B.capacity / (2 * B.schedCoeff)) * B.costDiff ^ 2) -
          (B.carCost * B.totalDemand + (1 - B.capacityRatio) * B.totalDemand * B.costDiff) =
        B.carCost * B.totalDemand +
          (1 - B.capacityRatio) * B.totalDemand * B.costDiff *
            (1 - B.costDiff / B.maxWaitNoOutside) := by
      rw [B.maxWaitNoOutside_eq_mul_schedCoeff]
      have hμ := B.hCapacity_pos.ne'; have hs := B.schedCoeff_pos.ne'; have hD := B.hDemand_pos.ne'
      field_simp; ring
    have hnn := add_nonneg (mul_nonneg hcar B.hDemand_pos.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (B.one_sub_capacityRatio_pos hc).le B.hDemand_pos.le)
        h1.le) (sub_nonneg.mpr ((div_le_one B.maxWaitNoOutside_pos).mpr h2.le)))
    linarith
  · have heq := le_antisymm hdiff_le (not_lt.mp h2)
    have hrew : (B.schedCoeff / 2) * B.totalDemand ^ 2 *
        (1 / B.capacity - 1 / B.arrivalRate) =
        (1 - B.capacityRatio) * B.totalDemand * B.maxWaitNoOutside / 2 := by
      rw [B.maxWaitNoOutside_eq_mul_schedCoeff, Bottleneck.capacityRatio_def]
      have hμ := B.hCapacity_pos.ne'; have hlam := B.arrivalRate_pos.ne'; field_simp
    rw [heq, hrew]; linarith [mul_nonneg hcar B.hDemand_pos.le]

/-- **Theorem `thm:sc-comp-static-v-dynamic` (Dynamic Bound):** When `μ < λ`, `0 ≤ z_C`, and
`0 ≤ z_T - z_C ≤ T_C`, the dynamic revenue-optimal policy incurs at most `2 SC*`. -/
theorem dynamic_systemCost_le_two_opt (B : Bottleneck) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_nn : 0 ≤ B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) :
    (optDynamicEq B hc hdiff_nn).systemCost ≤ 2 * minSystemCost B :=
  (optDynamicEq_systemCost_le_cap B hc hdiff_nn).trans
    (cap_le_two_minSystemCost B hc hcar hdiff_nn hdiff_le)

/-- **Theorem `thm:sc-comp-static-v-dynamic` (Static Bound):** When `μ < λ`, `0 ≤ z_C`, and
`0 ≤ z_T - z_C ≤ T_C`, the static revenue-optimal policy incurs at most `2 SC*`. -/
theorem static_systemCost_le_two_opt (B : Bottleneck) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_nn : 0 ≤ B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) :
    staticSystemCost B (optStaticToll B) ≤ 2 * minSystemCost B :=
  (staticSystemCost_opt_le_cap B hc).trans
    (cap_le_two_minSystemCost B hc hcar hdiff_nn hdiff_le)

/-- **Theorem `thm:sc-comp-static-v-dynamic` (Combined System Cost Comparison):** Both dynamic
and static revenue-optimal tolling policies incur at most twice `SC*`. -/
theorem systemCost_comp_static_vs_dynamic (B : Bottleneck) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_nn : 0 ≤ B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) :
    (optDynamicEq B hc hdiff_nn).systemCost ≤ 2 * minSystemCost B ∧
      staticSystemCost B (optStaticToll B) ≤ 2 * minSystemCost B :=
  ⟨dynamic_systemCost_le_two_opt B hc hcar hdiff_nn hdiff_le,
    static_systemCost_le_two_opt B hc hcar hdiff_nn hdiff_le⟩

theorem dynamic_systemCost_ratio_le_two (B : Bottleneck) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_nn : 0 ≤ B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) (hmin : 0 < minSystemCost B) :
    (optDynamicEq B hc hdiff_nn).systemCost / minSystemCost B ≤ 2 :=
  (div_le_iff₀ hmin).mpr (dynamic_systemCost_le_two_opt B hc hcar hdiff_nn hdiff_le)

theorem static_systemCost_ratio_le_two (B : Bottleneck) (hc : B.IsCongested)
    (hcar : 0 ≤ B.carCost) (hdiff_nn : 0 ≤ B.costDiff)
    (hdiff_le : B.costDiff ≤ B.maxWaitNoOutside) (hmin : 0 < minSystemCost B) :
    staticSystemCost B (optStaticToll B) / minSystemCost B ≤ 2 :=
  (div_le_iff₀ hmin).mpr (static_systemCost_le_two_opt B hc hcar hdiff_nn hdiff_le)

/-! ### Unbounded System Cost Ratios (`prop:unbounded-sc-ratios`) -/

/-- **Proposition `prop:unbounded-sc-ratios` (Exact Identity):** When `μ < λ`, `z_C = 0`,
and `z_T > (Λ e L / ((e + L)(λ - μ))) ((2 λ - μ) / μ)` (which implies `T_C < z_T - z_C`),
the static revenue-optimal system cost equals `(1 + 1 / (1 - μ / λ)) SC*`
(`arxiv_oct2026.tex:1140-1143`). -/
theorem unbounded_sc_ratio_identity (B : Bottleneck) (hc : B.IsCongested)
    (hcar : B.carCost = 0)
    (hzT : B.totalDemand * B.schedCoeff / (B.arrivalRate - B.capacity) *
      ((2 * B.arrivalRate - B.capacity) / B.capacity) < B.transitCost) :
    staticSystemCost B (optStaticToll B) =
        (1 + 1 / (1 - B.capacityRatio)) * minSystemCost B ∧
      staticSystemCost B (optStaticToll B) / minSystemCost B =
        1 + 1 / (1 - B.capacityRatio) := by
  obtain ⟨hD, hμ, hlam, _, _, _⟩ := syscost_ne_zero B
  have hs := B.schedCoeff_pos.ne'
  have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
  have h1r : 1 - B.capacityRatio ≠ 0 := (B.one_sub_capacityRatio_pos hc).ne'
  have hup_lt : B.staticUpperThreshold < B.costDiff := by
    have hup_eq : B.staticUpperThreshold =
        B.totalDemand * B.schedCoeff / (B.arrivalRate - B.capacity) *
          ((2 * B.arrivalRate - B.capacity) / B.capacity) := by
      rw [B.staticUpperThreshold_def]; field_simp; ring
    rw [hup_eq, Bottleneck.costDiff_def, hcar, sub_zero]; exact hzT
  have hdiff_gt : B.maxWaitNoOutside < B.costDiff := by
    have := B.staticUpperThreshold_eq hc
    have := B.staticLowerThreshold_pos hc
    linarith [B.maxWaitNoOutside_pos]
  have hmin_pos := minSystemCost_pos B hc (by rw [hcar])
    (B.maxWaitNoOutside_pos.le.trans hdiff_gt.le) (Or.inr (B.maxWaitNoOutside_pos.trans hdiff_gt))
  have hid : staticSystemCost B (optStaticToll B) =
      (1 + 1 / (1 - B.capacityRatio)) * minSystemCost B := by
    rw [staticSystemCost_opt_regime_three B hc hup_lt, minSystemCost_of_ge_maxWait B hdiff_gt.le,
      hcar, Bottleneck.capacityRatio_def]; field_simp; ring
  exact ⟨hid, by rw [hid, mul_div_cancel_right₀ _ hmin_pos.ne']⟩

/-- Divergence `1 + 1 / (1 - r) → +∞` as `r → 1⁻`. -/
theorem tendsto_unbounded_sc_ratio :
    Filter.Tendsto (fun r : ℝ ↦ 1 + 1 / (1 - r)) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hsub : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr⟩
    have h0 : (1 : ℝ) - 1 = 0 := sub_self 1
    rw [← h0]
    exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hadd := Filter.tendsto_atTop_add_const_left (nhdsWithin (1 : ℝ) (Set.Iio 1)) 1
    hsub.inv_tendsto_nhdsGT_zero
  exact hadd.congr (fun r ↦ by simp [one_div])

/-- **Proposition `prop:unbounded-sc-ratios` (Asymptotic Divergence):** For fixed
`(Λ, t₁, t₂, e, L)` and any transit cost `z_T(μ)` satisfying the Regime (iii) threshold condition
near `μ → λ⁻`, the system cost ratio `SC(τ_s^*) / SC^*` diverges to `+∞` as `μ → λ⁻`. -/
theorem tendsto_bottleneck_sc_ratio_atTop
    {Λ t₁ t₂ e L : ℝ} (hΛ : 0 < Λ) (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (zT : ℝ → ℝ)
    (hzT : ∀ᶠ μ in nhdsWithin (Λ / (t₂ - t₁)) (Set.Iio (Λ / (t₂ - t₁))),
      Λ * (e * L / (e + L)) / (Λ / (t₂ - t₁) - μ) *
        ((2 * (Λ / (t₂ - t₁)) - μ) / μ) < zT μ) :
    Filter.Tendsto
      (fun μ : ℝ ↦
        if hμ : 0 < μ then
          let B : Bottleneck := {
            t₁ := t₁, t₂ := t₂, totalDemand := Λ, capacity := μ,
            earlyPenalty := e, latePenalty := L, carCost := 0, transitCost := zT μ,
            ht_lt := ht, hDemand_pos := hΛ, hCapacity_pos := hμ,
            hEarly_pos := he, hEarly_lt_one := he1, hLate_pos := hL }
          staticSystemCost B (optStaticToll B) / minSystemCost B
        else 0)
      (nhdsWithin (Λ / (t₂ - t₁)) (Set.Iio (Λ / (t₂ - t₁)))) Filter.atTop := by
  set lam : ℝ := Λ / (t₂ - t₁)
  have hlam : 0 < lam := div_pos hΛ (sub_pos.mpr ht)
  have hdiv : Filter.Tendsto (fun μ : ℝ ↦ μ / lam) (nhdsWithin lam (Set.Iio lam))
      (nhdsWithin 1 (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with μ hμ; exact (div_lt_one hlam).mpr hμ⟩
    have h1 : lam / lam = 1 := div_self hlam.ne'
    rw [← h1]
    exact (continuous_id.div_const lam).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_unbounded_sc_ratio.comp hdiv).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlam), self_mem_nhdsWithin, hzT] with
    μ hμ hlt hthresh
  let B : Bottleneck := {
    t₁ := t₁, t₂ := t₂, totalDemand := Λ, capacity := μ,
    earlyPenalty := e, latePenalty := L, carCost := 0, transitCost := zT μ,
    ht_lt := ht, hDemand_pos := hΛ, hCapacity_pos := hμ,
    hEarly_pos := he, hEarly_lt_one := he1, hLate_pos := hL }
  have hlam_B : B.arrivalRate = lam := by rw [Bottleneck.arrivalRate_def]
  have hc : B.IsCongested := by rw [Bottleneck.isCongested_iff, hlam_B]; exact hlt
  have hzT_B : B.totalDemand * B.schedCoeff / (B.arrivalRate - B.capacity) *
      ((2 * B.arrivalRate - B.capacity) / B.capacity) < B.transitCost := by
    rw [Bottleneck.schedCoeff_def, hlam_B]; exact hthresh
  change 1 + 1 / (1 - μ / lam) =
    if hμ' : 0 < μ then
      let B' : Bottleneck := {
        t₁ := t₁, t₂ := t₂, totalDemand := Λ, capacity := μ,
        earlyPenalty := e, latePenalty := L, carCost := 0, transitCost := zT μ,
        ht_lt := ht, hDemand_pos := hΛ, hCapacity_pos := hμ',
        hEarly_pos := he, hEarly_lt_one := he1, hLate_pos := hL }
      staticSystemCost B' (optStaticToll B') / minSystemCost B'
    else 0
  have hμ_pos : 0 < μ := hμ
  rw [dite_eq_left_of_eq_true (eq_true hμ_pos)]
  symm
  rw [(unbounded_sc_ratio_identity B hc rfl hzT_B).2, Bottleneck.capacityRatio_def, hlam_B]

theorem tendsto_bottleneck_sc_ratio_atTop_explicit
    {Λ t₁ t₂ e L : ℝ} (hΛ : 0 < Λ) (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L) :
    let zT : ℝ → ℝ := fun μ ↦
      2 * (Λ * (e * L / (e + L)) / (Λ / (t₂ - t₁) - μ) * ((2 * (Λ / (t₂ - t₁)) - μ) / μ))
    Filter.Tendsto
      (fun μ : ℝ ↦
        if hμ : 0 < μ then
          let B : Bottleneck := {
            t₁ := t₁, t₂ := t₂, totalDemand := Λ, capacity := μ,
            earlyPenalty := e, latePenalty := L, carCost := 0, transitCost := zT μ,
            ht_lt := ht, hDemand_pos := hΛ, hCapacity_pos := hμ,
            hEarly_pos := he, hEarly_lt_one := he1, hLate_pos := hL }
          staticSystemCost B (optStaticToll B) / minSystemCost B
        else 0)
      (nhdsWithin (Λ / (t₂ - t₁)) (Set.Iio (Λ / (t₂ - t₁)))) Filter.atTop := by
  intro zT
  set lam : ℝ := Λ / (t₂ - t₁)
  have hlam : 0 < lam := div_pos hΛ (sub_pos.mpr ht)
  refine tendsto_bottleneck_sc_ratio_atTop hΛ ht he he1 hL zT ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlam), self_mem_nhdsWithin] with μ hμ hlt
  have hlt' : μ < lam := hlt
  have h2lam : 0 < 2 * lam - μ := by linarith
  have hnum := mul_pos (div_pos (mul_pos hΛ (div_pos (mul_pos he hL) (add_pos he hL)))
    (sub_pos.mpr hlt')) (div_pos h2lam hμ)
  dsimp only [zT]; linarith

/-- If `z_T > 0` is held constant as `μ → λ⁻`, the static threshold eventually exceeds `z_T`,
placing the system in Regime (i) (`τ_s^* = z_T`). -/
theorem fixed_zT_regime_one_near_capacity
    {Λ t₁ t₂ zT e L : ℝ} (hΛ : 0 < Λ) (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (hzT : 0 < zT) :
    ∀ᶠ μ in nhdsWithin (Λ / (t₂ - t₁)) (Set.Iio (Λ / (t₂ - t₁))),
      ∃ hμ : 0 < μ,
        let B : Bottleneck := {
          t₁ := t₁, t₂ := t₂, totalDemand := Λ, capacity := μ,
          earlyPenalty := e, latePenalty := L, carCost := 0, transitCost := zT,
          ht_lt := ht, hDemand_pos := hΛ, hCapacity_pos := hμ,
          hEarly_pos := he, hEarly_lt_one := he1, hLate_pos := hL }
        B.costDiff < B.staticLowerThreshold ∧
          staticSystemCost B (optStaticToll B) = zT * (1 - μ / (Λ / (t₂ - t₁))) * Λ := by
  set lam : ℝ := Λ / (t₂ - t₁)
  have hlam : 0 < lam := div_pos hΛ (sub_pos.mpr ht)
  have hlt_lam : lam - Λ * e * L / (zT * (e + L)) < lam := by
    linarith [div_pos (mul_pos (mul_pos hΛ he) hL) (mul_pos hzT (add_pos he hL))]
  have hclose_ev : ∀ᶠ μ in nhdsWithin lam (Set.Iio lam),
      lam - Λ * e * L / (zT * (e + L)) < μ :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hlt_lam)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlam), self_mem_nhdsWithin, hclose_ev] with
    μ hμ hlt hclose
  have hlt' : μ < lam := hlt
  let B : Bottleneck := {
    t₁ := t₁, t₂ := t₂, totalDemand := Λ, capacity := μ,
    earlyPenalty := e, latePenalty := L, carCost := 0, transitCost := zT,
    ht_lt := ht, hDemand_pos := hΛ, hCapacity_pos := hμ,
    hEarly_pos := he, hEarly_lt_one := he1, hLate_pos := hL }
  have hlt_thr : B.costDiff < B.staticLowerThreshold := by
    rw [Bottleneck.costDiff_def, Bottleneck.staticLowerThreshold_def, Bottleneck.arrivalRate_def]
    dsimp only [B]; rw [sub_zero]
    have hmul : zT * ((lam - μ) * (e + L)) < Λ * e * L := by
      have h2 := mul_lt_mul_of_pos_right (by linarith : lam - μ < Λ * e * L / (zT * (e + L)))
        (mul_pos hzT (add_pos he hL))
      rw [div_mul_cancel₀ _ (mul_pos hzT (add_pos he hL)).ne'] at h2; linarith
    exact (lt_div_iff₀ (mul_pos (sub_pos.mpr hlt') (add_pos he hL))).mpr hmul
  refine ⟨hμ, hlt_thr, ?_⟩
  rw [staticSystemCost_opt_regime_one B hlt_thr.le, Bottleneck.capacityRatio_def,
    Bottleneck.arrivalRate_def]; dsimp only [B]; ring

private lemma bayBridgeInstance_totalDemand : bayBridgeInstance.totalDemand = 70000 := rfl
private lemma bayBridgeInstance_capacity : bayBridgeInstance.capacity = 9600 := rfl
private lemma bayBridgeInstance_earlyPenalty : bayBridgeInstance.earlyPenalty = 61 / 100 := rfl
private lemma bayBridgeInstance_latePenalty : bayBridgeInstance.latePenalty = 24 / 10 := rfl
private lemma bayBridgeInstance_carCost : bayBridgeInstance.carCost = 1714 / 1000 := rfl
private lemma bayBridgeInstance_transitCost : bayBridgeInstance.transitCost = 2345 / 1000 := rfl

/-- Non-vacuity witness for Theorem `thm:sc-comp-static-v-dynamic`: the calibrated SF–Oakland
Bay Bridge instance satisfies all joint hypotheses of `systemCost_comp_static_vs_dynamic` and
`0 < minSystemCost bayBridgeInstance`. -/
theorem bayBridge_systemCost_comp_witness :
    bayBridgeInstance.IsCongested ∧
      0 ≤ bayBridgeInstance.carCost ∧
      0 ≤ bayBridgeInstance.costDiff ∧
      bayBridgeInstance.costDiff ≤ bayBridgeInstance.maxWaitNoOutside ∧
      0 < minSystemCost bayBridgeInstance := by
  have hc : bayBridgeInstance.IsCongested := bayBridgeInstance_congested
  have hcar : 0 ≤ bayBridgeInstance.carCost := by
    rw [bayBridgeInstance_carCost]; norm_num
  have hdiff : 0 ≤ bayBridgeInstance.costDiff := by
    rw [Bottleneck.costDiff_def, bayBridgeInstance_transitCost, bayBridgeInstance_carCost]
    norm_num
  have hmax : bayBridgeInstance.costDiff ≤ bayBridgeInstance.maxWaitNoOutside := by
    rw [Bottleneck.costDiff_def, Bottleneck.maxWaitNoOutside_def, bayBridgeInstance_transitCost,
      bayBridgeInstance_carCost, bayBridgeInstance_totalDemand, bayBridgeInstance_capacity,
      bayBridgeInstance_earlyPenalty, bayBridgeInstance_latePenalty]
    norm_num
  have hpos : 0 < bayBridgeInstance.carCost ∨ 0 < bayBridgeInstance.costDiff :=
    Or.inl (by rw [bayBridgeInstance_carCost]; norm_num)
  exact ⟨hc, hcar, hdiff, hmax, minSystemCost_pos bayBridgeInstance hc hcar hdiff hpos⟩

end Papers.arxiv_2602_21495

end
