module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Logan, Ning Qi, Bolun Xu,
   "Nonparametric Kernel Regression for Coordinated Energy Storage Peak Shaving with Stacked
   Services", arXiv:2602.16586, https://arxiv.org/abs/2602.16586. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16586.Formulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Time Peak Shaving and Stacked Services Control (Algorithm 1)

This module formalizes the two-stage real-time controller (Algorithm 1) and the operational
evaluation metrics (total cost savings and annual battery cycles) from Sections III-B and III-C of
Emily Logan, Ning Qi, and Bolun Xu, *Nonparametric Kernel Regression for Coordinated Energy
Storage Peak Shaving with Stacked Services* (`arXiv:2602.16586`, IEEE PES GM 2026).

## Main declarations

- `RealTimeDecision`: output tuple `(stage1Discharge, stage1Charge, stage1SoC, charge, discharge,
  nextSoC, nextPeak, netDemand)` produced by one step of Algorithm 1.
- `realTimeStep`: exact two-stage peak shaving and stacked arbitrage control step
  (`alg:rt_control`).
- `realTimeStep_power_bounds`: non-negativity and upper power limits `0 ≤ d_t, q_t ≤ P̄`.
- `realTimeStep_soc_bounds`: physical state-of-charge invariance `0 ≤ e_{t+1} ≤ Ē`.
- `realTimeStep_soc_reserve_bound`: Stage 2 arbitrage preserves the Stage 1 SoC reserve
  `e_{t+1,PS} ≤ e_{t+1}`.
- `realTimeStep_peak_non_creation`: peak target monotonicity `p_{t-1} ≤ p_{t+1}` and net demand
  containment `D^{net}_t ≤ p_{t+1}`.
- `realTimeStep_nextPeak_eq_max_netDemand`: fixed-point consistency `max p_t D^{net}_t = p_{t+1}`
  between Stage 1 peak update and Stage 2 net demand.
- `realTimeStep_exclusive_of_ps_pos`: non-simultaneous charging/discharging and dominance over
  Stage 1 dispatch whenever Stage 1 peak shaving is active.
- `noStorageBaselineCost`, `totalCostSavings`, `batteryCycles`: Section III-C evaluation metrics
  for total electricity cost reduction and battery utilization cycles.

## Source correspondence

From `PS.tex` (`arXiv:2602.16586`):

- `\label{alg:rt_control}` (`PS.tex:398–437`): `RealTimeDecision`, `realTimeStep`,
  `realTimeStep_power_bounds`, `realTimeStep_soc_bounds`, `realTimeStep_soc_reserve_bound`,
  `realTimeStep_peak_non_creation`, `realTimeStep_nextPeak_eq_max_netDemand`,
  `realTimeStep_exclusive_of_ps_pos`.
- Section III-C (`PS.tex:519–528`): `noStorageBaselineCost`, `totalCostSavings`,
  `batteryCycles`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16586

open Finset BigOperators

/-- Output of one step of Algorithm 1, recording both intermediate
Stage 1 peak-shaving quantities (`stage1Discharge`, `stage1Charge`, `stage1SoC`) and final
Stage 2 stacked-service quantities (`charge`, `discharge`, `nextSoC`, `nextPeak`, `netDemand`). -/
@[ext]
structure RealTimeDecision where
  /-- Stage 1 peak-shaving discharge $d_{t,\mathrm{PS}}$. -/
  stage1Discharge : ℝ
  /-- Stage 1 peak-shaving charge $q_{t,\mathrm{PS}}$. -/
  stage1Charge : ℝ
  /-- Stage 1 updated state of charge $e_{t+1,\mathrm{PS}}$. -/
  stage1SoC : ℝ
  /-- Final combined charge energy $q_t$. -/
  charge : ℝ
  /-- Final combined discharge energy $d_t$. -/
  discharge : ℝ
  /-- Updated state of charge $e_{t+1}$. -/
  nextSoC : ℝ
  /-- Updated peak demand target $p_{t+1}$. -/
  nextPeak : ℝ
  /-- Resulting net demand $D^{\mathrm{net}}_t = D_t - d_t + q_t$. -/
  netDemand : ℝ

/-- Execute one timestep of Algorithm 1 (`Real-Time Peak Shaving and Stacked Services Control`):
Stage 1 updates $p_t = \max\{p_{t-1}, p^{\mathrm{pred}}_{t+1}\}$, computes peak-shaving dispatch
$(d_{t,\mathrm{PS}}, q_{t,\mathrm{PS}})$ and intermediate SoC $e_{t+1,\mathrm{PS}}$; Stage 2
allocates remaining capacity up to $(q_{t,\max}, d_{t,\max})$ to arbitrage $(q_{t,\mathrm{arb}},
d_{t,\mathrm{arb}})$ without creating a new peak or violating $e_{t+1,\mathrm{PS}}$. -/
noncomputable def realTimeStep (bat : BatteryStorage)
    (demand soc socTarget prevPeak predPeak qArb dArb : ℝ) : RealTimeDecision :=
  let Δe := socTarget - soc
  let p_t := max prevPeak predPeak
  let dPS :=
    if demand > p_t then
      min (max (-Δe * bat.efficiency) (demand - p_t))
        (min bat.maxPower (soc * bat.efficiency))
    else 0
  let qPS :=
    if demand > p_t then 0
    else if soc < socTarget ∧ demand < p_t then
      min (Δe / bat.efficiency)
        (min (p_t - demand) (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)))
    else 0
  let ePS := soc - dPS / bat.efficiency + qPS * bat.efficiency
  let pNext := max p_t (demand - dPS + qPS)
  let qMax := min (pNext - demand) (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))
  let dMax := min ((soc - ePS) * bat.efficiency) bat.maxPower
  let q :=
    if qPS > 0 then min (qArb + qPS) qMax
    else if dPS > 0 then 0
    else min qArb qMax
  let d :=
    if qPS > 0 then 0
    else if dPS > 0 then min (dArb + dPS) dMax
    else min dArb dMax
  let eNext := soc - d / bat.efficiency + q * bat.efficiency
  let dNet := demand - d + q
  { stage1Discharge := dPS
    stage1Charge := qPS
    stage1SoC := ePS
    charge := q
    discharge := d
    nextSoC := eNext
    nextPeak := pNext
    netDemand := dNet }

section Invariants

variable {bat : BatteryStorage} {demand soc socTarget prevPeak predPeak qArb dArb : ℝ}

private lemma dPS_bounds (bat : BatteryStorage) (demand soc socTarget p_t : ℝ)
    (hP : 0 ≤ bat.maxPower) (hE₀ : 0 ≤ soc) (hη : 0 ≤ bat.efficiency) (hgt : p_t ≤ demand) :
    let dPS := min (max (-(socTarget - soc) * bat.efficiency) (demand - p_t))
      (min bat.maxPower (soc * bat.efficiency))
    0 ≤ dPS ∧ dPS ≤ bat.maxPower ∧ dPS ≤ soc * bat.efficiency :=
  ⟨le_min (le_max_of_le_right (sub_nonneg.mpr hgt)) (le_min hP (mul_nonneg hE₀ hη)),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

private lemma qPS_bounds (bat : BatteryStorage) (demand soc socTarget p_t : ℝ)
    (hP : 0 ≤ bat.maxPower) (hE₁ : soc ≤ bat.maxSoC) (hη : 0 < bat.efficiency)
    (hsoc : soc ≤ socTarget) (hd : demand ≤ p_t) :
    let qPS := min ((socTarget - soc) / bat.efficiency)
      (min (p_t - demand) (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)))
    0 ≤ qPS ∧ qPS ≤ bat.maxPower ∧ qPS ≤ p_t - demand ∧
      qPS ≤ (bat.maxSoC - soc) / bat.efficiency :=
  ⟨le_min (div_nonneg (sub_nonneg.mpr hsoc) hη.le)
      (le_min (sub_nonneg.mpr hd) (le_min hP (div_nonneg (sub_nonneg.mpr hE₁) hη.le))),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- Power bounds $0 \le d_t, q_t \le \overline{P}$ for Algorithm 1. -/
theorem realTimeStep_power_bounds
    (hP : 0 ≤ bat.maxPower) (hE₀ : 0 ≤ soc) (hE₁ : soc ≤ bat.maxSoC)
    (hη : 0 < bat.efficiency) (hqArb : 0 ≤ qArb) (hdArb : 0 ≤ dArb) :
    let out := realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb
    0 ≤ out.discharge ∧ out.discharge ≤ bat.maxPower ∧
      0 ≤ out.charge ∧ out.charge ≤ bat.maxPower := by
  dsimp only [realTimeStep]
  set p_t := max prevPeak predPeak
  by_cases hgt : demand > p_t
  · obtain ⟨hdPS_nonneg, hdPS_le_P, _⟩ :=
      dPS_bounds bat demand soc socTarget p_t hP hE₀ hη.le hgt.le
    set dPS := min (max (-(socTarget - soc) * bat.efficiency) (demand - p_t))
      (min bat.maxPower (soc * bat.efficiency))
    have hePS : soc - (soc - dPS / bat.efficiency + 0 * bat.efficiency) = dPS / bat.efficiency := by
      ring
    have hdMax : min ((soc - (soc - dPS / bat.efficiency + 0 * bat.efficiency)) * bat.efficiency)
        bat.maxPower = dPS := by
      rw [hePS, div_mul_cancel₀ dPS hη.ne']
      exact min_eq_left hdPS_le_P
    simp only [hgt, ↓reduceIte, lt_self_iff_false]
    by_cases hdPS_pos : dPS > 0
    · simp only [hdPS_pos, ↓reduceIte, hdMax]
      refine ⟨le_min (by linarith) hdPS_nonneg, (min_le_right _ _).trans hdPS_le_P, le_rfl, hP⟩
    · simp only [hdPS_pos, ↓reduceIte, hdMax]
      have hdPS_zero : dPS = 0 := le_antisymm (not_lt.mp hdPS_pos) hdPS_nonneg
      rw [hdPS_zero, min_eq_right hdArb]
      have hqMax_nonneg : 0 ≤ min (max p_t (demand - 0 + 0) - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)) := by
        refine le_min ?_ (le_min hP (div_nonneg (sub_nonneg.mpr hE₁) hη.le))
        have : demand - 0 + 0 ≤ max p_t (demand - 0 + 0) := le_max_right _ _
        linarith
      refine ⟨le_rfl, hP, le_min hqArb hqMax_nonneg,
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  · have hle : demand ≤ p_t := not_lt.mp hgt
    simp only [hgt, ↓reduceIte]
    by_cases hch : soc < socTarget ∧ demand < p_t
    · obtain ⟨hqPS_nonneg, _, hqPS_le_p, _⟩ :=
        qPS_bounds bat demand soc socTarget p_t hP hE₁ hη hch.1.le hch.2.le
      set qPS := min ((socTarget - soc) / bat.efficiency)
        (min (p_t - demand) (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)))
      have hpNext : max p_t (demand - 0 + qPS) = p_t :=
        max_eq_left (by linarith)
      have hqPS_le_qMax : qPS ≤ min (max p_t (demand - 0 + qPS) - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)) := by
        rw [hpNext]
        exact min_le_right _ _
      simp only [hch, and_self, ↓reduceIte]
      by_cases hqPS_pos : qPS > 0
      · simp only [hqPS_pos, ↓reduceIte]
        refine ⟨le_rfl, hP, le_min (by linarith) (hqPS_nonneg.trans hqPS_le_qMax),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))⟩
      · simp only [hqPS_pos, ↓reduceIte, lt_self_iff_false]
        have hqPS_zero : qPS = 0 := le_antisymm (not_lt.mp hqPS_pos) hqPS_nonneg
        have hdMax :
            min ((soc - (soc - 0 / bat.efficiency + qPS * bat.efficiency)) * bat.efficiency)
              bat.maxPower = 0 := by
          rw [hqPS_zero]
          simp only [zero_div, sub_zero, zero_mul, add_zero, sub_self]
          exact min_eq_left hP
        rw [hdMax, min_eq_right hdArb]
        refine ⟨le_rfl, hP, le_min hqArb (hqPS_zero ▸ hqPS_le_qMax),
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    · simp only [hch, ↓reduceIte, lt_self_iff_false]
      have hdMax : min ((soc - (soc - 0 / bat.efficiency + 0 * bat.efficiency)) * bat.efficiency)
          bat.maxPower = 0 := by
        simp only [zero_div, sub_zero, zero_mul, add_zero, sub_self]
        exact min_eq_left hP
      rw [hdMax, min_eq_right hdArb]
      have hqMax_nonneg : 0 ≤ min (max p_t (demand - 0 + 0) - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)) := by
        refine le_min ?_ (le_min hP (div_nonneg (sub_nonneg.mpr hE₁) hη.le))
        have : demand - 0 + 0 ≤ max p_t (demand - 0 + 0) := le_max_right _ _
        linarith
      refine ⟨le_rfl, hP, le_min hqArb hqMax_nonneg,
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))⟩

/-- Stage 2 arbitrage never violates the Stage 1 state-of-charge reserve $e_{t+1,\mathrm{PS}}$,
and the updated SoC always remains in $[0, \overline{E}]$. -/
theorem realTimeStep_soc_bounds_and_reserve
    (hP : 0 ≤ bat.maxPower) (hE₀ : 0 ≤ soc) (hE₁ : soc ≤ bat.maxSoC)
    (hη : 0 < bat.efficiency) (hqArb : 0 ≤ qArb) (hdArb : 0 ≤ dArb) :
    let out := realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb
    0 ≤ out.stage1SoC ∧ out.stage1SoC ≤ bat.maxSoC ∧
      out.stage1SoC ≤ out.nextSoC ∧ 0 ≤ out.nextSoC ∧ out.nextSoC ≤ bat.maxSoC := by
  dsimp only [realTimeStep]
  set p_t := max prevPeak predPeak
  by_cases hgt : demand > p_t
  · simp only [hgt, ↓reduceIte, lt_self_iff_false, zero_mul, add_zero]
    obtain ⟨hdPS_nonneg, hdPS_le_P, hdPS_le_soc⟩ :=
      dPS_bounds bat demand soc socTarget p_t hP hE₀ hη.le hgt.le
    set dPS := min (max (-(socTarget - soc) * bat.efficiency) (demand - p_t))
      (min bat.maxPower (soc * bat.efficiency))
    have hePS_lo : 0 ≤ soc - dPS / bat.efficiency := by
      have : dPS / bat.efficiency ≤ soc := (div_le_iff₀ hη).mpr hdPS_le_soc
      linarith
    have hePS_hi : soc - dPS / bat.efficiency ≤ bat.maxSoC := by
      have : 0 ≤ dPS / bat.efficiency := div_nonneg hdPS_nonneg hη.le
      linarith
    have hdMax : min ((soc - (soc - dPS / bat.efficiency)) * bat.efficiency)
        bat.maxPower = dPS := by
      have hePS : soc - (soc - dPS / bat.efficiency) = dPS / bat.efficiency := by ring
      rw [hePS, div_mul_cancel₀ dPS hη.ne']
      exact min_eq_left hdPS_le_P
    by_cases hdPS_pos : dPS > 0
    · simp only [hdPS_pos, ↓reduceIte, hdMax]
      have hd_eq : min (dArb + dPS) dPS = dPS := min_eq_right (by linarith)
      rw [hd_eq]
      simp only [zero_mul, add_zero]
      exact ⟨hePS_lo, hePS_hi, le_rfl, hePS_lo, hePS_hi⟩
    · simp only [hdPS_pos, ↓reduceIte, hdMax]
      have hdPS_zero : dPS = 0 := le_antisymm (not_lt.mp hdPS_pos) hdPS_nonneg
      rw [hdPS_zero, min_eq_right hdArb]
      simp only [zero_div, sub_zero]
      have hqMax_nonneg : 0 ≤ min (max p_t demand - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)) :=
        le_min (sub_nonneg.mpr (le_max_right _ _))
          (le_min hP (div_nonneg (sub_nonneg.mpr hE₁) hη.le))
      have hq_nonneg : 0 ≤ min qArb (min (max p_t demand - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) := le_min hqArb hqMax_nonneg
      have hq_le_E : min qArb (min (max p_t demand - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) ≤
            (bat.maxSoC - soc) / bat.efficiency :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hqη_le : min qArb (min (max p_t demand - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) * bat.efficiency ≤
            bat.maxSoC - soc := (le_div_iff₀ hη).mp hq_le_E
      refine ⟨hE₀, hE₁, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · linarith
  · have hle : demand ≤ p_t := not_lt.mp hgt
    simp only [hgt, ↓reduceIte, zero_div, sub_zero, add_zero]
    by_cases hch : soc < socTarget ∧ demand < p_t
    · simp only [hch, and_self, ↓reduceIte]
      obtain ⟨hqPS_nonneg, _, hqPS_le_p, hqPS_le_E⟩ :=
        qPS_bounds bat demand soc socTarget p_t hP hE₁ hη hch.1.le hch.2.le
      set qPS := min ((socTarget - soc) / bat.efficiency)
        (min (p_t - demand) (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)))
      have hePS_lo : 0 ≤ soc + qPS * bat.efficiency := by nlinarith
      have hePS_hi : soc + qPS * bat.efficiency ≤ bat.maxSoC := by
        have h1 : qPS * bat.efficiency ≤ bat.maxSoC - soc := (le_div_iff₀ hη).mp hqPS_le_E
        linarith
      have hpNext : max p_t (demand + qPS) = p_t := max_eq_left (by linarith)
      have hqPS_le_qMax : qPS ≤ min (max p_t (demand + qPS) - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)) := by
        rw [hpNext]
        exact min_le_right _ _
      by_cases hqPS_pos : qPS > 0
      · simp only [hqPS_pos, ↓reduceIte, zero_div, sub_zero]
        have hqPS_le_q : qPS ≤ min (qArb + qPS)
            (min (max p_t (demand + qPS) - demand)
              (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) :=
          le_min (by linarith) hqPS_le_qMax
        have hq_le_E : min (qArb + qPS)
            (min (max p_t (demand + qPS) - demand)
              (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) ≤
                (bat.maxSoC - soc) / bat.efficiency :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hqη_le : min (qArb + qPS)
            (min (max p_t (demand + qPS) - demand)
              (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) * bat.efficiency ≤
                bat.maxSoC - soc := (le_div_iff₀ hη).mp hq_le_E
        refine ⟨hePS_lo, hePS_hi, ?_, ?_, ?_⟩
        · nlinarith
        · nlinarith
        · linarith
      · simp only [hqPS_pos, ↓reduceIte, lt_self_iff_false]
        have hqPS_zero : qPS = 0 := le_antisymm (not_lt.mp hqPS_pos) hqPS_nonneg
        have hdMax :
            min ((soc - (soc + qPS * bat.efficiency)) * bat.efficiency) bat.maxPower = 0 := by
          rw [hqPS_zero]
          simp only [zero_mul, add_zero, sub_self]
          exact min_eq_left hP
        rw [hdMax, min_eq_right hdArb]
        simp only [hqPS_zero, zero_mul, add_zero, zero_div, sub_zero]
        have hq_nonneg : 0 ≤ min qArb (min (max p_t demand - demand)
            (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) :=
          le_min hqArb (by simpa [hqPS_zero] using hqPS_nonneg.trans hqPS_le_qMax)
        have hq_le_E : min qArb (min (max p_t demand - demand)
            (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) ≤
              (bat.maxSoC - soc) / bat.efficiency :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hqη_le : min qArb (min (max p_t demand - demand)
            (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) * bat.efficiency ≤
              bat.maxSoC - soc := (le_div_iff₀ hη).mp hq_le_E
        refine ⟨by simpa [hqPS_zero] using hePS_lo, by simpa [hqPS_zero] using hePS_hi,
          ?_, ?_, ?_⟩
        · nlinarith
        · nlinarith
        · linarith
    · simp only [hch, ↓reduceIte, lt_self_iff_false, zero_mul, add_zero, sub_self,
        min_eq_left hP, min_eq_right hdArb, zero_div, sub_zero]
      have hqMax_nonneg : 0 ≤ min (max p_t demand - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)) :=
        le_min (sub_nonneg.mpr (le_max_right _ _))
          (le_min hP (div_nonneg (sub_nonneg.mpr hE₁) hη.le))
      have hq_nonneg : 0 ≤ min qArb (min (max p_t demand - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) := le_min hqArb hqMax_nonneg
      have hq_le_E : min qArb (min (max p_t demand - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) ≤
            (bat.maxSoC - soc) / bat.efficiency :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hqη_le : min qArb (min (max p_t demand - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) * bat.efficiency ≤
            bat.maxSoC - soc := (le_div_iff₀ hη).mp hq_le_E
      refine ⟨hE₀, hE₁, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · linarith

/-- Peak demand monotonicity $p_{t-1}, p^{\mathrm{pred}}_{t+1} \le p_{t+1}$, net demand
containment $D^{\mathrm{net}}_t \le p_{t+1}$, and fixed-point consistency
$\max\{p_t, D^{\mathrm{net}}_t\} = p_{t+1}$ (verifying line 420 of Algorithm 1). -/
theorem realTimeStep_peak_non_creation
    (hP : 0 ≤ bat.maxPower) (hE₀ : 0 ≤ soc) (hE₁ : soc ≤ bat.maxSoC)
    (hη : 0 < bat.efficiency) (hqArb : 0 ≤ qArb) (hdArb : 0 ≤ dArb) :
    let out := realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb
    prevPeak ≤ out.nextPeak ∧ predPeak ≤ out.nextPeak ∧
      out.netDemand ≤ out.nextPeak ∧
      max (max prevPeak predPeak) out.netDemand = out.nextPeak := by
  have hpbounds := realTimeStep_power_bounds (bat := bat) (demand := demand) (soc := soc)
    (socTarget := socTarget) (prevPeak := prevPeak) (predPeak := predPeak)
    (qArb := qArb) (dArb := dArb) hP hE₀ hE₁ hη hqArb hdArb
  suffices hboth :
      (realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb).netDemand ≤
        (realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb).nextPeak ∧
      (realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb).nextPeak ≤
        max (max prevPeak predPeak)
          (realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb).netDemand by
    have h1 :
        prevPeak ≤
          (realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb).nextPeak := by
      dsimp only [realTimeStep]
      exact (le_max_left prevPeak predPeak).trans (le_max_left _ _)
    have h2 :
        predPeak ≤
          (realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb).nextPeak := by
      dsimp only [realTimeStep]
      exact (le_max_right prevPeak predPeak).trans (le_max_left _ _)
    refine ⟨h1, h2, hboth.1, le_antisymm (max_le (max_le h1 h2) hboth.1) hboth.2⟩
  dsimp only [realTimeStep] at hpbounds ⊢
  set p_t := max prevPeak predPeak
  by_cases hgt : demand > p_t
  · obtain ⟨hdPS_nonneg, hdPS_le_P, _⟩ :=
      dPS_bounds bat demand soc socTarget p_t hP hE₀ hη.le hgt.le
    set dPS := min (max (-(socTarget - soc) * bat.efficiency) (demand - p_t))
      (min bat.maxPower (soc * bat.efficiency))
    have hdMax : min ((soc - (soc - dPS / bat.efficiency + 0 * bat.efficiency)) * bat.efficiency)
        bat.maxPower = dPS := by
      have hePS :
          soc - (soc - dPS / bat.efficiency + 0 * bat.efficiency) = dPS / bat.efficiency := by
        ring
      rw [hePS, div_mul_cancel₀ dPS hη.ne']
      exact min_eq_left hdPS_le_P
    simp only [hgt, ↓reduceIte, lt_self_iff_false, hdMax]
    by_cases hdPS_pos : dPS > 0
    · simp only [hdPS_pos, ↓reduceIte]
      have hd_eq : min (dArb + dPS) dPS = dPS := min_eq_right (by linarith)
      rw [hd_eq]
      exact ⟨le_max_right _ _, max_le (le_max_left _ _) (le_max_right _ _)⟩
    · simp only [hdPS_pos, ↓reduceIte]
      have hdPS_zero : dPS = 0 := le_antisymm (not_lt.mp hdPS_pos) hdPS_nonneg
      rw [hdPS_zero, min_eq_right hdArb]
      have hq_nonneg : 0 ≤ min qArb (min (max p_t (demand - 0 + 0) - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) := by
        have hq := hpbounds.2.2.1
        simp only [hgt, hdPS_zero, ↓reduceIte, lt_self_iff_false] at hq
        exact hq
      have hq_le : min qArb (min (max p_t (demand - 0 + 0) - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) ≤
            max p_t (demand - 0 + 0) - demand :=
        (min_le_right _ _).trans (min_le_left _ _)
      refine ⟨by linarith, max_le (le_max_left _ _) ?_⟩
      have : demand - 0 + 0 ≤
          demand - 0 + min qArb (min (max p_t (demand - 0 + 0) - demand)
            (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) := by linarith
      exact this.trans (le_max_right _ _)
  · have hle : demand ≤ p_t := not_lt.mp hgt
    simp only [hgt, ↓reduceIte, lt_self_iff_false]
    by_cases hch : soc < socTarget ∧ demand < p_t
    · simp only [hch, and_self, ↓reduceIte]
      obtain ⟨_, _, hqPS_le_p, _⟩ :=
        qPS_bounds bat demand soc socTarget p_t hP hE₁ hη hch.1.le hch.2.le
      set qPS := min ((socTarget - soc) / bat.efficiency)
        (min (p_t - demand) (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)))
      have hpNext : max p_t (demand - 0 + qPS) = p_t := max_eq_left (by linarith)
      by_cases hqPS_pos : qPS > 0
      · simp only [hqPS_pos, ↓reduceIte]
        have hq_le : min (qArb + qPS) (min (max p_t (demand - 0 + qPS) - demand)
            (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) ≤
              max p_t (demand - 0 + qPS) - demand :=
          (min_le_right _ _).trans (min_le_left _ _)
        refine ⟨by linarith, ?_⟩
        rw [hpNext]
        exact le_max_left _ _
      · simp only [hqPS_pos, ↓reduceIte]
        have hq_le : min qArb (min (max p_t (demand - 0 + qPS) - demand)
            (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) ≤
              max p_t (demand - 0 + qPS) - demand :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hd_nonneg := hpbounds.1
        simp only [hgt, hch, and_self, hqPS_pos, ↓reduceIte, lt_self_iff_false] at hd_nonneg
        refine ⟨by linarith, ?_⟩
        rw [hpNext]
        exact le_max_left _ _
    · simp only [hch, ↓reduceIte, lt_self_iff_false]
      have hpNext : max p_t (demand - 0 + 0) = p_t := max_eq_left (by linarith)
      have hq_le : min qArb (min (max p_t (demand - 0 + 0) - demand)
          (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency))) ≤
            max p_t (demand - 0 + 0) - demand :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hd_nonneg := hpbounds.1
      simp only [hgt, hch, ↓reduceIte, lt_self_iff_false] at hd_nonneg
      refine ⟨by linarith, ?_⟩
      rw [hpNext]
      exact le_max_left _ _

/-- When Stage 1 peak shaving is actively charging ($q_{t,\mathrm{PS}} > 0$) or discharging
($d_{t,\mathrm{PS}} > 0$), Stage 2 never performs the opposite operation and preserves at least
the Stage 1 dispatch level. -/
theorem realTimeStep_exclusive_of_ps_pos
    (hη : 0 < bat.efficiency) (hqArb : 0 ≤ qArb) (hdArb : 0 ≤ dArb) :
    let out := realTimeStep bat demand soc socTarget prevPeak predPeak qArb dArb
    (0 < out.stage1Charge → out.discharge = 0 ∧ out.stage1Charge ≤ out.charge) ∧
      (0 < out.stage1Discharge → out.charge = 0 ∧ out.stage1Discharge ≤ out.discharge) := by
  dsimp only [realTimeStep]
  set p_t := max prevPeak predPeak
  constructor
  · intro hqPS_pos
    have hgt : ¬ demand > p_t := by
      intro hgt
      simp [hgt] at hqPS_pos
    have hch : soc < socTarget ∧ demand < p_t := by
      by_contra hch
      simp [hgt, hch] at hqPS_pos
    simp only [hgt, hch, and_self, ↓reduceIte] at hqPS_pos ⊢
    simp only [hqPS_pos, ↓reduceIte, true_and]
    set qPS := min ((socTarget - soc) / bat.efficiency)
      (min (p_t - demand) (min bat.maxPower ((bat.maxSoC - soc) / bat.efficiency)))
    have hqPS_le_p : qPS ≤ p_t - demand := (min_le_right _ _).trans (min_le_left _ _)
    have hpNext : max p_t (demand - 0 + qPS) = p_t := max_eq_left (by linarith)
    rw [hpNext]
    exact le_min (by linarith) (min_le_right _ _)
  · intro hdPS_pos
    have hgt : demand > p_t := by
      by_contra hgt
      simp [hgt] at hdPS_pos
    simp only [hgt, ↓reduceIte, lt_self_iff_false] at hdPS_pos ⊢
    simp only [hdPS_pos, ↓reduceIte, true_and]
    have hdPS_le_P : min (max (-(socTarget - soc) * bat.efficiency) (demand - p_t))
        (min bat.maxPower (soc * bat.efficiency)) ≤ bat.maxPower :=
      (min_le_right _ _).trans (min_le_left _ _)
    set dPS := min (max (-(socTarget - soc) * bat.efficiency) (demand - p_t))
      (min bat.maxPower (soc * bat.efficiency))
    have hdMax : min ((soc - (soc - dPS / bat.efficiency + 0 * bat.efficiency)) * bat.efficiency)
        bat.maxPower = dPS := by
      have hePS :
          soc - (soc - dPS / bat.efficiency + 0 * bat.efficiency) = dPS / bat.efficiency := by
        ring
      rw [hePS, div_mul_cancel₀ dPS hη.ne']
      exact min_eq_left hdPS_le_P
    rw [hdMax, min_eq_right (by linarith)]

end Invariants

section Metrics

variable {T : ℕ}

/-- No-storage baseline electricity cost $\sum_{t=1}^T \lambda_t D_t + \kappa p_{\mathrm{base}}$
where $p_{\mathrm{base}}$ is the baseline peak demand (`PS.tex:519`). -/
def noStorageBaselineCost (tar : TariffSchedule T) (pBase : ℝ) : ℝ :=
  (∑ t : Fin T, tar.price t * tar.demand t) + tar.peakCharge * pBase

/-- Total cost savings relative to the no-storage baseline (`PS.tex:519`). -/
def totalCostSavings (tar : TariffSchedule T) (pBase p : ℝ) (d q : Fin T → ℝ) : ℝ :=
  noStorageBaselineCost tar pBase - combinedObj tar p d q

/-- Exact algebraic expression for `totalCostSavings` as peak-charge savings minus Stage 2
arbitrage/degradation cost. -/
theorem totalCostSavings_eq (tar : TariffSchedule T) (pBase p : ℝ) (d q : Fin T → ℝ) :
    totalCostSavings tar pBase p d q =
      tar.peakCharge * (pBase - p) - arbStage2Obj tar d q := by
  unfold totalCostSavings noStorageBaselineCost
  rw [combinedObj_eq_demand_add_arb_add_ps]
  ring

/-- Battery utilization cycles $\sum_{t=1}^T d_t / \overline{E}$, defined as total discharge
energy divided by nominal energy capacity $\overline{E}$ (`PS.tex:520`). -/
noncomputable def batteryCycles (bat : BatteryStorage) (d : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, d t) / bat.maxSoC

/-- Non-negativity of `batteryCycles` under non-negative discharge and positive capacity. -/
theorem batteryCycles_nonneg {bat : BatteryStorage} {d : Fin T → ℝ}
    (hE : 0 < bat.maxSoC) (hd : ∀ t : Fin T, 0 ≤ d t) :
    0 ≤ batteryCycles bat d :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ hd t) hE.le

end Metrics

end Papers.arxiv_2602_16586

end
