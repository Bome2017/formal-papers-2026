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

/-!
# Bottleneck Equilibria and Revenue-Optimal Static Tolls

This module constructs and verifies equilibria in Vickrey's bottleneck model without an outside
option and with a public-transit outside option, under both untolled and statically tolled
regimes, and characterizes the revenue-optimal static toll.

## Main declarations
- `Papers.arxiv_2602_21495.carOnlyWait`, `Papers.arxiv_2602_21495.carOnlyEq`: triangular
  waiting-time equilibrium in the congested car-only bottleneck with peak waiting time `T_C` and
  service duration `Λ / μ`.
- `Papers.arxiv_2602_21495.earlyUsers`, `Papers.arxiv_2602_21495.lateUsers`,
  `Papers.arxiv_2602_21495.onTimeCarUsers`, `Papers.arxiv_2602_21495.transitUsers`: mode and
  schedule-delay user counts parameterized by the peak waiting time `wbar`.
- `Papers.arxiv_2602_21495.staticTollEq`: trapezoidal tolled equilibrium under any admissible
  static toll `τ ∈ [max 0 (z_T - z_C - T_C), z_T - z_C]`.
- `Papers.arxiv_2602_21495.two_mode_equilibrium`: untolled two-mode equilibrium existence,
  mode-split formulas, and strict monotonicity (`prop:user-eq-two-modes`).
- `Papers.arxiv_2602_21495.staticRevenue`, `Papers.arxiv_2602_21495.optStaticToll`,
  `Papers.arxiv_2602_21495.optStaticToll_maximizes_staticRevenue`: global optimality of the
  static toll `τ_s*` (`prop:rev-opt-static-tolls`, `eq:optimal-static-toll`) and closed-form
  three-regime revenue expressions (Appendix C.1, `apdx:rev-comp-stativ-v-dynamic`).
- `Papers.arxiv_2602_21495.carOnlyTotalCost`,
  `Papers.arxiv_2602_21495.carOnlyTotalCost_eq_wait_plus_sched`,
  `Papers.arxiv_2602_21495.carOnly_no_congestion_cost`: car-only congested total cost and
  non-congested car-only system cost (`subsec:background-equilibria`).
- `Papers.arxiv_2602_21495.allTransit_of_transitCost_lt_carCost`: zero static toll revenue when
  `z_T < z_C` (`sec:revenue-optimal-tolling-classical-bottleneck`).

## Source correspondence
Formalizes Section `subsec:background-equilibria` (`prop:user-eq-two-modes`), Section
`sec:revenue-optimal-tolling-classical-bottleneck`, Section `subsec:rev-opt-static`
(`prop:rev-opt-static-tolls`, `eq:optimal-static-toll`, `eq:rev-opt-static-bottleneck`), and the
static-revenue regime formulas of Appendix C.1 (`apdx:rev-comp-stativ-v-dynamic`) of
`arXiv:2602.21495v3`.
-/

public section

namespace Papers.arxiv_2602_21495

open MeasureTheory

private lemma bottleneck_ne_zero (B : Bottleneck) :
    B.totalDemand ≠ 0 ∧ B.capacity ≠ 0 ∧ B.arrivalRate ≠ 0 ∧
      B.earlyPenalty ≠ 0 ∧ B.latePenalty ≠ 0 ∧ B.earlyPenalty + B.latePenalty ≠ 0 :=
  ⟨B.hDemand_pos.ne', B.hCapacity_pos.ne', B.arrivalRate_pos.ne',
    B.hEarly_pos.ne', B.hLate_pos.ne', B.early_add_late_pos.ne'⟩

/-! ### Car-Only Bottleneck Equilibrium -/

/-- Start time `t_A^(No)` of bottleneck crossing in the congested car-only model. -/
noncomputable def carOnlyStart (B : Bottleneck) : ℝ :=
  B.t₁ - (B.totalDemand / B.capacity - B.rushDuration) *
    (B.latePenalty / (B.earlyPenalty + B.latePenalty))

lemma carOnlyStart_def (B : Bottleneck) :
    carOnlyStart B =
      B.t₁ - (B.totalDemand / B.capacity - B.rushDuration) *
        (B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by rfl

/-- Critical on-time crossing time `t̃` achieving the maximum wait `T_C` in the car-only model. -/
noncomputable def carOnlyPeakTime (B : Bottleneck) : ℝ :=
  B.t₁ + B.rushDuration * (B.latePenalty / (B.earlyPenalty + B.latePenalty))

lemma carOnlyPeakTime_def (B : Bottleneck) :
    carOnlyPeakTime B =
      B.t₁ + B.rushDuration * (B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by rfl

/-- End time `t_D^(No)` of bottleneck crossing in the congested car-only model. -/
noncomputable def carOnlyEnd (B : Bottleneck) : ℝ :=
  B.t₂ + (B.totalDemand / B.capacity - B.rushDuration) *
    (B.earlyPenalty / (B.earlyPenalty + B.latePenalty))

lemma carOnlyEnd_def (B : Bottleneck) :
    carOnlyEnd B =
      B.t₂ + (B.totalDemand / B.capacity - B.rushDuration) *
        (B.earlyPenalty / (B.earlyPenalty + B.latePenalty)) := by rfl

/-- Triangular waiting-time profile `w(t)` in the congested car-only bottleneck model,
increasing at rate `e` on `[t_A^(No), t̃]` and decreasing at rate `-L` on `[t̃, t_D^(No)]`. -/
noncomputable def carOnlyWait (B : Bottleneck) (t : ℝ) : ℝ :=
  max 0 (B.maxWaitNoOutside - B.earlyPenalty * max (carOnlyPeakTime B - t) 0 -
    B.latePenalty * max (t - carOnlyPeakTime B) 0)

lemma carOnlyWait_def (B : Bottleneck) (t : ℝ) :
    carOnlyWait B t =
      max 0 (B.maxWaitNoOutside - B.earlyPenalty * max (carOnlyPeakTime B - t) 0 -
        B.latePenalty * max (t - carOnlyPeakTime B) 0) := by rfl

private lemma demand_div_capacity_sub_rushDuration_pos (B : Bottleneck) (hc : B.IsCongested) :
    0 < B.totalDemand / B.capacity - B.rushDuration := by
  rw [← B.demand_div_arrivalRate, sub_pos]
  exact div_lt_div_of_pos_left B.hDemand_pos B.hCapacity_pos (B.isCongested_iff.mp hc)

lemma carOnlyStart_lt_t₁ (B : Bottleneck) (hc : B.IsCongested) :
    carOnlyStart B < B.t₁ := by
  rw [carOnlyStart_def]
  have hpos := mul_pos (demand_div_capacity_sub_rushDuration_pos B hc)
    (div_pos B.hLate_pos B.early_add_late_pos)
  linarith

lemma t₁_lt_carOnlyPeakTime (B : Bottleneck) : B.t₁ < carOnlyPeakTime B := by
  rw [carOnlyPeakTime_def]
  have hpos := mul_pos B.rushDuration_pos (div_pos B.hLate_pos B.early_add_late_pos)
  linarith

lemma carOnlyPeakTime_lt_t₂ (B : Bottleneck) : carOnlyPeakTime B < B.t₂ := by
  rw [carOnlyPeakTime_def, Bottleneck.rushDuration_def]
  have hfrac : B.latePenalty / (B.earlyPenalty + B.latePenalty) < 1 := by
    rw [div_lt_one B.early_add_late_pos]
    linarith [B.hEarly_pos]
  have hmul : (B.t₂ - B.t₁) * (B.latePenalty / (B.earlyPenalty + B.latePenalty)) <
      (B.t₂ - B.t₁) * 1 := mul_lt_mul_of_pos_left hfrac (sub_pos.mpr B.ht_lt)
  linarith

lemma t₂_lt_carOnlyEnd (B : Bottleneck) (hc : B.IsCongested) : B.t₂ < carOnlyEnd B := by
  rw [carOnlyEnd_def]
  have hpos := mul_pos (demand_div_capacity_sub_rushDuration_pos B hc)
    (div_pos B.hEarly_pos B.early_add_late_pos)
  linarith

lemma carOnlyPeakTime_sub_carOnlyStart (B : Bottleneck) :
    carOnlyPeakTime B - carOnlyStart B =
      (B.totalDemand / B.capacity) * (B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by
  rw [carOnlyPeakTime_def, carOnlyStart_def]
  ring

lemma carOnlyEnd_sub_carOnlyPeakTime (B : Bottleneck) :
    carOnlyEnd B - carOnlyPeakTime B =
      (B.totalDemand / B.capacity) * (B.earlyPenalty / (B.earlyPenalty + B.latePenalty)) := by
  rw [carOnlyEnd_def, carOnlyPeakTime_def]
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  have hrt : B.t₂ - B.t₁ = B.rushDuration := B.rushDuration_def.symm
  have : B.t₂ - B.t₁ - B.rushDuration * (B.latePenalty / (B.earlyPenalty + B.latePenalty)) =
      B.rushDuration * (B.earlyPenalty / (B.earlyPenalty + B.latePenalty)) := by
    rw [hrt]; field_simp; ring
  linarith

/-- Total service duration in the congested car-only bottleneck equals `Λ / μ`. -/
lemma carOnlyEnd_sub_carOnlyStart (B : Bottleneck) :
    carOnlyEnd B - carOnlyStart B = B.totalDemand / B.capacity := by
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  have h := congrArg₂ (· + ·) (carOnlyPeakTime_sub_carOnlyStart B)
    (carOnlyEnd_sub_carOnlyPeakTime B)
  have hsum : (carOnlyPeakTime B - carOnlyStart B) + (carOnlyEnd B - carOnlyPeakTime B) =
      carOnlyEnd B - carOnlyStart B := by ring
  rw [hsum] at h
  rw [h]; field_simp; ring

lemma carOnly_early_slope_mul (B : Bottleneck) :
    B.earlyPenalty * (carOnlyPeakTime B - carOnlyStart B) = B.maxWaitNoOutside := by
  obtain ⟨_, hμ, _, _, _, heL⟩ := bottleneck_ne_zero B
  rw [carOnlyPeakTime_sub_carOnlyStart, Bottleneck.maxWaitNoOutside_def]
  field_simp

lemma carOnly_late_slope_mul (B : Bottleneck) :
    B.latePenalty * (carOnlyEnd B - carOnlyPeakTime B) = B.maxWaitNoOutside := by
  obtain ⟨_, hμ, _, _, _, heL⟩ := bottleneck_ne_zero B
  rw [carOnlyEnd_sub_carOnlyPeakTime, Bottleneck.maxWaitNoOutside_def]
  field_simp

/-- Early mass conservation `μ (t̃ - t_A^(No)) = λ (t̃ - t₁)` in the car-only bottleneck. -/
lemma carOnly_mass_early (B : Bottleneck) :
    B.capacity * (carOnlyPeakTime B - carOnlyStart B) =
      B.arrivalRate * (carOnlyPeakTime B - B.t₁) := by
  obtain ⟨_, hμ, _, _, _, _⟩ := bottleneck_ne_zero B
  rw [carOnlyPeakTime_sub_carOnlyStart, carOnlyPeakTime_def]
  have hr : B.arrivalRate * B.rushDuration = B.totalDemand := B.arrivalRate_mul_rushDuration
  have h1 : B.arrivalRate * (B.t₁ + B.rushDuration *
      (B.latePenalty / (B.earlyPenalty + B.latePenalty)) - B.t₁) =
      B.totalDemand * (B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by
    calc B.arrivalRate * (B.t₁ + B.rushDuration *
            (B.latePenalty / (B.earlyPenalty + B.latePenalty)) - B.t₁)
        = (B.arrivalRate * B.rushDuration) *
            (B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by ring
      _ = B.totalDemand * (B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by rw [hr]
  rw [h1]; field_simp

/-- Late mass conservation `μ (t_D^(No) - t̃) = λ (t₂ - t̃)` in the car-only bottleneck. -/
lemma carOnly_mass_late (B : Bottleneck) :
    B.capacity * (carOnlyEnd B - carOnlyPeakTime B) =
      B.arrivalRate * (B.t₂ - carOnlyPeakTime B) := by
  obtain ⟨_, hμ, _, _, _, heL⟩ := bottleneck_ne_zero B
  rw [carOnlyEnd_sub_carOnlyPeakTime, carOnlyPeakTime_def]
  have hr : B.arrivalRate * B.rushDuration = B.totalDemand := B.arrivalRate_mul_rushDuration
  have hsub : B.t₂ - (B.t₁ + B.rushDuration *
      (B.latePenalty / (B.earlyPenalty + B.latePenalty))) =
      B.rushDuration * (B.earlyPenalty / (B.earlyPenalty + B.latePenalty)) := by
    have hrt : B.t₂ - B.t₁ = B.rushDuration := B.rushDuration_def.symm
    have h1 : B.t₂ - (B.t₁ + B.rushDuration *
        (B.latePenalty / (B.earlyPenalty + B.latePenalty))) =
        B.rushDuration - B.rushDuration * (B.latePenalty / (B.earlyPenalty + B.latePenalty)) := by
      linarith
    rw [h1]; field_simp; ring
  rw [hsub]
  calc B.capacity * (B.totalDemand / B.capacity *
          (B.earlyPenalty / (B.earlyPenalty + B.latePenalty)))
      = B.totalDemand * (B.earlyPenalty / (B.earlyPenalty + B.latePenalty)) := by field_simp
    _ = (B.arrivalRate * B.rushDuration) *
          (B.earlyPenalty / (B.earlyPenalty + B.latePenalty)) := by rw [hr]
    _ = B.arrivalRate * (B.rushDuration *
          (B.earlyPenalty / (B.earlyPenalty + B.latePenalty))) := by ring

lemma carOnlyWait_nonneg (B : Bottleneck) (t : ℝ) : 0 ≤ carOnlyWait B t := by
  rw [carOnlyWait_def]; exact le_max_left _ _

lemma carOnlyWait_early (B : Bottleneck) {t : ℝ}
    (ht : t ∈ Set.Icc (carOnlyStart B) (carOnlyPeakTime B)) :
    carOnlyWait B t = B.maxWaitNoOutside - B.earlyPenalty * (carOnlyPeakTime B - t) := by
  rw [carOnlyWait_def, max_eq_left (sub_nonneg.mpr ht.2), max_eq_right (sub_nonpos.mpr ht.2)]
  have hge : 0 ≤ B.maxWaitNoOutside - B.earlyPenalty * (carOnlyPeakTime B - t) := by
    rw [← carOnly_early_slope_mul B]
    have := mul_nonneg B.hEarly_pos.le (sub_nonneg.mpr ht.1)
    linarith
  rw [mul_zero, sub_zero, max_eq_right hge]

lemma carOnlyWait_late (B : Bottleneck) {t : ℝ}
    (ht : t ∈ Set.Icc (carOnlyPeakTime B) (carOnlyEnd B)) :
    carOnlyWait B t = B.maxWaitNoOutside - B.latePenalty * (t - carOnlyPeakTime B) := by
  rw [carOnlyWait_def, max_eq_right (sub_nonpos.mpr ht.1), max_eq_left (sub_nonneg.mpr ht.1)]
  have hge : 0 ≤ B.maxWaitNoOutside - B.latePenalty * (t - carOnlyPeakTime B) := by
    rw [← carOnly_late_slope_mul B]
    have := mul_nonneg B.hLate_pos.le (sub_nonneg.mpr ht.2)
    linarith
  rw [mul_zero, sub_zero, max_eq_right hge]

lemma carOnlyWait_peak (B : Bottleneck) :
    carOnlyWait B (carOnlyPeakTime B) = B.maxWaitNoOutside := by
  rw [carOnlyWait_def, sub_self, max_self, mul_zero, sub_zero, mul_zero, sub_zero,
    max_eq_right B.maxWaitNoOutside_pos.le]

lemma carOnlyWait_start (B : Bottleneck) (hc : B.IsCongested) :
    carOnlyWait B (carOnlyStart B) = 0 := by
  have hle : carOnlyStart B ≤ carOnlyPeakTime B :=
    (carOnlyStart_lt_t₁ B hc).le.trans (t₁_lt_carOnlyPeakTime B).le
  rw [carOnlyWait_early B ⟨le_rfl, hle⟩, carOnly_early_slope_mul B, sub_self]

lemma carOnlyWait_end (B : Bottleneck) (hc : B.IsCongested) :
    carOnlyWait B (carOnlyEnd B) = 0 := by
  have hle : carOnlyPeakTime B ≤ carOnlyEnd B :=
    (carOnlyPeakTime_lt_t₂ B).le.trans (t₂_lt_carOnlyEnd B hc).le
  rw [carOnlyWait_late B ⟨hle, le_rfl⟩, carOnly_late_slope_mul B, sub_self]

/-- Untolled car-only bottleneck equilibrium as a `BottleneckTolledEq B` when transit is never
cost-effective (`z_T ≥ z_C + T_C`). -/
noncomputable def carOnlyEq (B : Bottleneck) (hc : B.IsCongested)
    (hcase : B.maxWaitNoOutside ≤ B.costDiff) : BottleneckTolledEq B where
  wait := carOnlyWait B
  toll := fun _ ↦ 0
  tA := carOnlyStart B
  tB := carOnlyPeakTime B
  tC := carOnlyPeakTime B
  tD := carOnlyEnd B
  peakCost := B.maxWaitNoOutside
  htA_le_t₁ := (carOnlyStart_lt_t₁ B hc).le
  ht₁_le_tB := (t₁_lt_carOnlyPeakTime B).le
  htB_le_tC := le_rfl
  htC_le_t₂ := (carOnlyPeakTime_lt_t₂ B).le
  ht₂_le_tD := (t₂_lt_carOnlyEnd B hc).le
  hPeak_le := hcase
  hPeak_eq_of_lt := fun h ↦ absurd h (lt_irrefl _)
  hWait_nonneg := fun u _ ↦ carOnlyWait_nonneg B u
  hToll_nonneg := fun _ _ ↦ le_rfl
  hSum_early := fun u hu ↦ by rw [add_zero]; exact carOnlyWait_early B hu
  hSum_mid := fun u hu ↦ by
    have huq : u = carOnlyPeakTime B := le_antisymm hu.2 hu.1
    rw [huq, add_zero, carOnlyWait_peak B]
  hSum_late := fun u hu ↦ by rw [add_zero]; exact carOnlyWait_late B hu
  hMass_early := carOnly_mass_early B
  hMass_late := carOnly_mass_late B
  hToll_int := intervalIntegrable_const

lemma carOnlyEq_revenue (B : Bottleneck) (hc : B.IsCongested)
    (hcase : B.maxWaitNoOutside ≤ B.costDiff) :
    (carOnlyEq B hc hcase).revenue = 0 := by
  rw [BottleneckTolledEq.revenue_def]
  simp [carOnlyEq]

/-- User cost optimality in the congested car-only bottleneck (without outside option): any
user whose crossing time `t ∈ [t_A^(No), t_D^(No)]` respects the equilibrium ordering relative
to `t̃` minimizes normalized travel cost over `[t_A^(No), t_D^(No)]`. -/
theorem carOnlyWait_user_optimal (B : Bottleneck) (hc : B.IsCongested)
    {t s tStar : ℝ}
    (ht : t ∈ Set.Icc (carOnlyStart B) (carOnlyEnd B))
    (hs : s ∈ Set.Icc (carOnlyStart B) (carOnlyEnd B))
    (ht_early : t ≤ carOnlyPeakTime B → t ≤ tStar ∧ tStar ≤ carOnlyPeakTime B)
    (ht_late : carOnlyPeakTime B ≤ t → carOnlyPeakTime B ≤ tStar ∧ tStar ≤ t) :
    B.normUserCost (carOnlyWait B) (fun _ ↦ 0) t tStar ≤
      B.normUserCost (carOnlyWait B) (fun _ ↦ 0) s tStar := by
  let B' : Bottleneck := { B with transitCost := B.carCost + B.maxWaitNoOutside }
  have hc' : B'.IsCongested := by
    rw [Bottleneck.isCongested_iff, Bottleneck.arrivalRate_def]
    have h := B.isCongested_iff.mp hc
    rwa [Bottleneck.arrivalRate_def] at h
  have hT' : B'.maxWaitNoOutside = B.maxWaitNoOutside := by
    rw [Bottleneck.maxWaitNoOutside_def, Bottleneck.maxWaitNoOutside_def]
  have hcase' : B'.maxWaitNoOutside ≤ B'.costDiff := by
    rw [hT', Bottleneck.costDiff_def]; dsimp [B']; linarith
  have hstart : carOnlyStart B' = carOnlyStart B := by
    rw [carOnlyStart_def, carOnlyStart_def, Bottleneck.rushDuration_def,
      Bottleneck.rushDuration_def]
  have hpeak : carOnlyPeakTime B' = carOnlyPeakTime B := by
    rw [carOnlyPeakTime_def, carOnlyPeakTime_def, Bottleneck.rushDuration_def,
      Bottleneck.rushDuration_def]
  have hend : carOnlyEnd B' = carOnlyEnd B := by
    rw [carOnlyEnd_def, carOnlyEnd_def, Bottleneck.rushDuration_def, Bottleneck.rushDuration_def]
  have hwait : carOnlyWait B' = carOnlyWait B := by
    funext u; rw [carOnlyWait_def, carOnlyWait_def, hT', hpeak]
  have hmid : carOnlyPeakTime B' ≤ t → t ≤ carOnlyPeakTime B' → t = tStar := by
    rw [hpeak]; intro h1 h2; have := ht_early h2; linarith
  have hopt := (carOnlyEq B' hc' hcase').cost_le_of_ordered (t := t) (s := s) (tStar := tStar)
    (by dsimp [carOnlyEq]; rwa [hstart, hend])
    (by dsimp [carOnlyEq]; rwa [hstart, hend])
    (by dsimp [carOnlyEq]; rwa [hpeak])
    (by dsimp [carOnlyEq]; exact hmid)
    (by dsimp [carOnlyEq]; rwa [hpeak])
  dsimp [carOnlyEq] at hopt
  rw [hwait, Bottleneck.normUserCost_def, Bottleneck.normUserCost_def] at hopt
  rwa [Bottleneck.normUserCost_def, Bottleneck.normUserCost_def]

/-! ### Mode-Split User Counts and Trapezoidal Static-Toll Equilibrium -/

/-- Number of early car users `N_e = μ wbar / e` for peak waiting time `wbar`. -/
noncomputable def earlyUsers (B : Bottleneck) (wbar : ℝ) : ℝ :=
  B.capacity * wbar / B.earlyPenalty

lemma earlyUsers_def (B : Bottleneck) (wbar : ℝ) :
    earlyUsers B wbar = B.capacity * wbar / B.earlyPenalty := by rfl

/-- Number of late car users `N_L = μ wbar / L` for peak waiting time `wbar`. -/
noncomputable def lateUsers (B : Bottleneck) (wbar : ℝ) : ℝ :=
  B.capacity * wbar / B.latePenalty

lemma lateUsers_def (B : Bottleneck) (wbar : ℝ) :
    lateUsers B wbar = B.capacity * wbar / B.latePenalty := by rfl

/-- Number of on-time car users `N_o = (1 - wbar / T_C) (Λ / λ) μ` in the middle of the rush. -/
noncomputable def onTimeCarUsers (B : Bottleneck) (wbar : ℝ) : ℝ :=
  (1 - wbar / B.maxWaitNoOutside) * (B.totalDemand / B.arrivalRate) * B.capacity

lemma onTimeCarUsers_def (B : Bottleneck) (wbar : ℝ) :
    onTimeCarUsers B wbar =
      (1 - wbar / B.maxWaitNoOutside) * (B.totalDemand / B.arrivalRate) * B.capacity := by rfl

/-- Number of public-transit riders `N_T = (1 - wbar / T_C) Λ (1 - μ / λ)`. -/
noncomputable def transitUsers (B : Bottleneck) (wbar : ℝ) : ℝ :=
  (1 - wbar / B.maxWaitNoOutside) * B.totalDemand * (1 - B.capacity / B.arrivalRate)

lemma transitUsers_def (B : Bottleneck) (wbar : ℝ) :
    transitUsers B wbar =
      (1 - wbar / B.maxWaitNoOutside) * B.totalDemand * (1 - B.capacity / B.arrivalRate) := by rfl

/-- Early plus late car users represent a `wbar / T_C` fraction of total demand `Λ`. -/
lemma earlyUsers_add_lateUsers (B : Bottleneck) (wbar : ℝ) :
    earlyUsers B wbar + lateUsers B wbar = (wbar / B.maxWaitNoOutside) * B.totalDemand := by
  obtain ⟨hD, hμ, _, he, hL, heL⟩ := bottleneck_ne_zero B
  rw [earlyUsers_def, lateUsers_def, Bottleneck.maxWaitNoOutside_def]
  field_simp; ring

/-- Total mass conservation across early car, late car, on-time car, and transit users. -/
lemma user_counts_sum (B : Bottleneck) (wbar : ℝ) :
    earlyUsers B wbar + lateUsers B wbar + onTimeCarUsers B wbar + transitUsers B wbar =
      B.totalDemand := by
  obtain ⟨_, _, hlam, _, _, _⟩ := bottleneck_ne_zero B
  rw [earlyUsers_add_lateUsers, onTimeCarUsers_def, transitUsers_def]
  field_simp; ring

lemma onTimeCarUsers_strictAnti (B : Bottleneck) : StrictAnti (onTimeCarUsers B) := by
  intro w₁ w₂ hlt
  rw [onTimeCarUsers_def, onTimeCarUsers_def]
  have hdiv := div_lt_div_of_pos_right hlt B.maxWaitNoOutside_pos
  have hcoef := mul_pos (div_pos B.hDemand_pos B.arrivalRate_pos) B.hCapacity_pos
  nlinarith

lemma transitUsers_strictAnti (B : Bottleneck) (hc : B.IsCongested) :
    StrictAnti (transitUsers B) := by
  intro w₁ w₂ hlt
  rw [transitUsers_def, transitUsers_def]
  have hdiv := div_lt_div_of_pos_right hlt B.maxWaitNoOutside_pos
  have hratio : 0 < 1 - B.capacity / B.arrivalRate := by
    rw [← Bottleneck.capacityRatio_def]; exact B.one_sub_capacityRatio_pos hc
  have hcoef := mul_pos B.hDemand_pos hratio
  nlinarith

/-- Start of the middle plateau `t_B` for peak waiting time `wbar`. -/
noncomputable def trapTB (B : Bottleneck) (wbar : ℝ) : ℝ :=
  B.t₁ + (B.capacity / B.arrivalRate) * (wbar / B.earlyPenalty)

lemma trapTB_def (B : Bottleneck) (wbar : ℝ) :
    trapTB B wbar = B.t₁ + (B.capacity / B.arrivalRate) * (wbar / B.earlyPenalty) := by rfl

/-- End of the middle plateau `t_C` for peak waiting time `wbar`. -/
noncomputable def trapTC (B : Bottleneck) (wbar : ℝ) : ℝ :=
  B.t₂ - (B.capacity / B.arrivalRate) * (wbar / B.latePenalty)

lemma trapTC_def (B : Bottleneck) (wbar : ℝ) :
    trapTC B wbar = B.t₂ - (B.capacity / B.arrivalRate) * (wbar / B.latePenalty) := by rfl

/-- First crossing time `t_A` for peak waiting time `wbar`. -/
noncomputable def trapTA (B : Bottleneck) (wbar : ℝ) : ℝ :=
  trapTB B wbar - wbar / B.earlyPenalty

lemma trapTA_def (B : Bottleneck) (wbar : ℝ) :
    trapTA B wbar = trapTB B wbar - wbar / B.earlyPenalty := by rfl

/-- Last crossing time `t_D` for peak waiting time `wbar`. -/
noncomputable def trapTD (B : Bottleneck) (wbar : ℝ) : ℝ :=
  trapTC B wbar + wbar / B.latePenalty

lemma trapTD_def (B : Bottleneck) (wbar : ℝ) :
    trapTD B wbar = trapTC B wbar + wbar / B.latePenalty := by rfl

/-- Trapezoidal waiting-time profile `w(t)` with plateau height `wbar` on `[t_B, t_C]`,
slope `e` on `[t_A, t_B]`, and slope `-L` on `[t_C, t_D]`. -/
noncomputable def trapWait (B : Bottleneck) (wbar t : ℝ) : ℝ :=
  max 0 (wbar - B.earlyPenalty * max (trapTB B wbar - t) 0 -
    B.latePenalty * max (t - trapTC B wbar) 0)

lemma trapWait_def (B : Bottleneck) (wbar t : ℝ) :
    trapWait B wbar t =
      max 0 (wbar - B.earlyPenalty * max (trapTB B wbar - t) 0 -
        B.latePenalty * max (t - trapTC B wbar) 0) := by rfl

lemma trapTC_sub_trapTB (B : Bottleneck) (wbar : ℝ) :
    trapTC B wbar - trapTB B wbar = (1 - wbar / B.maxWaitNoOutside) * B.rushDuration := by
  obtain ⟨hD, hμ, hlam, he, hL, heL⟩ := bottleneck_ne_zero B
  rw [trapTC_def, trapTB_def, Bottleneck.maxWaitNoOutside_def]
  have hrt : B.t₂ - B.t₁ = B.rushDuration := B.rushDuration_def.symm
  have hsub : B.t₂ - B.capacity / B.arrivalRate * (wbar / B.latePenalty) -
      (B.t₁ + B.capacity / B.arrivalRate * (wbar / B.earlyPenalty)) =
      B.rushDuration - B.capacity / B.arrivalRate *
        (wbar / B.earlyPenalty + wbar / B.latePenalty) := by linarith
  rw [hsub, ← B.demand_div_arrivalRate]
  field_simp; ring

lemma trapTA_le_t₁ (B : Bottleneck) (hc : B.IsCongested) {wbar : ℝ} (hw : 0 ≤ wbar) :
    trapTA B wbar ≤ B.t₁ := by
  rw [trapTA_def, trapTB_def]
  have hratio : B.capacity / B.arrivalRate ≤ 1 := by
    rw [← Bottleneck.capacityRatio_def]; exact (B.capacityRatio_lt_one hc).le
  have hdiv := div_nonneg hw B.hEarly_pos.le
  nlinarith

lemma t₁_le_trapTB (B : Bottleneck) {wbar : ℝ} (hw : 0 ≤ wbar) :
    B.t₁ ≤ trapTB B wbar := by
  rw [trapTB_def]
  have hpos := mul_nonneg (div_nonneg B.hCapacity_pos.le B.arrivalRate_pos.le)
    (div_nonneg hw B.hEarly_pos.le)
  linarith

lemma trapTB_le_trapTC (B : Bottleneck) {wbar : ℝ} (hw : wbar ≤ B.maxWaitNoOutside) :
    trapTB B wbar ≤ trapTC B wbar := by
  have hdiff := trapTC_sub_trapTB B wbar
  have hnn := mul_nonneg (sub_nonneg.mpr ((div_le_one B.maxWaitNoOutside_pos).mpr hw))
    B.rushDuration_pos.le
  linarith

lemma trapTB_lt_trapTC (B : Bottleneck) {wbar : ℝ} (hw : wbar < B.maxWaitNoOutside) :
    trapTB B wbar < trapTC B wbar := by
  have hdiff := trapTC_sub_trapTB B wbar
  have hpos := mul_pos (sub_pos.mpr ((div_lt_one B.maxWaitNoOutside_pos).mpr hw))
    B.rushDuration_pos
  linarith

lemma trapTC_le_t₂ (B : Bottleneck) {wbar : ℝ} (hw : 0 ≤ wbar) :
    trapTC B wbar ≤ B.t₂ := by
  rw [trapTC_def]
  have hpos := mul_nonneg (div_nonneg B.hCapacity_pos.le B.arrivalRate_pos.le)
    (div_nonneg hw B.hLate_pos.le)
  linarith

lemma t₂_le_trapTD (B : Bottleneck) (hc : B.IsCongested) {wbar : ℝ} (hw : 0 ≤ wbar) :
    B.t₂ ≤ trapTD B wbar := by
  rw [trapTD_def, trapTC_def]
  have hratio : B.capacity / B.arrivalRate ≤ 1 := by
    rw [← Bottleneck.capacityRatio_def]; exact (B.capacityRatio_lt_one hc).le
  have hdiv := div_nonneg hw B.hLate_pos.le
  nlinarith

/-- The trapezoidal crossing interval `[t_A, t_D]` is contained in the car-only interval
`[t_A^(No), t_D^(No)]` whenever `wbar ≤ T_C`. -/
lemma trapInterval_subset_carOnly (B : Bottleneck) (hc : B.IsCongested) {wbar : ℝ}
    (hw : wbar ≤ B.maxWaitNoOutside) :
    carOnlyStart B ≤ trapTA B wbar ∧ trapTD B wbar ≤ carOnlyEnd B := by
  obtain ⟨_, hμ, hlam, he, hL, heL⟩ := bottleneck_ne_zero B
  have hratio : 0 < 1 - B.capacity / B.arrivalRate := by
    rw [← Bottleneck.capacityRatio_def]; exact B.one_sub_capacityRatio_pos hc
  have hA : trapTA B wbar - carOnlyStart B =
      (1 - B.capacity / B.arrivalRate) * ((B.maxWaitNoOutside - wbar) / B.earlyPenalty) := by
    rw [trapTA_def, trapTB_def, carOnlyStart_def, Bottleneck.maxWaitNoOutside_def,
      ← B.demand_div_arrivalRate]
    field_simp; ring
  have hD : carOnlyEnd B - trapTD B wbar =
      (1 - B.capacity / B.arrivalRate) * ((B.maxWaitNoOutside - wbar) / B.latePenalty) := by
    rw [trapTD_def, trapTC_def, carOnlyEnd_def, Bottleneck.maxWaitNoOutside_def,
      ← B.demand_div_arrivalRate]
    field_simp; ring
  exact ⟨by have := mul_nonneg hratio.le (div_nonneg (sub_nonneg.mpr hw) B.hEarly_pos.le); linarith,
    by have := mul_nonneg hratio.le (div_nonneg (sub_nonneg.mpr hw) B.hLate_pos.le); linarith⟩

lemma trap_mass_early (B : Bottleneck) (wbar : ℝ) :
    B.capacity * (trapTB B wbar - trapTA B wbar) = B.arrivalRate * (trapTB B wbar - B.t₁) := by
  obtain ⟨_, _, hlam, _, _, _⟩ := bottleneck_ne_zero B
  rw [trapTA_def, trapTB_def]; field_simp; ring

lemma trap_mass_late (B : Bottleneck) (wbar : ℝ) :
    B.capacity * (trapTD B wbar - trapTC B wbar) = B.arrivalRate * (B.t₂ - trapTC B wbar) := by
  obtain ⟨_, _, hlam, _, _, _⟩ := bottleneck_ne_zero B
  rw [trapTD_def, trapTC_def]; field_simp; ring

lemma trap_earlyUsers_eq (B : Bottleneck) (wbar : ℝ) :
    B.capacity * (trapTB B wbar - trapTA B wbar) = earlyUsers B wbar := by
  rw [trapTA_def, earlyUsers_def]; ring

lemma trap_lateUsers_eq (B : Bottleneck) (wbar : ℝ) :
    B.capacity * (trapTD B wbar - trapTC B wbar) = lateUsers B wbar := by
  rw [trapTD_def, lateUsers_def]; ring

lemma trap_onTimeCarUsers_eq (B : Bottleneck) (wbar : ℝ) :
    B.capacity * (trapTC B wbar - trapTB B wbar) = onTimeCarUsers B wbar := by
  rw [trapTC_sub_trapTB, onTimeCarUsers_def, ← B.demand_div_arrivalRate]; ring

lemma trap_transitUsers_eq (B : Bottleneck) (wbar : ℝ) :
    (B.arrivalRate - B.capacity) * (trapTC B wbar - trapTB B wbar) = transitUsers B wbar := by
  obtain ⟨_, _, hlam, _, _, _⟩ := bottleneck_ne_zero B
  rw [trapTC_sub_trapTB, transitUsers_def, ← B.demand_div_arrivalRate]
  field_simp

lemma trapWait_nonneg (B : Bottleneck) (wbar t : ℝ) : 0 ≤ trapWait B wbar t := by
  rw [trapWait_def]; exact le_max_left _ _

lemma trapWait_early (B : Bottleneck) {wbar t : ℝ} (hw : wbar ≤ B.maxWaitNoOutside)
    (ht : t ∈ Set.Icc (trapTA B wbar) (trapTB B wbar)) :
    trapWait B wbar t = wbar - B.earlyPenalty * (trapTB B wbar - t) := by
  have hleC : t ≤ trapTC B wbar := ht.2.trans (trapTB_le_trapTC B hw)
  rw [trapWait_def, max_eq_left (sub_nonneg.mpr ht.2), max_eq_right (sub_nonpos.mpr hleC),
    mul_zero, sub_zero]
  have hge : 0 ≤ wbar - B.earlyPenalty * (trapTB B wbar - t) := by
    have hmul : B.earlyPenalty * (trapTB B wbar - trapTA B wbar) = wbar := by
      have he : B.earlyPenalty ≠ 0 := B.hEarly_pos.ne'
      rw [trapTA_def]; field_simp; ring
    have := mul_nonneg B.hEarly_pos.le (sub_nonneg.mpr ht.1)
    linarith
  exact max_eq_right hge

lemma trapWait_mid (B : Bottleneck) {wbar t : ℝ} (hw : 0 ≤ wbar)
    (ht : t ∈ Set.Icc (trapTB B wbar) (trapTC B wbar)) :
    trapWait B wbar t = wbar := by
  rw [trapWait_def, max_eq_right (sub_nonpos.mpr ht.1), max_eq_right (sub_nonpos.mpr ht.2),
    mul_zero, mul_zero, sub_zero, sub_zero, max_eq_right hw]

lemma trapWait_late (B : Bottleneck) {wbar t : ℝ} (hw : wbar ≤ B.maxWaitNoOutside)
    (ht : t ∈ Set.Icc (trapTC B wbar) (trapTD B wbar)) :
    trapWait B wbar t = wbar - B.latePenalty * (t - trapTC B wbar) := by
  have hgeB : trapTB B wbar ≤ t := (trapTB_le_trapTC B hw).trans ht.1
  rw [trapWait_def, max_eq_right (sub_nonpos.mpr hgeB), max_eq_left (sub_nonneg.mpr ht.1),
    mul_zero, sub_zero]
  have hge : 0 ≤ wbar - B.latePenalty * (t - trapTC B wbar) := by
    have hmul : B.latePenalty * (trapTD B wbar - trapTC B wbar) = wbar := by
      have hL : B.latePenalty ≠ 0 := B.hLate_pos.ne'
      rw [trapTD_def]; field_simp; ring
    have := mul_nonneg B.hLate_pos.le (sub_nonneg.mpr ht.2)
    linarith
  exact max_eq_right hge

lemma trapWait_start (B : Bottleneck) {wbar : ℝ} (hw0 : 0 ≤ wbar)
    (hw1 : wbar ≤ B.maxWaitNoOutside) :
    trapWait B wbar (trapTA B wbar) = 0 := by
  have hle : trapTA B wbar ≤ trapTB B wbar := by
    rw [trapTA_def]; linarith [div_nonneg hw0 B.hEarly_pos.le]
  have he : B.earlyPenalty ≠ 0 := B.hEarly_pos.ne'
  rw [trapWait_early B hw1 ⟨le_rfl, hle⟩, trapTA_def]; field_simp; ring

lemma trapWait_end (B : Bottleneck) {wbar : ℝ} (hw0 : 0 ≤ wbar)
    (hw1 : wbar ≤ B.maxWaitNoOutside) :
    trapWait B wbar (trapTD B wbar) = 0 := by
  have hle : trapTC B wbar ≤ trapTD B wbar := by
    rw [trapTD_def]; linarith [div_nonneg hw0 B.hLate_pos.le]
  have hL : B.latePenalty ≠ 0 := B.hLate_pos.ne'
  rw [trapWait_late B hw1 ⟨hle, le_rfl⟩, trapTD_def]; field_simp; ring

/-- Explicit trapezoidal equilibrium `BottleneckTolledEq B` induced by a static toll `τ` in
the mixed-mode range `max 0 (z_T - z_C - T_C) ≤ τ ≤ z_T - z_C`, with peak waiting time
`wbar = z_T - z_C - τ`. -/
noncomputable def staticTollEq (B : Bottleneck) (τ : ℝ) (hc : B.IsCongested)
    (hτ_lo : max 0 (B.costDiff - B.maxWaitNoOutside) ≤ τ) (hτ_hi : τ ≤ B.costDiff) :
    BottleneckTolledEq B where
  wait := trapWait B (B.costDiff - τ)
  toll := fun _ ↦ τ
  tA := trapTA B (B.costDiff - τ)
  tB := trapTB B (B.costDiff - τ)
  tC := trapTC B (B.costDiff - τ)
  tD := trapTD B (B.costDiff - τ)
  peakCost := B.costDiff
  htA_le_t₁ := trapTA_le_t₁ B hc (sub_nonneg.mpr hτ_hi)
  ht₁_le_tB := t₁_le_trapTB B (sub_nonneg.mpr hτ_hi)
  htB_le_tC := trapTB_le_trapTC B (by linarith [le_trans (le_max_right _ _) hτ_lo])
  htC_le_t₂ := trapTC_le_t₂ B (sub_nonneg.mpr hτ_hi)
  ht₂_le_tD := t₂_le_trapTD B hc (sub_nonneg.mpr hτ_hi)
  hPeak_le := le_rfl
  hPeak_eq_of_lt := fun _ ↦ rfl
  hWait_nonneg := fun u _ ↦ trapWait_nonneg B (B.costDiff - τ) u
  hToll_nonneg := fun _ _ ↦ le_trans (le_max_left _ _) hτ_lo
  hSum_early := fun u hu ↦ by
    have hw : B.costDiff - τ ≤ B.maxWaitNoOutside := by
      linarith [le_trans (le_max_right _ _) hτ_lo]
    rw [trapWait_early B hw hu]; ring
  hSum_mid := fun u hu ↦ by
    rw [trapWait_mid B (sub_nonneg.mpr hτ_hi) hu]; ring
  hSum_late := fun u hu ↦ by
    have hw : B.costDiff - τ ≤ B.maxWaitNoOutside := by
      linarith [le_trans (le_max_right _ _) hτ_lo]
    rw [trapWait_late B hw hu]; ring
  hMass_early := trap_mass_early B (B.costDiff - τ)
  hMass_late := trap_mass_late B (B.costDiff - τ)
  hToll_int := intervalIntegrable_const

/-- Integral revenue of the trapezoidal static-toll equilibrium equals
`τ * (Λ - N_T(z_T - z_C - τ))`. -/
lemma staticTollEq_revenue (B : Bottleneck) (τ : ℝ) (hc : B.IsCongested)
    (hτ_lo : max 0 (B.costDiff - B.maxWaitNoOutside) ≤ τ) (hτ_hi : τ ≤ B.costDiff) :
    (staticTollEq B τ hc hτ_lo hτ_hi).revenue =
      τ * (B.totalDemand - transitUsers B (B.costDiff - τ)) := by
  rw [BottleneckTolledEq.revenue_def]
  dsimp [staticTollEq]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  set wbar := B.costDiff - τ
  have hlen : trapTD B wbar - trapTA B wbar =
      (trapTB B wbar - trapTA B wbar) + (trapTC B wbar - trapTB B wbar) +
        (trapTD B wbar - trapTC B wbar) := by ring
  have hcap : B.capacity * (trapTD B wbar - trapTA B wbar) =
      B.totalDemand - transitUsers B wbar := by
    rw [hlen, mul_add, mul_add, trap_earlyUsers_eq, trap_onTimeCarUsers_eq, trap_lateUsers_eq]
    linarith [user_counts_sum B wbar]
  calc (trapTD B wbar - trapTA B wbar) * (B.capacity * τ)
      = τ * (B.capacity * (trapTD B wbar - trapTA B wbar)) := by ring
    _ = τ * (B.totalDemand - transitUsers B wbar) := by rw [hcap]

/-- Two-mode untolled equilibrium (`prop:user-eq-two-modes`): when `μ < λ` and
`0 ≤ z_T - z_C < T_C`, there exists an untolled trapezoidal equilibrium whose early car, late
car, on-time car, and transit user counts match `N_e`, `N_L`, `N_o`, `N_T`, with `N_o` and `N_T`
strictly decreasing in the cost difference `z_T - z_C`. -/
theorem two_mode_equilibrium (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) (hlt : B.costDiff < B.maxWaitNoOutside) :
    ∃ E : BottleneckTolledEq B,
      E.toll = (fun _ ↦ 0) ∧
      E.tB < E.tC ∧
      B.capacity * (E.tB - E.tA) = earlyUsers B B.costDiff ∧
      B.capacity * (E.tD - E.tC) = lateUsers B B.costDiff ∧
      B.capacity * (E.tC - E.tB) = onTimeCarUsers B B.costDiff ∧
      (B.arrivalRate - B.capacity) * (E.tC - E.tB) = transitUsers B B.costDiff ∧
      E.wait E.tA = 0 ∧
      E.wait E.tD = 0 ∧
      (∀ t ∈ Set.Icc E.tB E.tC, E.wait t = B.costDiff) ∧
      StrictAnti (onTimeCarUsers B) ∧
      StrictAnti (transitUsers B) := by
  have h0_lo : max 0 (B.costDiff - B.maxWaitNoOutside) ≤ 0 := max_le le_rfl (by linarith)
  refine ⟨staticTollEq B 0 hc h0_lo hdiff, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    onTimeCarUsers_strictAnti B, transitUsers_strictAnti B hc⟩
  · dsimp [staticTollEq]; rw [sub_zero]; exact trapTB_lt_trapTC B hlt
  · dsimp [staticTollEq]; rw [sub_zero]; exact trap_earlyUsers_eq B B.costDiff
  · dsimp [staticTollEq]; rw [sub_zero]; exact trap_lateUsers_eq B B.costDiff
  · dsimp [staticTollEq]; rw [sub_zero]; exact trap_onTimeCarUsers_eq B B.costDiff
  · dsimp [staticTollEq]; rw [sub_zero]; exact trap_transitUsers_eq B B.costDiff
  · dsimp [staticTollEq]; rw [sub_zero]; exact trapWait_start B hdiff hlt.le
  · dsimp [staticTollEq]; rw [sub_zero]; exact trapWait_end B hdiff hlt.le
  · intro t ht
    dsimp [staticTollEq] at ht ⊢
    rw [sub_zero] at ht ⊢
    exact trapWait_mid B hdiff ht

/-! ### Revenue-Optimal Static Tolls -/

/-- Full static toll revenue `R(τ)` for a congested bottleneck with `z_T ≥ z_C`:
all users take transit if `τ > z_T - z_C`, all users drive if `τ < z_T - z_C - T_C`,
and the mixed-mode equilibrium applies on `[z_T - z_C - T_C, z_T - z_C]`. -/
noncomputable def staticRevenue (B : Bottleneck) (τ : ℝ) : ℝ :=
  if B.costDiff < τ then 0
  else if τ < B.costDiff - B.maxWaitNoOutside then τ * B.totalDemand
  else τ * (B.totalDemand - transitUsers B (B.costDiff - τ))

lemma staticRevenue_def (B : Bottleneck) (τ : ℝ) :
    staticRevenue B τ =
      if B.costDiff < τ then 0
      else if τ < B.costDiff - B.maxWaitNoOutside then τ * B.totalDemand
      else τ * (B.totalDemand - transitUsers B (B.costDiff - τ)) := by rfl

lemma staticRevenue_of_gt (B : Bottleneck) {τ : ℝ} (h : B.costDiff < τ) :
    staticRevenue B τ = 0 := by
  rw [staticRevenue_def]; split_ifs; rfl

lemma staticRevenue_of_lt_allCar (B : Bottleneck) {τ : ℝ}
    (h : τ < B.costDiff - B.maxWaitNoOutside) :
    staticRevenue B τ = τ * B.totalDemand := by
  rw [staticRevenue_def]; split_ifs <;> first | rfl | linarith [B.maxWaitNoOutside_pos]

lemma staticRevenue_of_mem (B : Bottleneck) {τ : ℝ}
    (hlo : B.costDiff - B.maxWaitNoOutside ≤ τ) (hhi : τ ≤ B.costDiff) :
    staticRevenue B τ = τ * (B.totalDemand - transitUsers B (B.costDiff - τ)) := by
  rw [staticRevenue_def]; split_ifs <;> first | rfl | linarith

/-- Quadratic revenue formula (`eq:rev-opt-static-bottleneck`) on the mixed-mode interval
`z_T - z_C - T_C ≤ τ ≤ z_T - z_C`. -/
lemma staticRevenue_eq_quadratic (B : Bottleneck) {τ : ℝ}
    (hlo : B.costDiff - B.maxWaitNoOutside ≤ τ) (hhi : τ ≤ B.costDiff) :
    staticRevenue B τ =
      B.capacity * τ *
        (B.totalDemand / B.arrivalRate +
          (B.costDiff - τ) * (B.earlyPenalty + B.latePenalty) /
            (B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate)) := by
  obtain ⟨hD, hμ, hlam, he, hL, heL⟩ := bottleneck_ne_zero B
  rw [staticRevenue_of_mem B hlo hhi, transitUsers_def, Bottleneck.maxWaitNoOutside_def]
  field_simp; ring

/-- Consistency between `staticRevenue B τ` and the integral equilibrium revenue of
`staticTollEq`. -/
lemma staticRevenue_eq_staticTollEq_revenue (B : Bottleneck) (τ : ℝ) (hc : B.IsCongested)
    (hτ_lo : max 0 (B.costDiff - B.maxWaitNoOutside) ≤ τ) (hτ_hi : τ ≤ B.costDiff) :
    staticRevenue B τ = (staticTollEq B τ hc hτ_lo hτ_hi).revenue := by
  rw [staticRevenue_of_mem B (le_trans (le_max_right _ _) hτ_lo) hτ_hi,
    staticTollEq_revenue B τ hc hτ_lo hτ_hi]

/-- Revenue-optimal static toll `τ_s*` (`eq:optimal-static-toll`). -/
noncomputable def optStaticToll (B : Bottleneck) : ℝ :=
  if B.staticLowerThreshold ≤ B.costDiff then
    max (B.costDiff / 2 + B.staticLowerThreshold / 2) (B.costDiff - B.maxWaitNoOutside)
  else
    B.costDiff

lemma optStaticToll_def (B : Bottleneck) :
    optStaticToll B =
      if B.staticLowerThreshold ≤ B.costDiff then
        max (B.costDiff / 2 + B.staticLowerThreshold / 2) (B.costDiff - B.maxWaitNoOutside)
      else
        B.costDiff := by rfl

lemma optStaticToll_bounds (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff) :
    max 0 (B.costDiff - B.maxWaitNoOutside) ≤ optStaticToll B ∧
      optStaticToll B ≤ B.costDiff := by
  have hthr := B.staticLowerThreshold_pos hc
  have hTC := B.maxWaitNoOutside_pos
  rw [optStaticToll_def]
  split_ifs with h
  · exact ⟨max_le (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _),
      max_le (by linarith) (by linarith)⟩
  · exact ⟨max_le hdiff (by linarith), le_rfl⟩

lemma optStaticToll_nonneg (B : Bottleneck) (hc : B.IsCongested) (hdiff : 0 ≤ B.costDiff) :
    0 ≤ optStaticToll B :=
  le_trans (le_max_left _ _) (optStaticToll_bounds B hc hdiff).1

/-- Completing-the-square identity for the mixed-mode static revenue quadratic around its
unconstrained peak `(z_T - z_C + staticLowerThreshold) / 2`. -/
private lemma staticRevenue_completed_square (B : Bottleneck) (hc : B.IsCongested) {τ : ℝ}
    (hlo : B.costDiff - B.maxWaitNoOutside ≤ τ) (hhi : τ ≤ B.costDiff) :
    let a := B.capacity * (B.earlyPenalty + B.latePenalty) /
        (B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate)
    let τ₀ := B.costDiff / 2 + B.staticLowerThreshold / 2
    staticRevenue B τ = a * (τ₀ ^ 2 - (τ - τ₀) ^ 2) := by
  intro a τ₀
  obtain ⟨_, hμ, hlam, he, hL, heL⟩ := bottleneck_ne_zero B
  have hsub : B.arrivalRate - B.capacity ≠ 0 :=
    (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
  rw [staticRevenue_eq_quadratic B hlo hhi]
  dsimp [a, τ₀]
  rw [Bottleneck.staticLowerThreshold_def]
  field_simp; ring

private lemma staticQuadCoeff_pos (B : Bottleneck) (hc : B.IsCongested) :
    0 < B.capacity * (B.earlyPenalty + B.latePenalty) /
      (B.earlyPenalty * B.latePenalty) * (1 - B.capacity / B.arrivalRate) := by
  have hratio : 0 < 1 - B.capacity / B.arrivalRate := by
    rw [← Bottleneck.capacityRatio_def]; exact B.one_sub_capacityRatio_pos hc
  exact mul_pos (div_pos (mul_pos B.hCapacity_pos B.early_add_late_pos)
    (mul_pos B.hEarly_pos B.hLate_pos)) hratio

/-- Optimality of `optStaticToll B` over the mixed-mode interval
`[z_T - z_C - T_C, z_T - z_C]`. -/
private lemma staticRevenue_le_opt_of_mem (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) {τ : ℝ}
    (hlo : B.costDiff - B.maxWaitNoOutside ≤ τ) (hhi : τ ≤ B.costDiff) :
    staticRevenue B τ ≤ staticRevenue B (optStaticToll B) := by
  have hopt_b := optStaticToll_bounds B hc hdiff
  have hopt_lo : B.costDiff - B.maxWaitNoOutside ≤ optStaticToll B :=
    le_trans (le_max_right _ _) hopt_b.1
  rw [staticRevenue_completed_square B hc hlo hhi,
    staticRevenue_completed_square B hc hopt_lo hopt_b.2]
  have ha := staticQuadCoeff_pos B hc
  set τ₀ := B.costDiff / 2 + B.staticLowerThreshold / 2 with hτ₀
  suffices hsq : (optStaticToll B - τ₀) ^ 2 ≤ (τ - τ₀) ^ 2 by nlinarith
  rw [optStaticToll_def]
  split_ifs with h
  · by_cases hmid : B.costDiff - B.maxWaitNoOutside ≤ τ₀
    · rw [max_eq_left hmid, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · push Not at hmid
      rw [max_eq_right hmid.le]
      have h1 : 0 ≤ B.costDiff - B.maxWaitNoOutside - τ₀ := by linarith
      have h2 : B.costDiff - B.maxWaitNoOutside - τ₀ ≤ τ - τ₀ := by linarith
      nlinarith
  · push Not at h
    have h1 : 0 ≤ τ₀ - B.costDiff := by linarith [hτ₀]
    have h2 : τ₀ - B.costDiff ≤ τ₀ - τ := by linarith
    nlinarith

/-- Revenue-optimal static toll theorem (`prop:rev-opt-static-tolls`): for a congested
bottleneck with `z_T ≥ z_C`, `optStaticToll B` maximizes `staticRevenue B τ` over all static
tolls `τ` (and in particular over all nonnegative static tolls `τ ≥ 0`). -/
theorem optStaticToll_maximizes_staticRevenue (B : Bottleneck) (hc : B.IsCongested)
    (hdiff : 0 ≤ B.costDiff) (τ : ℝ) :
    staticRevenue B τ ≤ staticRevenue B (optStaticToll B) := by
  by_cases hgt : B.costDiff < τ
  · rw [staticRevenue_of_gt B hgt]
    have hopt_b := optStaticToll_bounds B hc hdiff
    have hopt_lo : B.costDiff - B.maxWaitNoOutside ≤ optStaticToll B :=
      le_trans (le_max_right _ _) hopt_b.1
    have hopt_nn : 0 ≤ optStaticToll B := le_trans (le_max_left _ _) hopt_b.1
    rw [staticRevenue_eq_quadratic B hopt_lo hopt_b.2]
    have h1 := mul_nonneg B.hCapacity_pos.le hopt_nn
    have h2 := div_nonneg B.hDemand_pos.le B.arrivalRate_pos.le
    have hratio : 0 ≤ 1 - B.capacity / B.arrivalRate := by
      rw [← Bottleneck.capacityRatio_def]; exact (B.one_sub_capacityRatio_pos hc).le
    have h3 := mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hopt_b.2)
      B.early_add_late_pos.le) (mul_nonneg B.hEarly_pos.le B.hLate_pos.le)) hratio
    exact mul_nonneg h1 (add_nonneg h2 h3)
  · push Not at hgt
    by_cases hlt : τ < B.costDiff - B.maxWaitNoOutside
    · rw [staticRevenue_of_lt_allCar B hlt]
      have hbd_le : B.costDiff - B.maxWaitNoOutside ≤ B.costDiff := by
        linarith [B.maxWaitNoOutside_pos]
      have hstep1 := mul_le_mul_of_nonneg_right hlt.le B.hDemand_pos.le
      have hbd_eq : (B.costDiff - B.maxWaitNoOutside) * B.totalDemand =
          staticRevenue B (B.costDiff - B.maxWaitNoOutside) := by
        rw [staticRevenue_of_mem B le_rfl hbd_le, transitUsers_def]
        have hTC : B.maxWaitNoOutside ≠ 0 := B.maxWaitNoOutside_pos.ne'
        have hsub : B.costDiff - (B.costDiff - B.maxWaitNoOutside) = B.maxWaitNoOutside := by ring
        rw [hsub, div_self hTC, sub_self, zero_mul, zero_mul, sub_zero]
      rw [hbd_eq] at hstep1
      exact hstep1.trans (staticRevenue_le_opt_of_mem B hc hdiff le_rfl hbd_le)
    · push Not at hlt
      exact staticRevenue_le_opt_of_mem B hc hdiff hlt hgt

/-! ### Three-Regime Closed-Form Static Optimal Revenue -/

/-- Regime (i) (`z_T - z_C < staticLowerThreshold`): `τ_s* = z_T - z_C` and
`R(τ_s*) = (z_T - z_C) Λ (μ / λ)`. -/
theorem staticRevenue_opt_regime_one (B : Bottleneck)
    (hlt : B.costDiff < B.staticLowerThreshold) :
    staticRevenue B (optStaticToll B) =
      B.costDiff * B.totalDemand * (B.capacity / B.arrivalRate) := by
  have hopt : optStaticToll B = B.costDiff := by
    rw [optStaticToll_def]; split_ifs <;> first | rfl | linarith
  rw [hopt, staticRevenue_of_mem B (by linarith [B.maxWaitNoOutside_pos]) le_rfl,
    sub_self, transitUsers_def, zero_div, sub_zero, one_mul]
  ring

/-- Regime (ii) (`staticLowerThreshold ≤ z_T - z_C ≤ staticUpperThreshold`): interior static
toll `τ_s* = (z_T - z_C + staticLowerThreshold) / 2` and quadratic optimal revenue
(Appendix C.1, `apdx:rev-comp-stativ-v-dynamic`). -/
theorem staticRevenue_opt_regime_two (B : Bottleneck) (hc : B.IsCongested)
    (hlo : B.staticLowerThreshold ≤ B.costDiff) (hhi : B.costDiff ≤ B.staticUpperThreshold) :
    staticRevenue B (optStaticToll B) =
      B.capacity * B.earlyPenalty * B.latePenalty /
          (4 * (B.earlyPenalty + B.latePenalty) * (1 - B.capacity / B.arrivalRate)) *
        (B.totalDemand / B.arrivalRate +
          (B.earlyPenalty + B.latePenalty) / (B.earlyPenalty * B.latePenalty) *
            (1 - B.capacity / B.arrivalRate) * B.costDiff) ^ 2 := by
  obtain ⟨_, hμ, hlam, he, hL, heL⟩ := bottleneck_ne_zero B
  have hup := B.staticUpperThreshold_eq hc
  have hmid : B.costDiff - B.maxWaitNoOutside ≤
      B.costDiff / 2 + B.staticLowerThreshold / 2 := by linarith
  have hopt : optStaticToll B = B.costDiff / 2 + B.staticLowerThreshold / 2 := by
    rw [optStaticToll_def]; split_ifs; exact max_eq_left hmid
  have hdiff : 0 ≤ B.costDiff := (B.staticLowerThreshold_pos hc).le.trans hlo
  have hopt_b := optStaticToll_bounds B hc hdiff
  rw [staticRevenue_completed_square B hc (le_trans (le_max_right _ _) hopt_b.1) hopt_b.2,
    hopt, sub_self, zero_pow two_ne_zero, sub_zero, Bottleneck.staticLowerThreshold_def]
  have hsub : B.arrivalRate - B.capacity ≠ 0 :=
    (sub_pos.mpr (B.isCongested_iff.mp hc)).ne'
  have hratio : 1 - B.capacity / B.arrivalRate ≠ 0 := by
    rw [← Bottleneck.capacityRatio_def]; exact (B.one_sub_capacityRatio_pos hc).ne'
  field_simp; ring

/-- Regime (iii) (`staticUpperThreshold < z_T - z_C`): all-car static toll
`τ_s* = z_T - z_C - T_C` and `R(τ_s*) = (z_T - z_C) Λ - Λ² e L / (μ (e + L))`. -/
theorem staticRevenue_opt_regime_three (B : Bottleneck) (hc : B.IsCongested)
    (hgt : B.staticUpperThreshold < B.costDiff) :
    staticRevenue B (optStaticToll B) =
      B.costDiff * B.totalDemand -
        B.totalDemand ^ 2 * B.earlyPenalty * B.latePenalty /
          (B.capacity * (B.earlyPenalty + B.latePenalty)) := by
  obtain ⟨_, hμ, _, _, _, heL⟩ := bottleneck_ne_zero B
  have hup := B.staticUpperThreshold_eq hc
  have hlo : B.staticLowerThreshold ≤ B.costDiff := by linarith [B.maxWaitNoOutside_pos]
  have hmid : B.costDiff / 2 + B.staticLowerThreshold / 2 ≤
      B.costDiff - B.maxWaitNoOutside := by linarith
  have hopt : optStaticToll B = B.costDiff - B.maxWaitNoOutside := by
    rw [optStaticToll_def]; split_ifs; exact max_eq_right hmid
  have hbd_le : B.costDiff - B.maxWaitNoOutside ≤ B.costDiff := by
    linarith [B.maxWaitNoOutside_pos]
  rw [hopt, staticRevenue_of_mem B le_rfl hbd_le, transitUsers_def]
  have hTC : B.maxWaitNoOutside ≠ 0 := B.maxWaitNoOutside_pos.ne'
  have hsub : B.costDiff - (B.costDiff - B.maxWaitNoOutside) = B.maxWaitNoOutside := by ring
  rw [hsub, div_self hTC, sub_self, zero_mul, zero_mul, sub_zero, Bottleneck.maxWaitNoOutside_def]
  field_simp

/-! ### Non-Congested Bottleneck Remark -/

/-- Non-congested regime (`λ ≤ μ`): under the uniform toll `τ = z_T - z_C`, all users cross at
their desired times with zero waiting delay, achieving crossing-time and desired-time revenue
`(z_T - z_C) Λ` and equilibrium user optimality. -/
theorem nonCongested_uniform_toll (B : Bottleneck)
    (hnc : B.arrivalRate ≤ B.capacity) :
    B.revenueCrossing (fun _ ↦ B.costDiff) B.t₁ B.t₂ = B.costDiff * B.totalDemand ∧
      B.revenueDesired (fun _ ↦ 1) id (fun _ ↦ B.costDiff) = B.costDiff * B.totalDemand ∧
      ∀ tStar s : ℝ,
        B.normUserCost (fun _ ↦ 0) (fun _ ↦ B.costDiff) tStar tStar ≤
          B.normUserCost (fun _ ↦ 0) (fun _ ↦ B.costDiff) s tStar ∧
        B.normUserCost (fun _ ↦ 0) (fun _ ↦ B.costDiff) tStar tStar = B.transitCost := by
  have hcross : B.revenueCrossing (fun _ ↦ B.costDiff) B.t₁ B.t₂ =
      B.costDiff * B.totalDemand := by
    rw [Bottleneck.revenueCrossing_def, min_eq_right hnc, intervalIntegral.integral_const,
      smul_eq_mul]
    calc (B.t₂ - B.t₁) * (B.arrivalRate * B.costDiff)
        = B.costDiff * (B.arrivalRate * B.rushDuration) := by
          rw [Bottleneck.rushDuration_def]; ring
      _ = B.costDiff * B.totalDemand := by rw [B.arrivalRate_mul_rushDuration]
  have hdes : B.revenueDesired (fun _ ↦ 1) id (fun _ ↦ B.costDiff) =
      B.costDiff * B.totalDemand := by
    rw [Bottleneck.revenueDesired_def]
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul]
    calc (B.t₂ - B.t₁) * (B.arrivalRate * B.costDiff)
        = B.costDiff * (B.arrivalRate * B.rushDuration) := by
          rw [Bottleneck.rushDuration_def]; ring
      _ = B.costDiff * B.totalDemand := by rw [B.arrivalRate_mul_rushDuration]
  refine ⟨hcross, hdes, fun tStar s ↦ ⟨?_, ?_⟩⟩
  · rw [Bottleneck.normUserCost_eq_add_scheduleDelay, Bottleneck.normUserCost_eq_add_scheduleDelay,
      Bottleneck.scheduleDelay_self]
    linarith [B.scheduleDelay_nonneg s tStar]
  · rw [Bottleneck.normUserCost_eq_add_scheduleDelay, Bottleneck.scheduleDelay_self,
      Bottleneck.costDiff_def]
    ring

/-- Total system cost in the congested car-only bottleneck without an outside option, decomposed
into free-flow car cost, aggregate schedule-delay cost, and aggregate waiting-time delay cost
(`subsec:background-equilibria`, `arxiv_oct2026.tex:261-266`). -/
noncomputable def carOnlyTotalCost (B : Bottleneck) : ℝ :=
  B.carCost * B.totalDemand +
    B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) * (1 - B.capacityRatio) +
    B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity)

lemma carOnlyTotalCost_def (B : Bottleneck) :
    carOnlyTotalCost B =
      B.carCost * B.totalDemand +
        B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) * (1 - B.capacityRatio) +
        B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) := by rfl

/-- Equivalence between `carOnlyTotalCost B` and the waiting-plus-schedule-delay expression
`z_C Λ + (e L / (2 (e + L))) Λ^2 (1 / μ - 1 / λ) + Λ T_C / 2`. -/
theorem carOnlyTotalCost_eq_wait_plus_sched (B : Bottleneck) :
    carOnlyTotalCost B =
      B.carCost * B.totalDemand +
        B.schedCoeff / 2 * B.totalDemand ^ 2 * (1 / B.capacity - 1 / B.arrivalRate) +
        B.totalDemand * B.maxWaitNoOutside / 2 := by
  obtain ⟨_, hμ, hlam, _, _, _⟩ := bottleneck_ne_zero B
  rw [carOnlyTotalCost_def, Bottleneck.capacityRatio_def, B.maxWaitNoOutside_eq_mul_schedCoeff]
  field_simp

/-- Non-congested car-only regime (`λ ≤ μ`, `subsec:background-equilibria`,
`arxiv_oct2026.tex:261`): when bottleneck capacity weakly exceeds desired arrival rate, all users
cross by car at their desired times with zero waiting delay, minimizing travel cost and yielding
total system cost `z_C Λ`. -/
theorem carOnly_no_congestion_cost (B : Bottleneck) (hnc : B.arrivalRate ≤ B.capacity) :
    B.systemCostDesired (fun _ ↦ 1) id (fun _ ↦ 0) (fun _ ↦ 0) = B.carCost * B.totalDemand ∧
      (∀ tStar s : ℝ,
        B.normUserCost (fun _ ↦ 0) (fun _ ↦ 0) tStar tStar ≤
          B.normUserCost (fun _ ↦ 0) (fun _ ↦ 0) s tStar) ∧
      (∫ _ in B.t₁..B.t₂, min B.capacity B.arrivalRate) = B.totalDemand := by
  refine ⟨?_, fun tStar s ↦ ?_, ?_⟩
  · rw [Bottleneck.systemCostDesired_def]
    simp only [id_eq, sub_zero, one_mul, sub_self, zero_mul, add_zero,
      Bottleneck.normUserCost_eq_add_scheduleDelay, Bottleneck.scheduleDelay_self,
      intervalIntegral.integral_const, smul_eq_mul]
    calc (B.t₂ - B.t₁) * (B.arrivalRate * B.carCost)
        = B.carCost * (B.arrivalRate * B.rushDuration) := by
          rw [Bottleneck.rushDuration_def]; ring
      _ = B.carCost * B.totalDemand := by rw [B.arrivalRate_mul_rushDuration]
  · rw [Bottleneck.normUserCost_eq_add_scheduleDelay, Bottleneck.normUserCost_eq_add_scheduleDelay,
      Bottleneck.scheduleDelay_self]
    linarith [B.scheduleDelay_nonneg s tStar]
  · rw [min_eq_right hnc, intervalIntegral.integral_const, smul_eq_mul,
      ← Bottleneck.rushDuration_def, mul_comm, B.arrivalRate_mul_rushDuration]

/-- All-transit regime (`z_T < z_C`, `sec:revenue-optimal-tolling-classical-bottleneck`,
`arxiv_oct2026.tex:506`): when public transit is strictly cheaper than free-flow driving, any
nonnegative static toll `τ ≥ 0` satisfies `z_T - z_C < τ` and yields zero static toll revenue,
and desired-time system cost with all transit (`x_C = 0`) equals `z_T Λ`. -/
theorem allTransit_of_transitCost_lt_carCost (B : Bottleneck) (hlt : B.costDiff < 0)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    staticRevenue B τ = 0 ∧
      B.systemCostDesired (fun _ ↦ 0) id (fun _ ↦ 0) (fun _ ↦ τ) =
        B.transitCost * B.totalDemand := by
  refine ⟨staticRevenue_of_gt B (lt_of_lt_of_le hlt hτ), ?_⟩
  rw [Bottleneck.systemCostDesired_def]
  simp only [zero_mul, sub_zero, one_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul]
  calc (B.t₂ - B.t₁) * (B.arrivalRate * B.transitCost)
      = B.transitCost * (B.arrivalRate * B.rushDuration) := by
        rw [Bottleneck.rushDuration_def]; ring
    _ = B.transitCost * B.totalDemand := by rw [B.arrivalRate_mul_rushDuration]

end Papers.arxiv_2602_21495

end
