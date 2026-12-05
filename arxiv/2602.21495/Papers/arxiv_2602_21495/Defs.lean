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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Vickrey's Bottleneck Model with an Outside Option

This module defines the mathematical objects of Vickrey's bottleneck model with a public-transit
outside option: travel-cost functions, equilibrium schedules with waiting times and time-varying
tolls, integral revenue and total system cost metrics, and threshold quantities governing
static and dynamic revenue-optimal tolling policies.

## Main declarations
- `Papers.arxiv_2602_21495.Bottleneck`: Vickrey's bottleneck model with a transit outside option
  (desired crossing window `[t₁, t₂]`, demand `Λ`, capacity `μ`, normalized schedule delay
  penalties `e, L`, free-flow car cost `zC`, and transit cost `zT`).
- `Papers.arxiv_2602_21495.Bottleneck.userCost`,
  `Papers.arxiv_2602_21495.Bottleneck.normUserCost`: unnormalized and waiting-penalty-normalized
  car travel costs (equations `eq:userCost` and `eq:userCostNormalized`).
- `Papers.arxiv_2602_21495.Bottleneck.maxWaitNoOutside`: peak waiting time
  `T_C = Λ e L / (μ (e + L))` in the car-only congested bottleneck.
- `Papers.arxiv_2602_21495.Bottleneck.revenueDesired`,
  `Papers.arxiv_2602_21495.Bottleneck.revenueCrossing`,
  `Papers.arxiv_2602_21495.Bottleneck.systemCostDesired`: integral revenue and total system
  cost definitions (Section 2.3, `subsec:perf-metrics`).
- `Papers.arxiv_2602_21495.BottleneckTolledEq`: admissible tolled equilibrium schedule on
  `[tA, tD]` with middle plateau `[tB, tC]`, verifying user cost minimization and mass
  conservation, together with integral revenue `revenue`.
- `Papers.arxiv_2602_21495.bayBridgeInstance`: non-degenerate calibrated SF–Oakland Bay Bridge
  witness (Table `tab:calibration_summary-bottleneck`).

## Source correspondence
Formalizes Sections 2.1 and 2.3 (`subsec:preliminaries-model`, `subsec:perf-metrics`,
`arxiv_oct2026.tex:189-391`) of `arXiv:2602.21495v3`.
-/

public section

namespace Papers.arxiv_2602_21495

open MeasureTheory

/-- Parameters of Vickrey's bottleneck model with a public-transit outside option.
Users' desired bottleneck crossing times are uniformly distributed over `[t₁, t₂]` with
total mass `Λ > 0` and desired arrival rate `λ = Λ / (t₂ - t₁)`. Car trips traverse a
bottleneck of capacity `μ > 0` with normalized early/late schedule-delay penalties `e, L > 0`
(`e < 1` reflecting `0 < c_e < c_W`) and free-flow generalized cost `zC`; transit has fixed
normalized cost `zT`. -/
@[ext]
structure Bottleneck where
  /-- Start of the desired bottleneck crossing interval `[t₁, t₂]`. -/
  t₁ : ℝ
  /-- End of the desired bottleneck crossing interval `[t₁, t₂]`. -/
  t₂ : ℝ
  /-- Total mass of morning commute users `Λ`. -/
  totalDemand : ℝ
  /-- Bottleneck service rate (capacity) `μ`. -/
  capacity : ℝ
  /-- Normalized schedule-delay penalty `e = c_e / c_W` for early arrivals. -/
  earlyPenalty : ℝ
  /-- Normalized schedule-delay penalty `L = c_L / c_W` for late arrivals. -/
  latePenalty : ℝ
  /-- Normalized free-flow generalized cost `z_C` of car travel. -/
  carCost : ℝ
  /-- Normalized fixed generalized cost `z_T` of public transit. -/
  transitCost : ℝ
  /-- The desired crossing window has positive duration `t₁ < t₂`. -/
  ht_lt : t₁ < t₂
  /-- Total user demand is positive. -/
  hDemand_pos : 0 < totalDemand
  /-- Bottleneck capacity is positive. -/
  hCapacity_pos : 0 < capacity
  /-- Early schedule-delay penalty is positive. -/
  hEarly_pos : 0 < earlyPenalty
  /-- Early schedule-delay penalty is strictly below the unit waiting-time penalty (`c_e < c_W`). -/
  hEarly_lt_one : earlyPenalty < 1
  /-- Late schedule-delay penalty is positive. -/
  hLate_pos : 0 < latePenalty

namespace Bottleneck

/-- Desired arrival rate `λ = Λ / (t₂ - t₁)` during `[t₁, t₂]`. -/
noncomputable def arrivalRate (B : Bottleneck) : ℝ :=
  B.totalDemand / (B.t₂ - B.t₁)

lemma arrivalRate_def (B : Bottleneck) :
    B.arrivalRate = B.totalDemand / (B.t₂ - B.t₁) := by rfl

/-- Duration `t₂ - t₁` of the desired crossing window. -/
def rushDuration (B : Bottleneck) : ℝ :=
  B.t₂ - B.t₁

lemma rushDuration_def (B : Bottleneck) :
    B.rushDuration = B.t₂ - B.t₁ := by rfl

lemma rushDuration_pos (B : Bottleneck) : 0 < B.rushDuration := by
  rw [rushDuration_def]
  exact sub_pos.mpr B.ht_lt

lemma arrivalRate_pos (B : Bottleneck) : 0 < B.arrivalRate := by
  rw [arrivalRate_def]
  exact div_pos B.hDemand_pos (sub_pos.mpr B.ht_lt)

lemma arrivalRate_mul_rushDuration (B : Bottleneck) :
    B.arrivalRate * B.rushDuration = B.totalDemand := by
  rw [arrivalRate_def, rushDuration_def]
  exact div_mul_cancel₀ B.totalDemand (sub_pos.mpr B.ht_lt).ne'

lemma demand_div_arrivalRate (B : Bottleneck) :
    B.totalDemand / B.arrivalRate = B.rushDuration := by
  rw [arrivalRate_def, rushDuration_def, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ B.hDemand_pos.ne']

/-- Free-flow cost advantage of car over transit, `Δz = z_T - z_C`. -/
def costDiff (B : Bottleneck) : ℝ :=
  B.transitCost - B.carCost

lemma costDiff_def (B : Bottleneck) :
    B.costDiff = B.transitCost - B.carCost := by rfl

/-- Harmonic schedule-delay coefficient `e L / (e + L)`. -/
noncomputable def schedCoeff (B : Bottleneck) : ℝ :=
  B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)

lemma schedCoeff_def (B : Bottleneck) :
    B.schedCoeff = B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty) := by rfl

lemma early_add_late_pos (B : Bottleneck) : 0 < B.earlyPenalty + B.latePenalty :=
  add_pos B.hEarly_pos B.hLate_pos

lemma schedCoeff_pos (B : Bottleneck) : 0 < B.schedCoeff := by
  rw [schedCoeff_def]
  exact div_pos (mul_pos B.hEarly_pos B.hLate_pos) B.early_add_late_pos

/-- Reciprocal harmonic schedule-delay factor `(e + L) / (e L) = 1 / e + 1 / L`. -/
lemma inv_schedCoeff (B : Bottleneck) :
    B.schedCoeff⁻¹ = 1 / B.earlyPenalty + 1 / B.latePenalty := by
  rw [schedCoeff_def, inv_div]
  have he : B.earlyPenalty ≠ 0 := B.hEarly_pos.ne'
  have hL : B.latePenalty ≠ 0 := B.hLate_pos.ne'
  field_simp
  ring

/-- Maximum waiting time `T_C = Λ e L / (μ (e + L))` in the congested car-only bottleneck
without an outside option. -/
noncomputable def maxWaitNoOutside (B : Bottleneck) : ℝ :=
  B.totalDemand * B.earlyPenalty * B.latePenalty /
    (B.capacity * (B.earlyPenalty + B.latePenalty))

lemma maxWaitNoOutside_def (B : Bottleneck) :
    B.maxWaitNoOutside =
      B.totalDemand * B.earlyPenalty * B.latePenalty /
        (B.capacity * (B.earlyPenalty + B.latePenalty)) := by rfl

lemma maxWaitNoOutside_eq_mul_schedCoeff (B : Bottleneck) :
    B.maxWaitNoOutside = B.totalDemand / B.capacity * B.schedCoeff := by
  rw [maxWaitNoOutside_def, schedCoeff_def]
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  field_simp

lemma maxWaitNoOutside_pos (B : Bottleneck) : 0 < B.maxWaitNoOutside := by
  rw [maxWaitNoOutside_eq_mul_schedCoeff]
  exact mul_pos (div_pos B.hDemand_pos B.hCapacity_pos) B.schedCoeff_pos

/-- Congested regime predicate `μ < λ`, where bottleneck capacity is strictly below the
desired arrival rate. -/
def IsCongested (B : Bottleneck) : Prop :=
  B.capacity < B.arrivalRate

@[simp]
lemma isCongested_iff (B : Bottleneck) :
    B.IsCongested ↔ B.capacity < B.arrivalRate := by rfl

/-- Ratio `μ / λ` of bottleneck service rate to desired arrival rate. -/
noncomputable def capacityRatio (B : Bottleneck) : ℝ :=
  B.capacity / B.arrivalRate

lemma capacityRatio_def (B : Bottleneck) :
    B.capacityRatio = B.capacity / B.arrivalRate := by rfl

lemma capacityRatio_pos (B : Bottleneck) : 0 < B.capacityRatio := by
  rw [capacityRatio_def]
  exact div_pos B.hCapacity_pos B.arrivalRate_pos

lemma capacityRatio_lt_one (B : Bottleneck) (hc : B.IsCongested) : B.capacityRatio < 1 := by
  rw [capacityRatio_def]
  exact (div_lt_one B.arrivalRate_pos).mpr hc

lemma one_sub_capacityRatio_pos (B : Bottleneck) (hc : B.IsCongested) :
    0 < 1 - B.capacityRatio :=
  sub_pos.mpr (B.capacityRatio_lt_one hc)

/-- Unnormalized travel cost `c̃(t, t*)` for a car user with desired crossing time `t*`
crossing at time `t`, under waiting-time penalty `cW`, free-flow car cost `z̃C`, waiting
delay `w(t)`, and unnormalized toll `τ̃(t)` (equation `eq:userCost`). -/
def userCost (cW zC_raw e_raw L_raw : ℝ) (w τ_raw : ℝ → ℝ) (t tStar : ℝ) : ℝ :=
  zC_raw + cW * w t + e_raw * max (tStar - t) 0 + L_raw * max (t - tStar) 0 + τ_raw t

lemma userCost_def (cW zC_raw e_raw L_raw : ℝ) (w τ_raw : ℝ → ℝ) (t tStar : ℝ) :
    userCost cW zC_raw e_raw L_raw w τ_raw t tStar =
      zC_raw + cW * w t + e_raw * max (tStar - t) 0 + L_raw * max (t - tStar) 0 +
        τ_raw t := by rfl

/-- Normalized travel cost `c(t, t*) = z_C + w(t) + e (t* - t)_+ + L (t - t*)_+ + τ(t)`
for a car user with desired crossing time `t*` crossing at time `t` (equation
`eq:userCostNormalized`). -/
def normUserCost (B : Bottleneck) (w τ : ℝ → ℝ) (t tStar : ℝ) : ℝ :=
  B.carCost + w t + B.earlyPenalty * max (tStar - t) 0 +
    B.latePenalty * max (t - tStar) 0 + τ t

lemma normUserCost_def (B : Bottleneck) (w τ : ℝ → ℝ) (t tStar : ℝ) :
    B.normUserCost w τ t tStar =
      B.carCost + w t + B.earlyPenalty * max (tStar - t) 0 +
        B.latePenalty * max (t - tStar) 0 + τ t := by rfl

/-- Scaling equivalence between unnormalized travel cost `eq:userCost` and normalized travel
cost `eq:userCostNormalized` upon dividing by `cW > 0`. -/
lemma userCost_div_eq_normUserCost (B : Bottleneck) {cW : ℝ} (hcW : 0 < cW)
    (w τ : ℝ → ℝ) (t tStar : ℝ) :
    userCost cW (cW * B.carCost) (cW * B.earlyPenalty) (cW * B.latePenalty)
      w (fun s ↦ cW * τ s) t tStar / cW = B.normUserCost w τ t tStar := by
  rw [userCost_def, normUserCost_def]
  have hcW_ne : cW ≠ 0 := hcW.ne'
  field_simp

/-- Normalized schedule delay cost `e (t* - t)_+ + L (t - t*)_+` for crossing at `t` with
desired time `t*`. -/
def scheduleDelay (B : Bottleneck) (t tStar : ℝ) : ℝ :=
  B.earlyPenalty * max (tStar - t) 0 + B.latePenalty * max (t - tStar) 0

lemma scheduleDelay_def (B : Bottleneck) (t tStar : ℝ) :
    B.scheduleDelay t tStar =
      B.earlyPenalty * max (tStar - t) 0 + B.latePenalty * max (t - tStar) 0 := by rfl

lemma normUserCost_eq_add_scheduleDelay (B : Bottleneck) (w τ : ℝ → ℝ) (t tStar : ℝ) :
    B.normUserCost w τ t tStar = B.carCost + w t + B.scheduleDelay t tStar + τ t := by
  rw [normUserCost_def, scheduleDelay_def]
  ring

lemma scheduleDelay_early (B : Bottleneck) {t tStar : ℝ} (h : t ≤ tStar) :
    B.scheduleDelay t tStar = B.earlyPenalty * (tStar - t) := by
  rw [scheduleDelay_def, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
  ring

lemma scheduleDelay_late (B : Bottleneck) {t tStar : ℝ} (h : tStar ≤ t) :
    B.scheduleDelay t tStar = B.latePenalty * (t - tStar) := by
  rw [scheduleDelay_def, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
  ring

@[simp]
lemma scheduleDelay_self (B : Bottleneck) (t : ℝ) :
    B.scheduleDelay t t = 0 := by
  rw [scheduleDelay_def, sub_self, max_self]
  ring

lemma scheduleDelay_nonneg (B : Bottleneck) (t tStar : ℝ) :
    0 ≤ B.scheduleDelay t tStar := by
  rw [scheduleDelay_def]
  exact add_nonneg (mul_nonneg B.hEarly_pos.le (le_max_right _ _))
    (mul_nonneg B.hLate_pos.le (le_max_right _ _))

/-- Cumulative toll revenue in desired-time coordinates `t*` (Section 2.3, `subsec:perf-metrics`,
`arxiv_oct2026.tex:380`): `R = ∫_{t₁}^{t₂} λ · x_C(t*) · τ(t(t*)) dt*`. -/
noncomputable def revenueDesired (B : Bottleneck) (xC crossTime τ : ℝ → ℝ) : ℝ :=
  ∫ tStar in B.t₁..B.t₂, B.arrivalRate * xC tStar * τ (crossTime tStar)

lemma revenueDesired_def (B : Bottleneck) (xC crossTime τ : ℝ → ℝ) :
    B.revenueDesired xC crossTime τ =
      ∫ tStar in B.t₁..B.t₂, B.arrivalRate * xC tStar * τ (crossTime tStar) := by rfl

/-- Cumulative toll revenue in crossing-time coordinates `t` on `[tA, tD]`
(Section 2.3, `subsec:perf-metrics`, `arxiv_oct2026.tex:382`):
`R = ∫_{tA}^{tD} min(μ, λ) τ(t) dt`. -/
noncomputable def revenueCrossing (B : Bottleneck) (τ : ℝ → ℝ) (tA tD : ℝ) : ℝ :=
  ∫ t in tA..tD, min B.capacity B.arrivalRate * τ t

lemma revenueCrossing_def (B : Bottleneck) (τ : ℝ → ℝ) (tA tD : ℝ) :
    B.revenueCrossing τ tA tD = ∫ t in tA..tD, min B.capacity B.arrivalRate * τ t := by rfl

/-- Total system cost in desired-time coordinates `t*` (Section 2.3, `subsec:perf-metrics`,
`arxiv_oct2026.tex:384-390`):
`SC = ∫_{t₁}^{t₂} λ [ x_C(t*) (c(t(t*), t*) - τ(t(t*))) + (1 - x_C(t*)) z_T ] dt*`. -/
noncomputable def systemCostDesired (B : Bottleneck) (xC crossTime w τ : ℝ → ℝ) : ℝ :=
  ∫ tStar in B.t₁..B.t₂,
    B.arrivalRate *
      (xC tStar * (B.normUserCost w τ (crossTime tStar) tStar - τ (crossTime tStar)) +
        (1 - xC tStar) * B.transitCost)

lemma systemCostDesired_def (B : Bottleneck) (xC crossTime w τ : ℝ → ℝ) :
    B.systemCostDesired xC crossTime w τ =
      ∫ tStar in B.t₁..B.t₂,
        B.arrivalRate *
          (xC tStar * (B.normUserCost w τ (crossTime tStar) tStar - τ (crossTime tStar)) +
            (1 - xC tStar) * B.transitCost) := by rfl

/-- Threshold `Λ e L / ((λ - μ)(e + L))` separating the boundary static toll regime
`τ_s* = z_T - z_C` from the interior regime in Proposition `prop:rev-opt-static-tolls`. -/
noncomputable def staticLowerThreshold (B : Bottleneck) : ℝ :=
  B.totalDemand * B.earlyPenalty * B.latePenalty /
    ((B.arrivalRate - B.capacity) * (B.earlyPenalty + B.latePenalty))

lemma staticLowerThreshold_def (B : Bottleneck) :
    B.staticLowerThreshold =
      B.totalDemand * B.earlyPenalty * B.latePenalty /
        ((B.arrivalRate - B.capacity) * (B.earlyPenalty + B.latePenalty)) := by rfl

lemma staticLowerThreshold_pos (B : Bottleneck) (hc : B.IsCongested) :
    0 < B.staticLowerThreshold := by
  rw [staticLowerThreshold_def]
  exact div_pos (mul_pos (mul_pos B.hDemand_pos B.hEarly_pos) B.hLate_pos)
    (mul_pos (sub_pos.mpr hc) B.early_add_late_pos)

/-- Upper threshold `(Λ e L / (e + L)) (1 / (λ - μ) + 2 / μ)` separating the interior
and all-car static revenue-optimal toll regimes in Theorem `thm:rev-comp-static-v-dynamic`. -/
noncomputable def staticUpperThreshold (B : Bottleneck) : ℝ :=
  B.totalDemand * B.schedCoeff * (1 / (B.arrivalRate - B.capacity) + 2 / B.capacity)

lemma staticUpperThreshold_def (B : Bottleneck) :
    B.staticUpperThreshold =
      B.totalDemand * B.schedCoeff * (1 / (B.arrivalRate - B.capacity) + 2 / B.capacity) := by rfl

lemma staticUpperThreshold_eq (B : Bottleneck) (hc : B.IsCongested) :
    B.staticUpperThreshold = B.staticLowerThreshold + 2 * B.maxWaitNoOutside := by
  rw [staticUpperThreshold_def, staticLowerThreshold_def, maxWaitNoOutside_def, schedCoeff_def]
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr hc).ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  field_simp

/-- Threshold `(Λ e L / ((λ - μ)(e + L))) (λ / μ)` separating the two regimes of the
dynamic revenue-optimal policy in Theorem `thm:rev-opt-dynamic-tolls`. -/
noncomputable def dynamicThreshold (B : Bottleneck) : ℝ :=
  B.staticLowerThreshold * (B.arrivalRate / B.capacity)

lemma dynamicThreshold_def (B : Bottleneck) :
    B.dynamicThreshold = B.staticLowerThreshold * (B.arrivalRate / B.capacity) := by rfl

lemma dynamicThreshold_eq (B : Bottleneck) (hc : B.IsCongested) :
    B.dynamicThreshold = B.staticLowerThreshold + B.maxWaitNoOutside := by
  rw [dynamicThreshold_def, staticLowerThreshold_def, maxWaitNoOutside_def]
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr hc).ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  field_simp
  ring

lemma dynamicThreshold_eq_maxWait_div (B : Bottleneck) (hc : B.IsCongested) :
    B.dynamicThreshold = B.maxWaitNoOutside / (1 - B.capacityRatio) := by
  rw [dynamicThreshold_def, staticLowerThreshold_def, maxWaitNoOutside_def, capacityRatio_def]
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hlam : B.arrivalRate ≠ 0 := B.arrivalRate_pos.ne'
  have hsub : B.arrivalRate - B.capacity ≠ 0 := (sub_pos.mpr hc).ne'
  have heL : B.earlyPenalty + B.latePenalty ≠ 0 := B.early_add_late_pos.ne'
  field_simp

end Bottleneck

/-- An admissible equilibrium tolling schedule in the congested bottleneck model
(`μ < λ`, `z_T ≥ z_C`) with waiting-time profile `w`, tolling policy `τ`, crossing
interval `[tA, tD]`, and middle plateau `[tB, tC] ⊆ [t₁, t₂]`, as characterized in
Figure `fig:eq-waiting-tolls` and the proof of Theorem `thm:rev-opt-dynamic-tolls`.

Every field encodes a structural equilibrium property from Sections 2.2 and 3.2:
1. Order of breakpoints `tA ≤ t₁ ≤ tB ≤ tC ≤ t₂ ≤ tD`.
2. Nonnegativity of waiting times and tolls on `[tA, tD]`.
3. First-order user optimality: `w(t) + τ(t)` increases at rate `e` on `[tA, tB]`,
   equals the transit cap `z_T - z_C` (or its peak `peakCost ≤ z_T - z_C` when `tB = tC`)
   on `[tB, tC]`, and decreases at rate `-L` on `[tC, tD]`.
4. Mass conservation for early and late car users: `μ(tB - tA) = λ(tB - t₁)` and
   `μ(tD - tC) = λ(t₂ - tC)`. -/
structure BottleneckTolledEq (B : Bottleneck) where
  /-- Bottleneck waiting-time profile `w(t)`. -/
  wait : ℝ → ℝ
  /-- Bottleneck tolling policy `τ(t)`. -/
  toll : ℝ → ℝ
  /-- First bottleneck crossing time `t_A'`. -/
  tA : ℝ
  /-- Start of the middle interval `t_B'`. -/
  tB : ℝ
  /-- End of the middle interval `t_C'`. -/
  tC : ℝ
  /-- Last bottleneck crossing time `t_D'`. -/
  tD : ℝ
  /-- Peak combined waiting-plus-toll cost on `[tB, tC]`. -/
  peakCost : ℝ
  /-- Breakpoint ordering `tA ≤ t₁`. -/
  htA_le_t₁ : tA ≤ B.t₁
  /-- Breakpoint ordering `t₁ ≤ tB`. -/
  ht₁_le_tB : B.t₁ ≤ tB
  /-- Breakpoint ordering `tB ≤ tC`. -/
  htB_le_tC : tB ≤ tC
  /-- Breakpoint ordering `tC ≤ t₂`. -/
  htC_le_t₂ : tC ≤ B.t₂
  /-- Breakpoint ordering `t₂ ≤ tD`. -/
  ht₂_le_tD : B.t₂ ≤ tD
  /-- Combined waiting-plus-toll cost never exceeds `z_T - z_C`. -/
  hPeak_le : peakCost ≤ B.costDiff
  /-- Whenever on-time transit/car indifference occurs (`tB < tC`), peak cost equals `z_T - z_C`. -/
  hPeak_eq_of_lt : tB < tC → peakCost = B.costDiff
  /-- Waiting times are nonnegative on `[tA, tD]`. -/
  hWait_nonneg : ∀ t ∈ Set.Icc tA tD, 0 ≤ wait t
  /-- Tolls are nonnegative on `[tA, tD]`. -/
  hToll_nonneg : ∀ t ∈ Set.Icc tA tD, 0 ≤ toll t
  /-- Early-period first-order equilibrium condition on `[tA, tB]`. -/
  hSum_early : ∀ t ∈ Set.Icc tA tB, wait t + toll t = peakCost - B.earlyPenalty * (tB - t)
  /-- Middle-period equilibrium condition on `[tB, tC]`. -/
  hSum_mid : ∀ t ∈ Set.Icc tB tC, wait t + toll t = peakCost
  /-- Late-period first-order equilibrium condition on `[tC, tD]`. -/
  hSum_late : ∀ t ∈ Set.Icc tC tD, wait t + toll t = peakCost - B.latePenalty * (t - tC)
  /-- Early mass conservation: `μ (tB - tA) = λ (tB - t₁)`. -/
  hMass_early : B.capacity * (tB - tA) = B.arrivalRate * (tB - B.t₁)
  /-- Late mass conservation: `μ (tD - tC) = λ (t₂ - tC)`. -/
  hMass_late : B.capacity * (tD - tC) = B.arrivalRate * (B.t₂ - tC)
  /-- Integrability of the toll on `[tA, tD]`. -/
  hToll_int : IntervalIntegrable toll volume tA tD

namespace BottleneckTolledEq

variable {B : Bottleneck}

/-- Fraction `f = (tC - tB) / (t₂ - t₁)` of the desired crossing window spent on the
middle plateau `[tB, tC]`. -/
noncomputable def midFrac (E : BottleneckTolledEq B) : ℝ :=
  (E.tC - E.tB) / B.rushDuration

lemma midFrac_def (E : BottleneckTolledEq B) :
    E.midFrac = (E.tC - E.tB) / B.rushDuration := by rfl

lemma tA_le_tB (E : BottleneckTolledEq B) : E.tA ≤ E.tB :=
  E.htA_le_t₁.trans E.ht₁_le_tB

lemma tC_le_tD (E : BottleneckTolledEq B) : E.tC ≤ E.tD :=
  E.htC_le_t₂.trans E.ht₂_le_tD

lemma tA_le_tD (E : BottleneckTolledEq B) : E.tA ≤ E.tD :=
  (E.tA_le_tB.trans E.htB_le_tC).trans E.tC_le_tD

lemma midFrac_nonneg (E : BottleneckTolledEq B) : 0 ≤ E.midFrac := by
  rw [midFrac_def]
  exact div_nonneg (sub_nonneg.mpr E.htB_le_tC) B.rushDuration_pos.le

lemma midFrac_le_one (E : BottleneckTolledEq B) : E.midFrac ≤ 1 := by
  rw [midFrac_def, div_le_one B.rushDuration_pos, Bottleneck.rushDuration_def]
  linarith [E.ht₁_le_tB, E.htC_le_t₂]

/-- Total early-plus-late crossing duration `(tB - tA) + (tD - tC) = (1 - f) Λ / μ`. -/
lemma early_add_late_duration (E : BottleneckTolledEq B) :
    (E.tB - E.tA) + (E.tD - E.tC) = (1 - E.midFrac) * B.totalDemand / B.capacity := by
  have hμ : B.capacity ≠ 0 := B.hCapacity_pos.ne'
  have hd : B.rushDuration ≠ 0 := B.rushDuration_pos.ne'
  have h1 : B.capacity * ((E.tB - E.tA) + (E.tD - E.tC)) =
      B.arrivalRate * (B.rushDuration - (E.tC - E.tB)) := by
    rw [mul_add, E.hMass_early, E.hMass_late, Bottleneck.rushDuration_def]
    ring
  have h2 : B.arrivalRate * (B.rushDuration - (E.tC - E.tB)) =
      (1 - E.midFrac) * B.totalDemand := by
    rw [midFrac_def, ← B.arrivalRate_mul_rushDuration]
    field_simp
  rw [h2] at h1
  exact eq_div_of_mul_eq hμ (by linarith)

/-- Cumulative revenue `R = ∫_{tA}^{tD} μ · τ(t) dt` in the congested bottleneck (`μ < λ`). -/
noncomputable def revenue (E : BottleneckTolledEq B) : ℝ :=
  ∫ t in E.tA..E.tD, B.capacity * E.toll t

lemma revenue_def (E : BottleneckTolledEq B) :
    E.revenue = ∫ t in E.tA..E.tD, B.capacity * E.toll t := by rfl

lemma revenue_eq_revenueCrossing (E : BottleneckTolledEq B) (hc : B.IsCongested) :
    E.revenue = B.revenueCrossing E.toll E.tA E.tD := by
  rw [revenue_def, Bottleneck.revenueCrossing_def, min_eq_left hc.le]

/-- Core first-order user cost optimality: for any `t, s ∈ [tA, tD]` and any user whose
desired time `t*` satisfies `t ≤ t* ≤ tB` if `t ≤ tB`, `t = t*` if `t ∈ [tB, tC]`, and
`tC ≤ t* ≤ t` if `t ≥ tC`, crossing at `t` minimizes `normUserCost` over all
`s ∈ [tA, tD]`. -/
theorem cost_le_of_ordered (E : BottleneckTolledEq B)
    {t s tStar : ℝ} (ht : t ∈ Set.Icc E.tA E.tD) (hs : s ∈ Set.Icc E.tA E.tD)
    (ht_early : t ≤ E.tB → t ≤ tStar ∧ tStar ≤ E.tB)
    (ht_mid : E.tB ≤ t → t ≤ E.tC → t = tStar)
    (ht_late : E.tC ≤ t → E.tC ≤ tStar ∧ tStar ≤ t) :
    B.normUserCost E.wait E.toll t tStar ≤ B.normUserCost E.wait E.toll s tStar := by
  have hsum_ge : ∀ u ∈ Set.Icc E.tA E.tD,
      E.peakCost - B.earlyPenalty * max (E.tB - u) 0 - B.latePenalty * max (u - E.tC) 0 =
        E.wait u + E.toll u := by
    intro u hu
    by_cases h1 : u ≤ E.tB
    · have h2 : u ≤ E.tC := h1.trans E.htB_le_tC
      rw [E.hSum_early u ⟨hu.1, h1⟩, max_eq_left (sub_nonneg.mpr h1),
        max_eq_right (sub_nonpos.mpr h2)]
      ring
    · push Not at h1
      by_cases h2 : u ≤ E.tC
      · rw [E.hSum_mid u ⟨h1.le, h2⟩, max_eq_right (sub_nonpos.mpr h1.le),
          max_eq_right (sub_nonpos.mpr h2)]
        ring
      · push Not at h2
        rw [E.hSum_late u ⟨h2.le, hu.2⟩, max_eq_right (sub_nonpos.mpr h1.le),
          max_eq_left (sub_nonneg.mpr h2.le)]
        ring
  have hcost : ∀ u ∈ Set.Icc E.tA E.tD,
      B.normUserCost E.wait E.toll u tStar =
        B.carCost + E.peakCost +
          B.earlyPenalty * (max (tStar - u) 0 - max (E.tB - u) 0) +
          B.latePenalty * (max (u - tStar) 0 - max (u - E.tC) 0) := by
    intro u hu
    rw [Bottleneck.normUserCost_def]
    have hsu := hsum_ge u hu
    linarith
  rw [hcost t ht, hcost s hs]
  have he := B.hEarly_pos.le
  have hL := B.hLate_pos.le
  by_cases h1 : t ≤ E.tB
  · obtain ⟨h_ts, h_sB⟩ := ht_early h1
    have h2 : t ≤ E.tC := h1.trans E.htB_le_tC
    have ht_val : max (tStar - t) 0 - max (E.tB - t) 0 = tStar - E.tB := by
      rw [max_eq_left (sub_nonneg.mpr h_ts), max_eq_left (sub_nonneg.mpr h1)]; ring
    have ht_late_val : max (t - tStar) 0 - max (t - E.tC) 0 = 0 := by
      rw [max_eq_right (sub_nonpos.mpr h_ts), max_eq_right (sub_nonpos.mpr h2)]; ring
    have hs1 : tStar - E.tB ≤ max (tStar - s) 0 - max (E.tB - s) 0 := by
      by_cases hsb : s ≤ E.tB
      · rw [max_eq_left (sub_nonneg.mpr hsb)]
        linarith [le_max_left (tStar - s) 0]
      · push Not at hsb
        rw [max_eq_right (sub_nonpos.mpr hsb.le)]
        linarith [le_max_right (tStar - s) 0]
    have hs2 : 0 ≤ max (s - tStar) 0 - max (s - E.tC) 0 := by
      have h_sC : tStar ≤ E.tC := h_sB.trans E.htB_le_tC
      have : s - E.tC ≤ s - tStar := by linarith
      linarith [max_le_max_right (0 : ℝ) this]
    rw [ht_val, ht_late_val]
    nlinarith
  · push Not at h1
    by_cases h2 : t ≤ E.tC
    · have hteq : t = tStar := ht_mid h1.le h2
      subst hteq
      have ht1 : max (t - t) 0 - max (E.tB - t) 0 = 0 := by
        rw [sub_self, max_self, max_eq_right (sub_nonpos.mpr h1.le)]; ring
      have ht2 : max (t - t) 0 - max (t - E.tC) 0 = 0 := by
        rw [sub_self, max_self, max_eq_right (sub_nonpos.mpr h2)]; ring
      have hs1 : 0 ≤ max (t - s) 0 - max (E.tB - s) 0 := by
        have : E.tB - s ≤ t - s := by linarith
        linarith [max_le_max_right (0 : ℝ) this]
      have hs2 : 0 ≤ max (s - t) 0 - max (s - E.tC) 0 := by
        have : s - E.tC ≤ s - t := by linarith
        linarith [max_le_max_right (0 : ℝ) this]
      rw [ht1, ht2]
      nlinarith
    · push Not at h2
      obtain ⟨h_Cs, h_st⟩ := ht_late h2.le
      have ht1 : max (tStar - t) 0 - max (E.tB - t) 0 = 0 := by
        rw [max_eq_right (sub_nonpos.mpr h_st), max_eq_right (sub_nonpos.mpr h1.le)]; ring
      have ht2 : max (t - tStar) 0 - max (t - E.tC) 0 = E.tC - tStar := by
        rw [max_eq_left (sub_nonneg.mpr h_st), max_eq_left (sub_nonneg.mpr h2.le)]; ring
      have hs1 : 0 ≤ max (tStar - s) 0 - max (E.tB - s) 0 := by
        have : E.tB - s ≤ tStar - s := by linarith [E.htB_le_tC]
        linarith [max_le_max_right (0 : ℝ) this]
      have hs2 : E.tC - tStar ≤ max (s - tStar) 0 - max (s - E.tC) 0 := by
        by_cases hsc : E.tC ≤ s
        · rw [max_eq_left (sub_nonneg.mpr hsc)]
          linarith [le_max_left (s - tStar) 0]
        · push Not at hsc
          rw [max_eq_right (sub_nonpos.mpr hsc.le)]
          linarith [le_max_right (s - tStar) 0]
      rw [ht1, ht2]
      nlinarith

end BottleneckTolledEq

/-- Intended-domain witness: calibrated SF–Oakland Bay Bridge bottleneck instance
(Table `tab:calibration_summary-bottleneck`, with `η = 2`, `z_T = 2.345`). -/
noncomputable def bayBridgeInstance : Bottleneck where
  t₁ := 5
  t₂ := 10
  totalDemand := 70000
  capacity := 9600
  earlyPenalty := 61 / 100
  latePenalty := 24 / 10
  carCost := 1714 / 1000
  transitCost := 2345 / 1000
  ht_lt := by norm_num
  hDemand_pos := by norm_num
  hCapacity_pos := by norm_num
  hEarly_pos := by norm_num
  hEarly_lt_one := by norm_num
  hLate_pos := by norm_num

lemma bayBridgeInstance_congested : bayBridgeInstance.IsCongested := by
  rw [Bottleneck.isCongested_iff, Bottleneck.arrivalRate_def]
  simp [bayBridgeInstance]
  norm_num

end Papers.arxiv_2602_21495

end
