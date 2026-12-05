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
public import Papers.arxiv_2602_21495.SystemCost
public import Papers.arxiv_2602_21495.SystemCostBounds
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2602_21495.RevenueComparison
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Demand and Bottleneck Capacity Extension

This module formalizes Section 3.5 (`sec:stochastic-extension`) and Appendices C.4–C.5
(`apdx:rev-stochastic-extension` and `apdx:sc-stochastic-extension`) of `arXiv:2602.21495v3`,
extending the `1 / 2` revenue guarantee and factor-`2` system cost guarantee to arbitrary joint
distributions of desired arrival rate `λ_ω > 0` and bottleneck capacity `μ_ω > 0` with
`𝔼[λ_ω] < ∞`.

## Main declarations
- `Papers.arxiv_2602_21495.realizeBottleneck`: pointwise deterministic `Bottleneck`
  realization for `(λ_ω, μ_ω)` with `Λ_ω = λ_ω (t₂ - t₁)`.
- `Papers.arxiv_2602_21495.stochasticStaticRev`,
  `Papers.arxiv_2602_21495.stochasticOptDynamicRev`,
  `Papers.arxiv_2602_21495.stochasticStaticSystemCost`,
  `Papers.arxiv_2602_21495.stochasticMinSystemCost`: unified congested and non-congested
  statewise revenue and system cost metrics built on the canonical bottleneck definitions.
- `Papers.arxiv_2602_21495.stochastic_revenue_guarantee`: existence of an optimal fixed
  static toll `τ_s^{fix} ∈ [0, z_T - z_C]` attaining `R_s^{fix} ≥ (1 / 2) R_d^{adapt}`
  (`thm:stochastic-extension`).
- `Papers.arxiv_2602_21495.stochastic_system_cost_guarantee`: factor-`2` expected system cost
  bound `𝔼[SC_ω(τ_s^{fix})] ≤ 2 𝔼[SC_ω^*]` for any expected-revenue-maximizing static toll
  `τ_s^{fix} ≥ 0` (`thm:stochastic-system-cost`).
- `Papers.arxiv_2602_21495.bayBridgeStochasticWitness`: concrete calibrated two-state (`Bool`)
  joint-hypothesis witness with both congested and uncongested realizations.

## Source correspondence
Formalizes Section `sec:stochastic-extension` (`thm:stochastic-extension`,
`thm:stochastic-system-cost`) and Appendices `apdx:rev-stochastic-extension` and
`apdx:sc-stochastic-extension` of `arXiv:2602.21495v3`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21495

open MeasureTheory

/-! ### Pointwise Bottleneck Realizations and Unified Statewise Metrics -/

/-- Construct the realized deterministic `Bottleneck` for realization `(λ_ω, μ_ω)` with total
demand `Λ_ω = λ_ω * (t₂ - t₁)` and fixed primitives `(t₁, t₂, e, L, z_C, z_T)`. -/
noncomputable def realizeBottleneck (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) : Bottleneck where
  t₁ := t₁
  t₂ := t₂
  totalDemand := lam_ω * (t₂ - t₁)
  capacity := mu_ω
  earlyPenalty := e
  latePenalty := L
  carCost := zC
  transitCost := zT
  ht_lt := ht
  hDemand_pos := mul_pos hlam (sub_pos.mpr ht)
  hCapacity_pos := hmu
  hEarly_pos := he
  hEarly_lt_one := he1
  hLate_pos := hL

lemma realizeBottleneck_def (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu = {
      t₁ := t₁, t₂ := t₂, totalDemand := lam_ω * (t₂ - t₁), capacity := mu_ω,
      earlyPenalty := e, latePenalty := L, carCost := zC, transitCost := zT,
      ht_lt := ht, hDemand_pos := mul_pos hlam (sub_pos.mpr ht), hCapacity_pos := hmu,
      hEarly_pos := he, hEarly_lt_one := he1, hLate_pos := hL } := by rfl

@[simp]
lemma realizeBottleneck_totalDemand (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu).totalDemand =
      lam_ω * (t₂ - t₁) := by
  rw [realizeBottleneck_def]

@[simp]
lemma realizeBottleneck_capacity (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu).capacity = mu_ω := by
  rw [realizeBottleneck_def]

@[simp]
lemma realizeBottleneck_carCost (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu).carCost = zC := by
  rw [realizeBottleneck_def]

@[simp]
lemma realizeBottleneck_transitCost (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu).transitCost = zT := by
  rw [realizeBottleneck_def]

@[simp]
lemma realizeBottleneck_costDiff (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu).costDiff = zT - zC := by
  rw [Bottleneck.costDiff_def, realizeBottleneck_def]

@[simp]
lemma realizeBottleneck_arrivalRate (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu).arrivalRate = lam_ω := by
  rw [Bottleneck.arrivalRate_def, realizeBottleneck_def]
  exact mul_div_cancel_right₀ lam_ω (sub_pos.mpr ht).ne'

lemma realizeBottleneck_isCongested_iff (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu).IsCongested ↔ mu_ω < lam_ω := by
  rw [Bottleneck.isCongested_iff, realizeBottleneck_arrivalRate, realizeBottleneck_capacity]

@[simp]
lemma realizeBottleneck_maxWaitNoOutside (t₁ t₂ e L zC zT : ℝ)
    (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam_ω mu_ω : ℝ} (hlam : 0 < lam_ω) (hmu : 0 < mu_ω) :
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL hlam hmu).maxWaitNoOutside =
      lam_ω * (t₂ - t₁) * e * L / (mu_ω * (e + L)) := by
  rw [Bottleneck.maxWaitNoOutside_def, realizeBottleneck_def]

/-- Static toll revenue `R_ω(τ)` for an arbitrary `Bottleneck` realization (both congested
`μ < λ` via `staticRevenue` and uncongested `λ ≤ μ`). -/
noncomputable def stochasticStaticRev (B : Bottleneck) (τ : ℝ) : ℝ :=
  if B.capacity < B.arrivalRate then staticRevenue B τ
  else if τ ≤ B.costDiff then τ * B.totalDemand else 0

lemma stochasticStaticRev_def (B : Bottleneck) (τ : ℝ) :
    stochasticStaticRev B τ =
      if B.capacity < B.arrivalRate then staticRevenue B τ
      else if τ ≤ B.costDiff then τ * B.totalDemand else 0 := by rfl

lemma stochasticStaticRev_congested (B : Bottleneck) (hc : B.IsCongested) (τ : ℝ) :
    stochasticStaticRev B τ = staticRevenue B τ := by
  rw [stochasticStaticRev_def, ite_eq_left_iff.mpr (fun hn ↦ (hn (B.isCongested_iff.mp hc)).elim)]

lemma stochasticStaticRev_uncongested (B : Bottleneck) (hnc : B.arrivalRate ≤ B.capacity)
    (τ : ℝ) :
    stochasticStaticRev B τ = if τ ≤ B.costDiff then τ * B.totalDemand else 0 := by
  rw [stochasticStaticRev_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hnc h).elim)]

/-- Adaptive dynamic optimal toll revenue `R_{d,ω}^*` for an arbitrary `Bottleneck` realization
(congested via `optDynamicRev` and uncongested `Δ * Λ`). -/
noncomputable def stochasticOptDynamicRev (B : Bottleneck) : ℝ :=
  if B.capacity < B.arrivalRate then optDynamicRev B else B.costDiff * B.totalDemand

lemma stochasticOptDynamicRev_def (B : Bottleneck) :
    stochasticOptDynamicRev B =
      if B.capacity < B.arrivalRate then optDynamicRev B else B.costDiff * B.totalDemand := by rfl

lemma stochasticOptDynamicRev_congested (B : Bottleneck) (hc : B.IsCongested) :
    stochasticOptDynamicRev B = optDynamicRev B := by
  rw [stochasticOptDynamicRev_def,
    ite_eq_left_iff.mpr (fun hn ↦ (hn (B.isCongested_iff.mp hc)).elim)]

lemma stochasticOptDynamicRev_uncongested (B : Bottleneck)
    (hnc : B.arrivalRate ≤ B.capacity) :
    stochasticOptDynamicRev B = B.costDiff * B.totalDemand := by
  rw [stochasticOptDynamicRev_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hnc h).elim)]

lemma stochasticOptDynamicRev_uncongested_eq_revenueCrossing (B : Bottleneck)
    (hnc : B.arrivalRate ≤ B.capacity) :
    stochasticOptDynamicRev B = B.revenueCrossing (fun _ ↦ B.costDiff) B.t₁ B.t₂ := by
  rw [stochasticOptDynamicRev_uncongested B hnc, (nonCongested_uniform_toll B hnc).1]

/-- Static toll system cost `SC_ω(τ)` for an arbitrary `Bottleneck` realization. -/
noncomputable def stochasticStaticSystemCost (B : Bottleneck) (τ : ℝ) : ℝ :=
  if B.capacity < B.arrivalRate then staticSystemCost B τ
  else if τ ≤ B.costDiff then B.carCost * B.totalDemand else B.transitCost * B.totalDemand

lemma stochasticStaticSystemCost_def (B : Bottleneck) (τ : ℝ) :
    stochasticStaticSystemCost B τ =
      if B.capacity < B.arrivalRate then staticSystemCost B τ
      else if τ ≤ B.costDiff then B.carCost * B.totalDemand else B.transitCost * B.totalDemand := by
  rfl

lemma stochasticStaticSystemCost_congested (B : Bottleneck) (hc : B.IsCongested) (τ : ℝ) :
    stochasticStaticSystemCost B τ = staticSystemCost B τ := by
  rw [stochasticStaticSystemCost_def,
    ite_eq_left_iff.mpr (fun hn ↦ (hn (B.isCongested_iff.mp hc)).elim)]

lemma stochasticStaticSystemCost_uncongested (B : Bottleneck)
    (hnc : B.arrivalRate ≤ B.capacity) (τ : ℝ) :
    stochasticStaticSystemCost B τ =
      if τ ≤ B.costDiff then B.carCost * B.totalDemand else B.transitCost * B.totalDemand := by
  rw [stochasticStaticSystemCost_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hnc h).elim)]

/-- Minimum achievable system cost `SC_ω^*` for an arbitrary `Bottleneck` realization. -/
noncomputable def stochasticMinSystemCost (B : Bottleneck) : ℝ :=
  if B.capacity < B.arrivalRate then minSystemCost B
  else if B.costDiff ≤ 0 then B.transitCost * B.totalDemand else B.carCost * B.totalDemand

lemma stochasticMinSystemCost_def (B : Bottleneck) :
    stochasticMinSystemCost B =
      if B.capacity < B.arrivalRate then minSystemCost B
      else if B.costDiff ≤ 0 then B.transitCost * B.totalDemand
      else B.carCost * B.totalDemand := by rfl

lemma stochasticMinSystemCost_congested (B : Bottleneck) (hc : B.IsCongested) :
    stochasticMinSystemCost B = minSystemCost B := by
  rw [stochasticMinSystemCost_def,
    ite_eq_left_iff.mpr (fun hn ↦ (hn (B.isCongested_iff.mp hc)).elim)]

lemma stochasticMinSystemCost_uncongested (B : Bottleneck) (hnc : B.arrivalRate ≤ B.capacity)
    (hdiff : 0 ≤ B.costDiff) :
    stochasticMinSystemCost B = B.carCost * B.totalDemand := by
  rw [stochasticMinSystemCost_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hnc h).elim)]
  split_ifs with h0
  · have heq : B.costDiff = 0 := le_antisymm h0 hdiff
    rw [Bottleneck.costDiff_def] at heq
    have : B.transitCost = B.carCost := by linarith
    rw [this]
  · rfl

lemma stochasticMinSystemCost_uncongested_eq_desired (B : Bottleneck)
    (hnc : B.arrivalRate ≤ B.capacity) (hdiff : 0 ≤ B.costDiff) :
    stochasticMinSystemCost B =
      B.systemCostDesired (fun _ ↦ 1) id (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [stochasticMinSystemCost_uncongested B hnc hdiff, (carOnly_no_congestion_cost B hnc).1]

/-! ### Closed-Form Expressions, Pointwise Bounds, and Continuity in `τ` -/

private lemma staticRevenue_eq_min_of_le (B : Bottleneck) (hc : B.IsCongested)
    {τ : ℝ} (hτ : τ ≤ B.costDiff) :
    staticRevenue B τ =
      τ * min B.totalDemand (B.totalDemand - transitUsers B (B.costDiff - τ)) := by
  have hTC := B.maxWaitNoOutside_pos
  have hq : 0 < 1 - B.capacity / B.arrivalRate := by
    rw [← Bottleneck.capacityRatio_def]; exact B.one_sub_capacityRatio_pos hc
  by_cases hlt : τ < B.costDiff - B.maxWaitNoOutside
  · rw [staticRevenue_of_lt_allCar B hlt]
    have htr_le : transitUsers B (B.costDiff - τ) ≤ 0 := by
      rw [transitUsers_def]
      have h1 : 1 - (B.costDiff - τ) / B.maxWaitNoOutside ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hTC]; linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 B.hDemand_pos.le)
        hq.le
    rw [min_eq_left (by linarith)]
  · push Not at hlt
    rw [staticRevenue_of_mem B hlt hτ]
    have htr_nn : 0 ≤ transitUsers B (B.costDiff - τ) := by
      rw [transitUsers_def]
      have h1 : 0 ≤ 1 - (B.costDiff - τ) / B.maxWaitNoOutside := by
        rw [sub_nonneg, div_le_one hTC]; linarith
      exact mul_nonneg (mul_nonneg h1 B.hDemand_pos.le) hq.le
    rw [min_eq_right (by linarith)]

private lemma stochasticStaticRev_nonneg_and_le (B : Bottleneck) (hdiff : 0 ≤ B.costDiff)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ stochasticStaticRev B τ ∧ stochasticStaticRev B τ ≤ B.costDiff * B.totalDemand := by
  by_cases hgt : B.costDiff < τ
  · have hzero : stochasticStaticRev B τ = 0 := by
      rw [stochasticStaticRev_def]
      split_ifs with hc hle
      · exact staticRevenue_of_gt B hgt
      · exfalso; linarith
      · rfl
    rw [hzero]
    exact ⟨le_rfl, mul_nonneg hdiff B.hDemand_pos.le⟩
  · push Not at hgt
    by_cases hc : B.IsCongested
    · rw [stochasticStaticRev_congested B hc, staticRevenue_eq_min_of_le B hc hgt]
      have hq : 0 < 1 - B.capacity / B.arrivalRate := by
        rw [← Bottleneck.capacityRatio_def]; exact B.one_sub_capacityRatio_pos hc
      have hle_dem :
          min B.totalDemand (B.totalDemand - transitUsers B (B.costDiff - τ)) ≤
            B.totalDemand := min_le_left _ _
      have hnn_sub : 0 ≤ B.totalDemand - transitUsers B (B.costDiff - τ) := by
        have h1 : 1 - (B.costDiff - τ) / B.maxWaitNoOutside ≤ 1 :=
          sub_le_self _ (div_nonneg (sub_nonneg.mpr hgt) B.maxWaitNoOutside_pos.le)
        have htr_le : transitUsers B (B.costDiff - τ) ≤ B.totalDemand := by
          rw [transitUsers_def]
          have hq1 : 1 - B.capacity / B.arrivalRate ≤ 1 :=
            sub_le_self _ (div_nonneg B.hCapacity_pos.le B.arrivalRate_pos.le)
          calc
            (1 - (B.costDiff - τ) / B.maxWaitNoOutside) * B.totalDemand *
                (1 - B.capacity / B.arrivalRate) ≤
                1 * B.totalDemand * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right h1 B.hDemand_pos.le)
                hq1 hq.le (mul_nonneg zero_le_one B.hDemand_pos.le)
            _ = B.totalDemand := by ring
        linarith
      have hmin_nn :
          0 ≤ min B.totalDemand (B.totalDemand - transitUsers B (B.costDiff - τ)) :=
        le_min B.hDemand_pos.le hnn_sub
      exact ⟨mul_nonneg hτ hmin_nn, mul_le_mul hgt hle_dem hmin_nn hdiff⟩
    · have hnc : B.arrivalRate ≤ B.capacity := by
        rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
      rw [stochasticStaticRev_uncongested B hnc, ite_eq_left_iff.mpr (fun hn ↦ absurd hgt hn)]
      exact ⟨mul_nonneg hτ B.hDemand_pos.le,
        mul_le_mul_of_nonneg_right hgt B.hDemand_pos.le⟩

private lemma stochasticStaticRev_of_gt (B : Bottleneck) {τ : ℝ} (hgt : B.costDiff < τ) :
    stochasticStaticRev B τ = 0 := by
  rw [stochasticStaticRev_def]
  split_ifs with hc hle
  · exact staticRevenue_of_gt B hgt
  · exfalso; linarith
  · rfl

private lemma stochasticStaticRev_at_costDiff_pos (B : Bottleneck)
    (hdiff : 0 < B.costDiff) :
    0 < stochasticStaticRev B B.costDiff := by
  by_cases hc : B.IsCongested
  · rw [stochasticStaticRev_congested B hc, staticRevenue_of_mem B
      (by linarith [B.maxWaitNoOutside_pos]) le_rfl, sub_self, transitUsers_def,
      zero_div, sub_zero, one_mul]
    have hsub : 0 < B.totalDemand - B.totalDemand * (1 - B.capacity / B.arrivalRate) := by
      have hrew : B.totalDemand - B.totalDemand * (1 - B.capacity / B.arrivalRate) =
          B.totalDemand * (B.capacity / B.arrivalRate) := by ring
      rw [hrew]
      exact mul_pos B.hDemand_pos (div_pos B.hCapacity_pos B.arrivalRate_pos)
    exact mul_pos hdiff hsub
  · have hnc : B.arrivalRate ≤ B.capacity := by
      rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
    rw [stochasticStaticRev_uncongested B hnc, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn)]
    exact mul_pos hdiff B.hDemand_pos

private lemma stochasticOptDynamicRev_nonneg_and_le (B : Bottleneck)
    (hdiff : 0 ≤ B.costDiff) :
    0 ≤ stochasticOptDynamicRev B ∧ stochasticOptDynamicRev B ≤ B.costDiff * B.totalDemand := by
  by_cases hc : B.IsCongested
  · rw [stochasticOptDynamicRev_congested B hc]
    refine ⟨optDynamicRev_nonneg B hc hdiff, ?_⟩
    rw [optDynamicRev_eq_dynamicRevOfFrac B hc hdiff, dynamicRevOfFrac_def]
    have hf0 : 0 ≤ optDynamicFrac B := optDynamicFrac_nonneg B
    have hf1 : optDynamicFrac B ≤ 1 := optDynamicFrac_le_one B hc hdiff
    have hr1 : B.capacityRatio ≤ 1 := (B.capacityRatio_lt_one hc).le
    have hmass : optDynamicFrac B * B.totalDemand * B.capacityRatio +
        (1 - optDynamicFrac B) * B.totalDemand ≤ B.totalDemand := by
      have h1 : optDynamicFrac B * B.totalDemand * B.capacityRatio ≤
          optDynamicFrac B * B.totalDemand * 1 :=
        mul_le_mul_of_nonneg_left hr1 (mul_nonneg hf0 B.hDemand_pos.le)
      linarith
    have hquad_nn :
        0 ≤ B.totalDemand ^ 2 / (2 * B.capacity) * B.schedCoeff *
          (1 - optDynamicFrac B) ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
        (mul_nonneg two_pos.le B.hCapacity_pos.le)) B.schedCoeff_pos.le) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hmass hdiff]
  · have hnc : B.arrivalRate ≤ B.capacity := by
      rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
    rw [stochasticOptDynamicRev_uncongested B hnc]
    exact ⟨mul_nonneg hdiff B.hDemand_pos.le, le_rfl⟩

/-- Pointwise midpoint revenue guarantee (`apdx:rev-stochastic-extension`): for every
realization `B` (congested or uncongested) with `0 ≤ z_T - z_C`, setting `τ = (z_T - z_C) / 2`
secures at least half of `stochasticOptDynamicRev B`. -/
theorem half_stochasticOptDynamicRev_le_midpoint (B : Bottleneck) (hdiff : 0 ≤ B.costDiff) :
    (1 / 2 : ℝ) * stochasticOptDynamicRev B ≤ stochasticStaticRev B (B.costDiff / 2) := by
  rcases eq_or_lt_of_le hdiff with hzero | hpos
  · have hdyn := stochasticOptDynamicRev_nonneg_and_le B hdiff
    have hmid := stochasticStaticRev_nonneg_and_le B hdiff (τ := B.costDiff / 2) (by linarith)
    rw [← hzero, zero_mul] at hdyn
    have h0 : stochasticOptDynamicRev B = 0 := le_antisymm hdyn.2 hdyn.1
    rw [h0, mul_zero]; exact hmid.1
  · by_cases hc : B.IsCongested
    · rw [stochasticOptDynamicRev_congested B hc, stochasticStaticRev_congested B hc]
      suffices h2 : optDynamicRev B ≤ 2 * staticRevenue B (B.costDiff / 2) by linarith
      by_cases hlt : B.costDiff / 2 < B.costDiff - B.maxWaitNoOutside
      · rw [staticRevenue_of_lt_allCar B hlt]
        have hdyn_le : optDynamicRev B ≤ B.costDiff * B.totalDemand := by
          have := (stochasticOptDynamicRev_nonneg_and_le B hdiff).2
          rwa [stochasticOptDynamicRev_congested B hc] at this
        linarith
      · push Not at hlt
        have hhalf_le : B.costDiff / 2 ≤ B.costDiff := by linarith
        rw [staticRevenue_of_mem B hlt hhalf_le]
        set q := 1 - B.capacityRatio
        set H := B.maxWaitNoOutside
        set Δ := B.costDiff
        have hLam := B.hDemand_pos.ne'
        have hμ := B.hCapacity_pos.ne'
        have hlam := B.arrivalRate_pos.ne'
        have he := B.hEarly_pos.ne'
        have hL := B.hLate_pos.ne'
        have heL := B.early_add_late_pos.ne'
        have hH_pos : 0 < H := B.maxWaitNoOutside_pos
        have hH_ne : H ≠ 0 := hH_pos.ne'
        have hq_pos : 0 < q := B.one_sub_capacityRatio_pos hc
        have hq_le : q ≤ 1 := by dsimp only [q]; linarith [B.capacityRatio_pos]
        have hstat_id :
            2 * (Δ / 2 * (B.totalDemand - transitUsers B (Δ - Δ / 2))) =
              Δ * B.totalDemand * B.capacityRatio +
                q * Δ ^ 2 * B.totalDemand / (2 * H) := by
          rw [transitUsers_def, Bottleneck.capacityRatio_def]
          change 2 * (Δ / 2 * (B.totalDemand - (1 - (Δ - Δ / 2) / H) * B.totalDemand *
            (1 - B.capacity / B.arrivalRate))) = _
          dsimp only [q]
          rw [Bottleneck.capacityRatio_def]
          field_simp; ring
        rw [hstat_id, optDynamicRev_def]
        split_ifs with hthr
        · have hquad_id :
              Δ ^ 2 * B.capacity * (B.earlyPenalty + B.latePenalty) /
                  (2 * B.earlyPenalty * B.latePenalty) *
                  (1 - B.capacity / B.arrivalRate) ^ 2 =
                q ^ 2 * Δ ^ 2 * B.totalDemand / (2 * H) := by
            dsimp only [q, H]
            rw [Bottleneck.maxWaitNoOutside_def, Bottleneck.capacityRatio_def]
            field_simp
          rw [← Bottleneck.capacityRatio_def] at hquad_id ⊢
          dsimp only [Δ] at hquad_id ⊢
          rw [hquad_id]
          have hq2 : q ^ 2 ≤ q := by nlinarith
          have hcoef_nn : 0 ≤ Δ ^ 2 * B.totalDemand / (2 * H) :=
            div_nonneg (mul_nonneg (sq_nonneg _) B.hDemand_pos.le) (by linarith)
          have hmul : q ^ 2 * B.costDiff ^ 2 * B.totalDemand / (2 * H) ≤
              q * B.costDiff ^ 2 * B.totalDemand / (2 * H) := by
            calc q ^ 2 * B.costDiff ^ 2 * B.totalDemand / (2 * H)
                = q ^ 2 * (B.costDiff ^ 2 * B.totalDemand / (2 * H)) := by ring
              _ ≤ q * (B.costDiff ^ 2 * B.totalDemand / (2 * H)) :=
                mul_le_mul_of_nonneg_right hq2 hcoef_nn
              _ = q * B.costDiff ^ 2 * B.totalDemand / (2 * H) := by ring
          linarith
        · have hgap :
              (Δ * B.totalDemand * B.capacityRatio +
                  q * Δ ^ 2 * B.totalDemand / (2 * H)) -
                (Δ * B.totalDemand - B.totalDemand ^ 2 / (2 * B.capacity) *
                  (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty))) =
                B.totalDemand / (2 * H) *
                  (q * (Δ - H) ^ 2 + B.capacityRatio * H ^ 2) := by
            have hTC : B.totalDemand ^ 2 / (2 * B.capacity) *
                (B.earlyPenalty * B.latePenalty / (B.earlyPenalty + B.latePenalty)) =
                B.totalDemand * H / 2 := by
              dsimp only [H]; rw [Bottleneck.maxWaitNoOutside_def]; field_simp
            rw [hTC]; dsimp only [q]; rw [Bottleneck.capacityRatio_def]; field_simp; ring
          have hnn : 0 ≤ B.totalDemand / (2 * H) *
              (q * (Δ - H) ^ 2 + B.capacityRatio * H ^ 2) :=
            mul_nonneg (div_nonneg B.hDemand_pos.le (by linarith))
              (add_nonneg (mul_nonneg hq_pos.le (sq_nonneg _))
                (mul_nonneg B.capacityRatio_pos.le (sq_nonneg _)))
          dsimp only [Δ] at hgap ⊢
          linarith
    · have hnc : B.arrivalRate ≤ B.capacity := by
        rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
      rw [stochasticOptDynamicRev_uncongested B hnc,
        stochasticStaticRev_uncongested B hnc,
        ite_eq_left_iff.mpr (fun hn ↦ absurd (by linarith : B.costDiff / 2 ≤ B.costDiff) hn)]
      linarith

private lemma stochasticStaticSystemCost_le_upper (B : Bottleneck)
    {τ : ℝ} (hτ1 : τ ≤ B.costDiff) :
    stochasticStaticSystemCost B τ ≤
      B.carCost * B.totalDemand + B.costDiff * B.totalDemand - stochasticStaticRev B τ := by
  by_cases hc : B.IsCongested
  · rw [stochasticStaticSystemCost_congested B hc, stochasticStaticRev_congested B hc]
    by_cases hlt : τ < B.costDiff - B.maxWaitNoOutside
    · rw [staticSystemCost_of_lt_allCar B hlt, staticRevenue_of_lt_allCar B hlt,
        mixedStaticSystemCost_allCar]
      have hrew :
          B.carCost * B.totalDemand +
              B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) * (1 - B.capacityRatio) +
              B.totalDemand ^ 2 * B.schedCoeff / (2 * B.capacity) =
            B.carCost * B.totalDemand +
              B.totalDemand * B.maxWaitNoOutside * (1 - B.capacityRatio / 2) := by
        rw [B.maxWaitNoOutside_eq_mul_schedCoeff]
        have hμ := B.hCapacity_pos.ne'; field_simp; ring
      rw [hrew]
      have h1 : B.totalDemand * B.maxWaitNoOutside * (1 - B.capacityRatio / 2) ≤
          B.totalDemand * B.maxWaitNoOutside :=
        mul_le_of_le_one_right (mul_nonneg B.hDemand_pos.le B.maxWaitNoOutside_pos.le)
          (by linarith [B.capacityRatio_pos])
      have h2 : B.totalDemand * B.maxWaitNoOutside ≤
          B.totalDemand * (B.costDiff - τ) :=
        mul_le_mul_of_nonneg_left (by linarith) B.hDemand_pos.le
      linarith
    · push Not at hlt
      rw [staticSystemCost_of_mem B hlt hτ1, staticRevenue_of_mem B hlt hτ1]
      set w := B.costDiff - τ
      have hid :
          (B.carCost * B.totalDemand + B.costDiff * B.totalDemand -
              τ * (B.totalDemand - transitUsers B w)) -
            mixedStaticSystemCost B τ =
          B.capacity * w ^ 2 / 2 * B.capacityRatio *
            (1 / B.earlyPenalty + 1 / B.latePenalty) := by
        have hcost : B.costDiff = B.transitCost - B.carCost := B.costDiff_def
        rw [mixedStaticSystemCost_eq_normalized, transitUsers_def, Bottleneck.capacityRatio_def,
          Bottleneck.maxWaitNoOutside_def]
        have hD := B.hDemand_pos.ne'; have hμ := B.hCapacity_pos.ne'
        have hlam := B.arrivalRate_pos.ne'; have he := B.hEarly_pos.ne'
        have hL := B.hLate_pos.ne'; have heL := B.early_add_late_pos.ne'
        dsimp only [w]
        rw [hcost]
        field_simp; ring
      have hnn := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg B.hCapacity_pos.le
        (sq_nonneg w)) two_pos.le) B.capacityRatio_pos.le)
        (add_nonneg (one_div_nonneg.mpr B.hEarly_pos.le) (one_div_nonneg.mpr B.hLate_pos.le))
      linarith
  · have hnc : B.arrivalRate ≤ B.capacity := by
      rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
    rw [stochasticStaticSystemCost_uncongested B hnc,
      stochasticStaticRev_uncongested B hnc,
      ite_eq_left_iff.mpr (fun hn ↦ absurd hτ1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hτ1 hn)]
    have hnn := mul_nonneg (sub_nonneg.mpr hτ1) B.hDemand_pos.le
    linarith

private lemma stochastic_B_le_two_minSystemCost (B : Bottleneck) (hcar : 0 ≤ B.carCost)
    (hdiff : 0 ≤ B.costDiff) (hle : B.IsCongested → B.costDiff ≤ B.maxWaitNoOutside) :
    B.carCost * B.totalDemand + B.costDiff * B.totalDemand -
        stochasticStaticRev B B.costDiff ≤
      2 * stochasticMinSystemCost B := by
  by_cases hc : B.IsCongested
  · rw [stochasticStaticRev_congested B hc, stochasticMinSystemCost_congested B hc,
      staticRevenue_of_mem B (by linarith [B.maxWaitNoOutside_pos]) le_rfl,
      sub_self, transitUsers_def, zero_div, sub_zero, one_mul]
    have hrew :
        B.carCost * B.totalDemand + B.costDiff * B.totalDemand -
            B.costDiff * (B.totalDemand - B.totalDemand * (1 - B.capacity / B.arrivalRate)) =
          B.carCost * B.totalDemand * B.capacityRatio +
            B.transitCost * (1 - B.capacityRatio) * B.totalDemand := by
      rw [Bottleneck.costDiff_def, Bottleneck.capacityRatio_def]; ring
    rw [hrew]
    exact cap_le_two_minSystemCost B hc hcar hdiff (hle hc)
  · have hnc : B.arrivalRate ≤ B.capacity := by
      rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
    rw [stochasticStaticRev_uncongested B hnc, stochasticMinSystemCost_uncongested B hnc hdiff,
      ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn)]
    linarith [mul_nonneg hcar B.hDemand_pos.le]

private lemma stochasticStaticSystemCost_bounds (B : Bottleneck) (hcar : 0 ≤ B.carCost)
    (hdiff : 0 ≤ B.costDiff) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ stochasticStaticSystemCost B τ ∧
      stochasticStaticSystemCost B τ ≤ B.transitCost * B.totalDemand := by
  have htr : 0 ≤ B.transitCost := by rw [Bottleneck.costDiff_def] at hdiff; linarith
  by_cases hgt : B.costDiff < τ
  · have heq : stochasticStaticSystemCost B τ = B.transitCost * B.totalDemand := by
      by_cases hc : B.IsCongested
      · rw [stochasticStaticSystemCost_congested B hc, staticSystemCost_of_gt B hgt]
      · have hnc : B.arrivalRate ≤ B.capacity := by
          rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
        rw [stochasticStaticSystemCost_uncongested B hnc,
          ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hgt h).elim)]
    rw [heq]
    exact ⟨mul_nonneg htr B.hDemand_pos.le, le_rfl⟩
  · push Not at hgt
    have hup : stochasticStaticSystemCost B τ ≤ B.transitCost * B.totalDemand := by
      have h1 := stochasticStaticSystemCost_le_upper B hgt
      have h2 := (stochasticStaticRev_nonneg_and_le B hdiff hτ).1
      have hsum : B.carCost * B.totalDemand + B.costDiff * B.totalDemand =
          B.transitCost * B.totalDemand := by rw [Bottleneck.costDiff_def]; ring
      linarith
    have hlo : 0 ≤ stochasticStaticSystemCost B τ := by
      by_cases hc : B.IsCongested
      · rw [stochasticStaticSystemCost_congested B hc]
        exact (minSystemCost_nonneg B hc hcar hdiff).trans
          (minSystemCost_le_staticSystemCost B hc τ)
      · have hnc : B.arrivalRate ≤ B.capacity := by
          rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
        rw [stochasticStaticSystemCost_uncongested B hnc,
          ite_eq_left_iff.mpr (fun hn ↦ absurd hgt hn)]
        exact mul_nonneg hcar B.hDemand_pos.le
    exact ⟨hlo, hup⟩

private lemma stochasticMinSystemCost_bounds (B : Bottleneck) (hcar : 0 ≤ B.carCost)
    (hdiff : 0 ≤ B.costDiff) :
    0 ≤ stochasticMinSystemCost B ∧
      stochasticMinSystemCost B ≤ B.transitCost * B.totalDemand := by
  have htr : 0 ≤ B.transitCost := by rw [Bottleneck.costDiff_def] at hdiff; linarith
  by_cases hc : B.IsCongested
  · rw [stochasticMinSystemCost_congested B hc]
    refine ⟨minSystemCost_nonneg B hc hcar hdiff, ?_⟩
    have h1 := minSystemCost_le_staticSystemCost B hc (B.costDiff + 1)
    rwa [staticSystemCost_of_gt B (by linarith)] at h1
  · have hnc : B.arrivalRate ≤ B.capacity := by
      rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
    rw [stochasticMinSystemCost_uncongested B hnc hdiff]
    exact ⟨mul_nonneg hcar B.hDemand_pos.le,
      mul_le_mul_of_nonneg_right (by rw [Bottleneck.costDiff_def] at hdiff; linarith)
        B.hDemand_pos.le⟩

/-! ### Measurability and Integrability -/

section StochasticTheory

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)

private lemma realizeBottleneck_measurable_staticRev
    (t₁ t₂ e L zC zT : ℝ) (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam mu : Ω → ℝ} (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω) (τ : ℝ) :
    Measurable (fun ω ↦
      stochasticStaticRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ) := by
  have hcong : MeasurableSet {ω : Ω | mu ω < lam ω} := measurableSet_lt hmu_meas hlam_meas
  have hLam_meas : Measurable (fun ω ↦ lam ω * (t₂ - t₁)) := hlam_meas.mul_const (t₂ - t₁)
  have hTC_meas : Measurable (fun ω ↦ lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) :=
    ((hLam_meas.mul_const e).mul_const L).div (hmu_meas.mul_const (e + L))
  have hlt_all_meas :
      MeasurableSet {ω : Ω | τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))} :=
    measurableSet_lt measurable_const (measurable_const.sub hTC_meas)
  have hmem_meas : Measurable (fun ω ↦
      τ * (lam ω * (t₂ - t₁) -
        (1 - (zT - zC - τ) / (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)))) *
          (lam ω * (t₂ - t₁)) * (1 - mu ω / lam ω))) := by
    refine measurable_const.mul (hLam_meas.sub (((((measurable_const.sub
      (measurable_const.div hTC_meas)).mul hLam_meas)).mul
      (measurable_const.sub (hmu_meas.div hlam_meas)))))
  have hstat_meas : Measurable (fun ω ↦
      if zT - zC < τ then (0 : ℝ)
      else if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
        τ * (lam ω * (t₂ - t₁))
      else τ * (lam ω * (t₂ - t₁) -
        (1 - (zT - zC - τ) / (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)))) *
          (lam ω * (t₂ - t₁)) * (1 - mu ω / lam ω))) := by
    by_cases hgt : zT - zC < τ
    · have hf : (fun ω ↦
          if zT - zC < τ then (0 : ℝ)
          else if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            τ * (lam ω * (t₂ - t₁))
          else τ * (lam ω * (t₂ - t₁) -
            (1 - (zT - zC - τ) / (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)))) *
              (lam ω * (t₂ - t₁)) * (1 - mu ω / lam ω))) = fun _ ↦ (0 : ℝ) :=
        funext fun ω ↦ ite_eq_left_iff.mpr (fun hn ↦ absurd hgt hn)
      rw [hf]; exact measurable_const
    · have hf : (fun ω ↦
          if zT - zC < τ then (0 : ℝ)
          else if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            τ * (lam ω * (t₂ - t₁))
          else τ * (lam ω * (t₂ - t₁) -
            (1 - (zT - zC - τ) / (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)))) *
              (lam ω * (t₂ - t₁)) * (1 - mu ω / lam ω))) =
          (fun ω ↦ if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            τ * (lam ω * (t₂ - t₁))
          else τ * (lam ω * (t₂ - t₁) -
            (1 - (zT - zC - τ) / (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)))) *
              (lam ω * (t₂ - t₁)) * (1 - mu ω / lam ω))) :=
        funext fun ω ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hgt)
      rw [hf]; exact Measurable.ite hlt_all_meas (measurable_const.mul hLam_meas) hmem_meas
  have hunc_meas : Measurable (fun ω ↦
      if τ ≤ zT - zC then τ * (lam ω * (t₂ - t₁)) else (0 : ℝ)) := by
    by_cases hle : τ ≤ zT - zC
    · have hf : (fun ω ↦ if τ ≤ zT - zC then τ * (lam ω * (t₂ - t₁)) else (0 : ℝ)) =
          fun ω ↦ τ * (lam ω * (t₂ - t₁)) :=
        funext fun _ ↦ ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn)
      rw [hf]; exact measurable_const.mul hLam_meas
    · have hf : (fun ω ↦ if τ ≤ zT - zC then τ * (lam ω * (t₂ - t₁)) else (0 : ℝ)) =
          fun _ ↦ (0 : ℝ) :=
        funext fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hle)
      rw [hf]; exact measurable_const
  have hfun : (fun ω ↦
      stochasticStaticRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ) =
      (fun ω ↦
        if mu ω < lam ω then
          if zT - zC < τ then (0 : ℝ)
          else if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            τ * (lam ω * (t₂ - t₁))
          else τ * (lam ω * (t₂ - t₁) -
            (1 - (zT - zC - τ) / (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)))) *
              (lam ω * (t₂ - t₁)) * (1 - mu ω / lam ω))
        else if τ ≤ zT - zC then τ * (lam ω * (t₂ - t₁)) else (0 : ℝ)) := by
    funext ω
    simp only [stochasticStaticRev_def, staticRevenue_def, transitUsers_def,
      realizeBottleneck_costDiff, realizeBottleneck_maxWaitNoOutside,
      realizeBottleneck_totalDemand, realizeBottleneck_capacity,
      realizeBottleneck_arrivalRate]
  rw [hfun]
  exact Measurable.ite hcong hstat_meas hunc_meas

private lemma realizeBottleneck_measurable_optDynamicRev
    (t₁ t₂ e L zC zT : ℝ) (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam mu : Ω → ℝ} (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω) :
    Measurable (fun ω ↦
      stochasticOptDynamicRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω))) := by
  have hcong : MeasurableSet {ω : Ω | mu ω < lam ω} := measurableSet_lt hmu_meas hlam_meas
  have hLam_meas : Measurable (fun ω ↦ lam ω * (t₂ - t₁)) := hlam_meas.mul_const (t₂ - t₁)
  have hthr_meas : Measurable (fun ω ↦
      lam ω * (t₂ - t₁) * e * L / ((lam ω - mu ω) * (e + L)) * (lam ω / mu ω)) :=
    (((hLam_meas.mul_const e).mul_const L).div
      ((hlam_meas.sub hmu_meas).mul_const (e + L))).mul (hlam_meas.div hmu_meas)
  have hb1 : Measurable (fun ω ↦
      (zT - zC) * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
        (zT - zC) ^ 2 * mu ω * (e + L) / (2 * e * L) * (1 - mu ω / lam ω) ^ 2) :=
    ((measurable_const.mul hLam_meas).mul (hmu_meas.div hlam_meas)).add
      ((((measurable_const.mul hmu_meas).mul_const (e + L)).div_const (2 * e * L)).mul
        ((measurable_const.sub (hmu_meas.div hlam_meas)).pow_const 2))
  have hb2 : Measurable (fun ω ↦
      (zT - zC) * (lam ω * (t₂ - t₁)) -
        (lam ω * (t₂ - t₁)) ^ 2 / (2 * mu ω) * (e * L / (e + L))) :=
    (measurable_const.mul hLam_meas).sub
      (((hLam_meas.pow_const 2).div (measurable_const.mul hmu_meas)).mul_const
        (e * L / (e + L)))
  have hdyn_meas : Measurable (fun ω ↦
      if zT - zC ≤ lam ω * (t₂ - t₁) * e * L / ((lam ω - mu ω) * (e + L)) * (lam ω / mu ω)
      then (zT - zC) * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
          (zT - zC) ^ 2 * mu ω * (e + L) / (2 * e * L) * (1 - mu ω / lam ω) ^ 2
      else (zT - zC) * (lam ω * (t₂ - t₁)) -
          (lam ω * (t₂ - t₁)) ^ 2 / (2 * mu ω) * (e * L / (e + L))) :=
    Measurable.ite (measurableSet_le measurable_const hthr_meas) hb1 hb2
  have hfun : (fun ω ↦
      stochasticOptDynamicRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω))) =
      (fun ω ↦
        if mu ω < lam ω then
          if zT - zC ≤ lam ω * (t₂ - t₁) * e * L / ((lam ω - mu ω) * (e + L)) * (lam ω / mu ω)
          then (zT - zC) * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
              (zT - zC) ^ 2 * mu ω * (e + L) / (2 * e * L) * (1 - mu ω / lam ω) ^ 2
          else (zT - zC) * (lam ω * (t₂ - t₁)) -
              (lam ω * (t₂ - t₁)) ^ 2 / (2 * mu ω) * (e * L / (e + L))
        else (zT - zC) * (lam ω * (t₂ - t₁))) := by
    funext ω
    simp only [stochasticOptDynamicRev_def, optDynamicRev_def, Bottleneck.dynamicThreshold_def,
      Bottleneck.staticLowerThreshold_def, realizeBottleneck_costDiff,
      realizeBottleneck_totalDemand, realizeBottleneck_capacity,
      realizeBottleneck_arrivalRate]
    rfl
  rw [hfun]
  exact Measurable.ite hcong hdyn_meas (measurable_const.mul hLam_meas)

private lemma realizeBottleneck_measurable_staticSC
    (t₁ t₂ e L zC zT : ℝ) (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam mu : Ω → ℝ} (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω) (τ : ℝ) :
    Measurable (fun ω ↦
      stochasticStaticSystemCost (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ) := by
  have hcong : MeasurableSet {ω : Ω | mu ω < lam ω} := measurableSet_lt hmu_meas hlam_meas
  have hLam_meas : Measurable (fun ω ↦ lam ω * (t₂ - t₁)) := hlam_meas.mul_const (t₂ - t₁)
  have hTC_meas : Measurable (fun ω ↦ lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) :=
    ((hLam_meas.mul_const e).mul_const L).div (hmu_meas.mul_const (e + L))
  have hr_meas : Measurable (fun ω ↦ mu ω / lam ω) := hmu_meas.div hlam_meas
  have hquad_meas : ∀ s : Ω → ℝ, Measurable s → Measurable (fun ω ↦
      (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
          zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
        ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
          (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) * s ω +
        (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) * s ω ^ 2) := by
    intro s hs
    have h0 : Measurable (fun ω ↦ zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
        zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) :=
      (((hLam_meas.const_mul zC).mul hr_meas).add
        (((measurable_const.sub hr_meas).const_mul zT).mul hLam_meas))
    have h1 : Measurable (fun ω ↦ ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
        (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) * s ω) :=
      ((hLam_meas.mul hr_meas).sub
        (((((hmu_meas.mul_const (e + L)).div_const (e * L)).const_mul (zT - zC)).mul
          (measurable_const.sub hr_meas)))).mul hs
    have h2 : Measurable (fun ω ↦
        (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) * s ω ^ 2) :=
      ((((hmu_meas.mul_const (e + L)).div_const (2 * e * L)).mul
        (measurable_const.sub (hr_meas.const_mul 3))).mul (hs.pow_const 2))
    exact (h0.add h1).add h2
  have hlt_all_meas :
      MeasurableSet {ω : Ω | τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))} :=
    measurableSet_lt measurable_const (measurable_const.sub hTC_meas)
  have hstat_meas : Measurable (fun ω ↦
      if zT - zC < τ then zT * (lam ω * (t₂ - t₁))
      else if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
        (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
            zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
          ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
            (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
            (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) +
          (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
            (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) ^ 2
      else
        (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
            zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
          ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
            (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
            (zT - zC - τ) +
          (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
            (zT - zC - τ) ^ 2) := by
    by_cases hgt : zT - zC < τ
    · have hf : (fun ω ↦
          if zT - zC < τ then zT * (lam ω * (t₂ - t₁))
          else if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
                zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
              ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
                (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
                (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) +
              (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
                (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) ^ 2
          else
            (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
                zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
              ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
                (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
                (zT - zC - τ) +
              (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
                (zT - zC - τ) ^ 2) = fun ω ↦ zT * (lam ω * (t₂ - t₁)) :=
        funext fun _ ↦ ite_eq_left_iff.mpr (fun hn ↦ absurd hgt hn)
      rw [hf]; exact measurable_const.mul hLam_meas
    · have hf : (fun ω ↦
          if zT - zC < τ then zT * (lam ω * (t₂ - t₁))
          else if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
                zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
              ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
                (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
                (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) +
              (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
                (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) ^ 2
          else
            (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
                zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
              ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
                (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
                (zT - zC - τ) +
              (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
                (zT - zC - τ) ^ 2) =
          (fun ω ↦ if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
                zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
              ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
                (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
                (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) +
              (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
                (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) ^ 2
          else
            (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
                zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
              ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
                (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
                (zT - zC - τ) +
              (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
                (zT - zC - τ) ^ 2) :=
        funext fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hgt)
      rw [hf]
      exact Measurable.ite hlt_all_meas (hquad_meas _ hTC_meas) (hquad_meas _ measurable_const)
  have hunc_meas : Measurable (fun ω ↦
      if τ ≤ zT - zC then zC * (lam ω * (t₂ - t₁)) else zT * (lam ω * (t₂ - t₁))) := by
    by_cases hle : τ ≤ zT - zC
    · have hf : (fun ω ↦ if τ ≤ zT - zC then zC * (lam ω * (t₂ - t₁)) else
          zT * (lam ω * (t₂ - t₁))) = fun ω ↦ zC * (lam ω * (t₂ - t₁)) :=
        funext fun _ ↦ ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn)
      rw [hf]; exact measurable_const.mul hLam_meas
    · have hf : (fun ω ↦ if τ ≤ zT - zC then zC * (lam ω * (t₂ - t₁)) else
          zT * (lam ω * (t₂ - t₁))) = fun ω ↦ zT * (lam ω * (t₂ - t₁)) :=
        funext fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hle)
      rw [hf]; exact measurable_const.mul hLam_meas
  have hfun : (fun ω ↦
      stochasticStaticSystemCost (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ) =
      (fun ω ↦
        if mu ω < lam ω then
          if zT - zC < τ then zT * (lam ω * (t₂ - t₁))
          else if τ < (zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
                zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
              ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
                (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
                (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) +
              (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
                (lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) ^ 2
          else
            (zC * (lam ω * (t₂ - t₁)) * (mu ω / lam ω) +
                zT * (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁))) +
              ((lam ω * (t₂ - t₁)) * (mu ω / lam ω) -
                (zT - zC) * (mu ω * (e + L) / (e * L)) * (1 - mu ω / lam ω)) *
                (zT - zC - τ) +
              (mu ω * (e + L) / (2 * e * L)) * (2 - 3 * (mu ω / lam ω)) *
                (zT - zC - τ) ^ 2
        else if τ ≤ zT - zC then zC * (lam ω * (t₂ - t₁)) else zT * (lam ω * (t₂ - t₁))) := by
    funext ω
    simp only [stochasticStaticSystemCost_def, staticSystemCost_def,
      mixedStaticSystemCost_eq_quadratic, Bottleneck.capacityRatio_def,
      realizeBottleneck_costDiff, realizeBottleneck_maxWaitNoOutside,
      realizeBottleneck_totalDemand, realizeBottleneck_capacity,
      realizeBottleneck_arrivalRate, realizeBottleneck_carCost,
      realizeBottleneck_transitCost]
    have hsub : (zT - zC) - ((zT - zC) - lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) =
        lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) := by ring
    have hD1 : (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω)
      (hmu_pos ω)).earlyPenalty =
        e := by rw [realizeBottleneck_def]
    have hD2 : (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω)
      (hmu_pos ω)).latePenalty =
        L := by rw [realizeBottleneck_def]
    rw [hD1, hD2]
    split_ifs <;> simp only [hsub]
  rw [hfun]
  exact Measurable.ite hcong hstat_meas hunc_meas

private lemma realizeBottleneck_measurable_minSC
    (t₁ t₂ e L zC zT : ℝ) (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    {lam mu : Ω → ℝ} (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω) :
    Measurable (fun ω ↦
      stochasticMinSystemCost (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω))) := by
  have hcong : MeasurableSet {ω : Ω | mu ω < lam ω} := measurableSet_lt hmu_meas hlam_meas
  have hLam_meas : Measurable (fun ω ↦ lam ω * (t₂ - t₁)) := hlam_meas.mul_const (t₂ - t₁)
  have hTC_meas : Measurable (fun ω ↦ lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L))) :=
    ((hLam_meas.mul_const e).mul_const L).div (hmu_meas.mul_const (e + L))
  have hr_meas : Measurable (fun ω ↦ mu ω / lam ω) := hmu_meas.div hlam_meas
  set hkap : ℝ := e * L / (e + L)
  have hb2 : Measurable (fun ω ↦
      zC * (lam ω * (t₂ - t₁)) + (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁)) * (zT - zC) -
        (1 - mu ω / lam ω) * (mu ω / (2 * hkap)) * (zT - zC) ^ 2) :=
    ((measurable_const.mul hLam_meas).add
      (((measurable_const.sub hr_meas).mul hLam_meas).mul_const (zT - zC))).sub
      ((((measurable_const.sub hr_meas).mul (hmu_meas.div_const (2 * hkap)))).mul_const
        ((zT - zC) ^ 2))
  have hb3 : Measurable (fun ω ↦
      zC * (lam ω * (t₂ - t₁)) +
        (hkap / 2) * (lam ω * (t₂ - t₁)) ^ 2 * (1 / mu ω - 1 / lam ω)) :=
    (measurable_const.mul hLam_meas).add
      (((measurable_const.mul (hLam_meas.pow_const 2))).mul
        ((measurable_const.div hmu_meas).sub (measurable_const.div hlam_meas)))
  have hmin_meas : Measurable (fun ω ↦
      if zT - zC ≤ 0 then zT * (lam ω * (t₂ - t₁))
      else if zT - zC < lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
        zC * (lam ω * (t₂ - t₁)) + (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁)) * (zT - zC) -
          (1 - mu ω / lam ω) * (mu ω / (2 * hkap)) * (zT - zC) ^ 2
      else zC * (lam ω * (t₂ - t₁)) +
        (hkap / 2) * (lam ω * (t₂ - t₁)) ^ 2 * (1 / mu ω - 1 / lam ω)) := by
    by_cases h0 : zT - zC ≤ 0
    · have hf : (fun ω ↦
          if zT - zC ≤ 0 then zT * (lam ω * (t₂ - t₁))
          else if zT - zC < lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            zC * (lam ω * (t₂ - t₁)) + (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁)) * (zT - zC) -
              (1 - mu ω / lam ω) * (mu ω / (2 * hkap)) * (zT - zC) ^ 2
          else zC * (lam ω * (t₂ - t₁)) +
            (hkap / 2) * (lam ω * (t₂ - t₁)) ^ 2 * (1 / mu ω - 1 / lam ω)) =
          fun ω ↦ zT * (lam ω * (t₂ - t₁)) :=
        funext fun _ ↦ ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)
      rw [hf]; exact measurable_const.mul hLam_meas
    · have hf : (fun ω ↦
          if zT - zC ≤ 0 then zT * (lam ω * (t₂ - t₁))
          else if zT - zC < lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            zC * (lam ω * (t₂ - t₁)) + (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁)) * (zT - zC) -
              (1 - mu ω / lam ω) * (mu ω / (2 * hkap)) * (zT - zC) ^ 2
          else zC * (lam ω * (t₂ - t₁)) +
            (hkap / 2) * (lam ω * (t₂ - t₁)) ^ 2 * (1 / mu ω - 1 / lam ω)) =
          (fun ω ↦ if zT - zC < lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            zC * (lam ω * (t₂ - t₁)) + (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁)) * (zT - zC) -
              (1 - mu ω / lam ω) * (mu ω / (2 * hkap)) * (zT - zC) ^ 2
          else zC * (lam ω * (t₂ - t₁)) +
            (hkap / 2) * (lam ω * (t₂ - t₁)) ^ 2 * (1 / mu ω - 1 / lam ω)) :=
        funext fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h h0)
      rw [hf]; exact Measurable.ite (measurableSet_lt measurable_const hTC_meas) hb2 hb3
  have hunc_meas : Measurable (fun ω ↦
      if zT - zC ≤ 0 then zT * (lam ω * (t₂ - t₁)) else zC * (lam ω * (t₂ - t₁))) := by
    by_cases h0 : zT - zC ≤ 0
    · have hf : (fun ω ↦ if zT - zC ≤ 0 then zT * (lam ω * (t₂ - t₁)) else
          zC * (lam ω * (t₂ - t₁))) = fun ω ↦ zT * (lam ω * (t₂ - t₁)) :=
        funext fun _ ↦ ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)
      rw [hf]; exact measurable_const.mul hLam_meas
    · have hf : (fun ω ↦ if zT - zC ≤ 0 then zT * (lam ω * (t₂ - t₁)) else
          zC * (lam ω * (t₂ - t₁))) = fun ω ↦ zC * (lam ω * (t₂ - t₁)) :=
        funext fun _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h h0)
      rw [hf]; exact measurable_const.mul hLam_meas
  have hfun : (fun ω ↦
      stochasticMinSystemCost (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω))) =
      (fun ω ↦
        if mu ω < lam ω then
          if zT - zC ≤ 0 then zT * (lam ω * (t₂ - t₁))
          else if zT - zC < lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)) then
            zC * (lam ω * (t₂ - t₁)) + (1 - mu ω / lam ω) * (lam ω * (t₂ - t₁)) * (zT - zC) -
              (1 - mu ω / lam ω) * (mu ω / (2 * hkap)) * (zT - zC) ^ 2
          else zC * (lam ω * (t₂ - t₁)) +
            (hkap / 2) * (lam ω * (t₂ - t₁)) ^ 2 * (1 / mu ω - 1 / lam ω)
        else if zT - zC ≤ 0 then zT * (lam ω * (t₂ - t₁)) else zC * (lam ω * (t₂ - t₁))) := by
    funext ω
    simp only [stochasticMinSystemCost_def, minSystemCost_def, Bottleneck.capacityRatio_def,
      Bottleneck.schedCoeff_def, realizeBottleneck_costDiff,
      realizeBottleneck_maxWaitNoOutside, realizeBottleneck_totalDemand,
      realizeBottleneck_capacity, realizeBottleneck_arrivalRate,
      realizeBottleneck_carCost, realizeBottleneck_transitCost]
    have hD1 : (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω)
      (hmu_pos ω)).earlyPenalty =
        e := by rw [realizeBottleneck_def]
    have hD2 : (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω)
      (hmu_pos ω)).latePenalty =
        L := by rw [realizeBottleneck_def]
    rw [hD1, hD2]
  rw [hfun]
  exact Measurable.ite hcong hmin_meas hunc_meas

/-- Integrability of statewise static revenue `ω ↦ stochasticStaticRev (B ω) τ` for all `τ ≥ 0`
whenever `0 ≤ z_T - z_C` and `Integrable lam ℙ`. -/
theorem stochasticStaticRev_integrable
    {t₁ t₂ e L zC zT : ℝ} (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (hdiff : 0 ≤ zT - zC) {lam mu : Ω → ℝ}
    (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω)
    (hlam_int : Integrable lam ℙ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun ω ↦
      stochasticStaticRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ) ℙ := by
  have hmeas := realizeBottleneck_measurable_staticRev t₁ t₂ e L zC zT ht he he1 hL
    hlam_meas hmu_meas hlam_pos hmu_pos τ
  have hbound_int : Integrable (fun ω ↦ (zT - zC) * (t₂ - t₁) * lam ω) ℙ :=
    hlam_int.const_mul ((zT - zC) * (t₂ - t₁))
  refine hbound_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hb := stochasticStaticRev_nonneg_and_le
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω))
    (by simpa using hdiff) hτ
  rw [realizeBottleneck_costDiff, realizeBottleneck_totalDemand] at hb
  rw [Real.norm_of_nonneg hb.1]
  linarith

/-- Integrability of statewise optimal dynamic revenue `ω ↦ stochasticOptDynamicRev (B ω)`
whenever `0 ≤ z_T - z_C` and `Integrable lam ℙ`. -/
theorem stochasticOptDynamicRev_integrable
    {t₁ t₂ e L zC zT : ℝ} (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (hdiff : 0 ≤ zT - zC) {lam mu : Ω → ℝ}
    (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω)
    (hlam_int : Integrable lam ℙ) :
    Integrable (fun ω ↦
      stochasticOptDynamicRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω))) ℙ := by
  have hmeas := realizeBottleneck_measurable_optDynamicRev t₁ t₂ e L zC zT ht he he1 hL
    hlam_meas hmu_meas hlam_pos hmu_pos
  have hbound_int : Integrable (fun ω ↦ (zT - zC) * (t₂ - t₁) * lam ω) ℙ :=
    hlam_int.const_mul ((zT - zC) * (t₂ - t₁))
  refine hbound_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hb := stochasticOptDynamicRev_nonneg_and_le
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω))
    (by simpa using hdiff)
  rw [realizeBottleneck_costDiff, realizeBottleneck_totalDemand] at hb
  rw [Real.norm_of_nonneg hb.1]
  linarith

/-- Integrability of statewise static system cost `ω ↦ stochasticStaticSystemCost (B ω) τ` for
`τ ≥ 0` whenever `0 ≤ z_C`, `0 ≤ z_T - z_C`, and `Integrable lam ℙ`. -/
theorem stochasticStaticSystemCost_integrable
    {t₁ t₂ e L zC zT : ℝ} (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (hcar : 0 ≤ zC) (hdiff : 0 ≤ zT - zC) {lam mu : Ω → ℝ}
    (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω)
    (hlam_int : Integrable lam ℙ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun ω ↦
      stochasticStaticSystemCost (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ) ℙ := by
  have hmeas := realizeBottleneck_measurable_staticSC t₁ t₂ e L zC zT ht he he1 hL
    hlam_meas hmu_meas hlam_pos hmu_pos τ
  have hbound_int : Integrable (fun ω ↦ zT * (t₂ - t₁) * lam ω) ℙ :=
    hlam_int.const_mul (zT * (t₂ - t₁))
  refine hbound_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hb := stochasticStaticSystemCost_bounds
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω))
    (by simpa using hcar) (by simpa using hdiff) hτ
  rw [realizeBottleneck_transitCost, realizeBottleneck_totalDemand] at hb
  rw [Real.norm_of_nonneg hb.1]
  linarith

/-- Integrability of statewise minimum system cost `ω ↦ stochasticMinSystemCost (B ω)`
whenever `0 ≤ z_C`, `0 ≤ z_T - z_C`, and `Integrable lam ℙ`. -/
theorem stochasticMinSystemCost_integrable
    {t₁ t₂ e L zC zT : ℝ} (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (hcar : 0 ≤ zC) (hdiff : 0 ≤ zT - zC) {lam mu : Ω → ℝ}
    (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω)
    (hlam_int : Integrable lam ℙ) :
    Integrable (fun ω ↦
      stochasticMinSystemCost (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω))) ℙ := by
  have hmeas := realizeBottleneck_measurable_minSC t₁ t₂ e L zC zT ht he he1 hL
    hlam_meas hmu_meas hlam_pos hmu_pos
  have hbound_int : Integrable (fun ω ↦ zT * (t₂ - t₁) * lam ω) ℙ :=
    hlam_int.const_mul (zT * (t₂ - t₁))
  refine hbound_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hb := stochasticMinSystemCost_bounds
    (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω))
    (by simpa using hcar) (by simpa using hdiff)
  rw [realizeBottleneck_transitCost, realizeBottleneck_totalDemand] at hb
  rw [Real.norm_of_nonneg hb.1]
  linarith

/-! ### Continuity and Revenue Guarantee (`thm:stochastic-extension`) -/

/-- Continuity of `τ ↦ ∫ ω, stochasticStaticRev (B ω) τ ∂ℙ` on `[0, z_T - z_C]` via dominated
convergence (`MeasureTheory.continuous_of_dominated`). -/
theorem continuousOn_expectedStaticRev
    {t₁ t₂ e L zC zT : ℝ} (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (hdiff : 0 ≤ zT - zC) {lam mu : Ω → ℝ}
    (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω)
    (hlam_int : Integrable lam ℙ) :
    ContinuousOn (fun τ ↦ ∫ ω,
      stochasticStaticRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ ∂ℙ) (Set.Icc 0 (zT - zC)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F : Set.Icc (0 : ℝ) (zT - zC) → Ω → ℝ := fun τ ω ↦
    stochasticStaticRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
      (hlam_pos ω) (hmu_pos ω)) τ.1
  have hbound_int : Integrable (fun ω ↦ (zT - zC) * (t₂ - t₁) * lam ω) ℙ :=
    hlam_int.const_mul ((zT - zC) * (t₂ - t₁))
  refine MeasureTheory.continuous_of_dominated (F := F)
    (bound := fun ω ↦ (zT - zC) * (t₂ - t₁) * lam ω) ?_ ?_ hbound_int ?_
  · intro τ
    exact (realizeBottleneck_measurable_staticRev t₁ t₂ e L zC zT ht he he1 hL
      hlam_meas hmu_meas hlam_pos hmu_pos τ.1).aestronglyMeasurable
  · intro τ
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hb := stochasticStaticRev_nonneg_and_le
      (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω))
      (by simpa using hdiff) τ.2.1
    rw [realizeBottleneck_costDiff, realizeBottleneck_totalDemand] at hb
    rw [Real.norm_of_nonneg hb.1]
    linarith
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    let Bω := realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω)
    by_cases hc : Bω.IsCongested
    · have hfun : (fun τ : Set.Icc (0 : ℝ) (zT - zC) ↦ F τ ω) =
          (fun τ : Set.Icc (0 : ℝ) (zT - zC) ↦
            τ.1 * min Bω.totalDemand (Bω.totalDemand - transitUsers Bω (Bω.costDiff - τ.1))) := by
        funext τ
        dsimp only [F]
        rw [stochasticStaticRev_congested Bω hc,
          staticRevenue_eq_min_of_le Bω hc (by simpa [Bω] using τ.2.2)]
      rw [hfun]
      have htr_cont : Continuous (fun τ : ℝ ↦ transitUsers Bω (Bω.costDiff - τ)) := by
        have hfn : (fun τ : ℝ ↦ transitUsers Bω (Bω.costDiff - τ)) =
            (fun τ : ℝ ↦ (1 - (Bω.costDiff - τ) / Bω.maxWaitNoOutside) * Bω.totalDemand *
              (1 - Bω.capacity / Bω.arrivalRate)) := by
          funext τ; rw [transitUsers_def]
        rw [hfn]
        exact (((continuous_const.sub ((continuous_const.sub continuous_id).div_const _)).mul
          continuous_const).mul continuous_const)
      exact continuous_subtype_val.mul
        (continuous_const.min (continuous_const.sub (htr_cont.comp continuous_subtype_val)))
    · have hnc : Bω.arrivalRate ≤ Bω.capacity := by
        rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
      have hfun : (fun τ : Set.Icc (0 : ℝ) (zT - zC) ↦ F τ ω) =
          (fun τ : Set.Icc (0 : ℝ) (zT - zC) ↦ τ.1 * Bω.totalDemand) := by
        funext τ
        dsimp only [F]
        rw [stochasticStaticRev_uncongested Bω hnc,
          ite_eq_left_iff.mpr (fun hn ↦ absurd (by simpa [Bω] using τ.2.2) hn)]
      rw [hfun]
      exact continuous_subtype_val.mul continuous_const

/-- **Theorem `thm:stochastic-extension` (Revenue Guarantee in Stochastic Bottleneck):**
For any joint distribution (or any measure `ℙ` with `Integrable lam ℙ`) of `(λ_ω, μ_ω)` with
`λ_ω > 0`, `μ_ω > 0`, and `0 ≤ z_T - z_C`, there exists a fixed static toll
`τ_s^{fix} ∈ [0, z_T - z_C]` attaining `R_s^{fix} = sup_{τ ≥ 0} 𝔼[R_ω(τ)]`, and
`R_s^{fix} ≥ (1 / 2) R_d^{adapt}`. -/
theorem stochastic_revenue_guarantee
    {t₁ t₂ e L zC zT : ℝ} (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (hdiff : 0 ≤ zT - zC) {lam mu : Ω → ℝ}
    (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω)
    (hlam_int : Integrable lam ℙ) :
    let revFn := fun τ : ℝ ↦ ∫ ω,
      stochasticStaticRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ ∂ℙ
    let dynExp := ∫ ω,
      stochasticOptDynamicRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) ∂ℙ
    ∃ τ_fix ∈ Set.Icc 0 (zT - zC),
      IsMaxOn revFn (Set.Ici 0) τ_fix ∧
      revFn τ_fix = sSup (revFn '' Set.Ici 0) ∧
      (1 / 2 : ℝ) * dynExp ≤ revFn τ_fix ∧
      (1 / 2 : ℝ) * dynExp ≤ sSup (revFn '' Set.Ici 0) := by
  intro revFn dynExp
  have hcont := continuousOn_expectedStaticRev ℙ ht he he1 hL hdiff hlam_meas hmu_meas
    hlam_pos hmu_pos hlam_int
  have hne : (Set.Icc (0 : ℝ) (zT - zC)).Nonempty := ⟨0, le_rfl, hdiff⟩
  obtain ⟨τ_fix, hτ_mem, hτ_max_icc⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hτ_max_ici : IsMaxOn revFn (Set.Ici 0) τ_fix := by
    intro τ hτ
    by_cases hle : τ ≤ zT - zC
    · exact hτ_max_icc ⟨hτ, hle⟩
    · push Not at hle
      have h0 : revFn τ = 0 := by
        dsimp only [revFn]
        have hpt : (fun ω ↦ stochasticStaticRev
            (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω)) τ) =
            (fun _ ↦ (0 : ℝ)) := by
          funext ω
          exact stochasticStaticRev_of_gt _ (by simpa using hle)
        rw [hpt, integral_zero]
      have hnn : 0 ≤ revFn τ_fix := by
        dsimp only [revFn]
        refine integral_nonneg fun ω ↦ ?_
        exact (stochasticStaticRev_nonneg_and_le _ (by simpa using hdiff) hτ_mem.1).1
      change revFn τ ≤ revFn τ_fix
      linarith
  have hsup_eq : revFn τ_fix = sSup (revFn '' Set.Ici 0) := by
    apply le_antisymm
    · refine le_csSup ?_ ⟨τ_fix, hτ_mem.1, rfl⟩
      refine ⟨revFn τ_fix, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      exact hτ_max_ici hτ
    · refine csSup_le ⟨revFn τ_fix, τ_fix, hτ_mem.1, rfl⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact hτ_max_ici hτ
  have hmid_mem : (zT - zC) / 2 ∈ Set.Icc (0 : ℝ) (zT - zC) :=
    ⟨by linarith, by linarith⟩
  have hmid_int : Integrable (fun ω ↦
      stochasticStaticRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) ((zT - zC) / 2)) ℙ :=
    stochasticStaticRev_integrable ℙ ht he he1 hL hdiff hlam_meas hmu_meas hlam_pos hmu_pos
      hlam_int hmid_mem.1
  have hdyn_int : Integrable (fun ω ↦
      stochasticOptDynamicRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω))) ℙ :=
    stochasticOptDynamicRev_integrable ℙ ht he he1 hL hdiff hlam_meas hmu_meas hlam_pos hmu_pos
      hlam_int
  have hhalf_mid : (1 / 2 : ℝ) * dynExp ≤ revFn ((zT - zC) / 2) := by
    dsimp only [dynExp, revFn]
    rw [← integral_const_mul]
    refine integral_mono (hdyn_int.const_mul (1 / 2 : ℝ)) hmid_int fun ω ↦ ?_
    simpa using half_stochasticOptDynamicRev_le_midpoint
      (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω))
      (by simpa using hdiff)
  have hmid_le_opt : revFn ((zT - zC) / 2) ≤ revFn τ_fix := hτ_max_icc hmid_mem
  have hhalf_opt : (1 / 2 : ℝ) * dynExp ≤ revFn τ_fix := hhalf_mid.trans hmid_le_opt
  refine ⟨τ_fix, hτ_mem, hτ_max_ici, hsup_eq, hhalf_opt, ?_⟩
  rwa [← hsup_eq]

/-! ### System Cost Guarantee (`thm:stochastic-system-cost`) -/

/-- **Theorem `thm:stochastic-system-cost` (System Cost Guarantee in Stochastic Bottleneck):**
Suppose `λ_ω, μ_ω > 0`, `Integrable lam ℙ`, `0 ≤ z_C`, `0 ≤ z_T - z_C`, and
`z_T - z_C ≤ T_{C,ω}` whenever `μ_ω < λ_ω`. Then for any expected-revenue-maximizing static toll
`τ_s^{fix} ≥ 0`, `𝔼[SC_ω(τ_s^{fix})] ≤ 2 𝔼[SC_ω^*]`. -/
theorem stochastic_system_cost_guarantee [IsProbabilityMeasure ℙ]
    {t₁ t₂ e L zC zT : ℝ} (ht : t₁ < t₂) (he : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (hcar : 0 ≤ zC) (hdiff : 0 ≤ zT - zC) {lam mu : Ω → ℝ}
    (hlam_meas : Measurable lam) (hmu_meas : Measurable mu)
    (hlam_pos : ∀ ω, 0 < lam ω) (hmu_pos : ∀ ω, 0 < mu ω)
    (hlam_int : Integrable lam ℙ)
    (hle : ∀ ω, mu ω < lam ω →
      zT - zC ≤ lam ω * (t₂ - t₁) * e * L / (mu ω * (e + L)))
    {τ_fix : ℝ} (hτ_nn : 0 ≤ τ_fix)
    (hτ_opt : IsMaxOn (fun τ : ℝ ↦ ∫ ω,
      stochasticStaticRev (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ ∂ℙ) (Set.Ici 0) τ_fix) :
    (∫ ω, stochasticStaticSystemCost (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) τ_fix ∂ℙ) ≤
      2 * (∫ ω, stochasticMinSystemCost (realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL
        (hlam_pos ω) (hmu_pos ω)) ∂ℙ) := by
  let Bω : Ω → Bottleneck := fun ω ↦
    realizeBottleneck t₁ t₂ e L zC zT ht he he1 hL (hlam_pos ω) (hmu_pos ω)
  have hsc_fix_int : Integrable (fun ω ↦ stochasticStaticSystemCost (Bω ω) τ_fix) ℙ :=
    stochasticStaticSystemCost_integrable ℙ ht he he1 hL hcar hdiff hlam_meas hmu_meas
      hlam_pos hmu_pos hlam_int hτ_nn
  have hsc_min_int : Integrable (fun ω ↦ stochasticMinSystemCost (Bω ω)) ℙ :=
    stochasticMinSystemCost_integrable ℙ ht he he1 hL hcar hdiff hlam_meas hmu_meas
      hlam_pos hmu_pos hlam_int
  rcases eq_or_lt_of_le hdiff with hzero | hpos
  · have hpt : (fun ω ↦ stochasticStaticSystemCost (Bω ω) τ_fix) =
        (fun ω ↦ stochasticMinSystemCost (Bω ω)) := by
      funext ω
      have hcost : (Bω ω).costDiff = 0 := by simp [Bω, ← hzero]
      have htr : (Bω ω).transitCost = (Bω ω).carCost := by
        rw [Bottleneck.costDiff_def] at hcost; linarith
      by_cases hc : (Bω ω).IsCongested
      · rw [stochasticStaticSystemCost_congested _ hc, stochasticMinSystemCost_congested _ hc,
          minSystemCost_of_le_zero _ hcost.le]
        by_cases hgt : (Bω ω).costDiff < τ_fix
        · rw [staticSystemCost_of_gt _ hgt]
        · push Not at hgt
          have hτ0 : τ_fix = 0 := by linarith
          rw [hτ0, staticSystemCost_of_mem _ (by linarith [(Bω ω).maxWaitNoOutside_pos])
            (by linarith), mixedStaticSystemCost_eq_quadratic, hcost, sub_self]
          rw [htr]; ring
      · have hnc : (Bω ω).arrivalRate ≤ (Bω ω).capacity := by
          rw [Bottleneck.isCongested_iff] at hc; exact not_lt.mp hc
        rw [stochasticStaticSystemCost_uncongested _ hnc,
          stochasticMinSystemCost_uncongested _ hnc (by simpa [Bω] using hdiff)]
        split_ifs <;> simp [htr]
    rw [hpt]
    have hnn : 0 ≤ ∫ ω, stochasticMinSystemCost (Bω ω) ∂ℙ := by
      refine integral_nonneg fun ω ↦ ?_
      exact (stochasticMinSystemCost_bounds (Bω ω) (by simp [Bω, hcar])
        (by simp [Bω, hdiff])).1
    linarith
  · have hrev_top_int : Integrable (fun ω ↦ stochasticStaticRev (Bω ω) (zT - zC)) ℙ :=
      stochasticStaticRev_integrable ℙ ht he he1 hL hdiff hlam_meas hmu_meas hlam_pos hmu_pos
        hlam_int hdiff
    have hrev_top_pos : 0 < ∫ ω, stochasticStaticRev (Bω ω) (zT - zC) ∂ℙ := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun ω ↦ (stochasticStaticRev_nonneg_and_le (Bω ω) (by simp [Bω, hdiff]) hdiff).1)
        hrev_top_int]
      have hsupp : Function.support (fun ω ↦ stochasticStaticRev (Bω ω) (zT - zC)) = Set.univ := by
        ext ω
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        have hcd : (Bω ω).costDiff = zT - zC := by simp [Bω]
        rw [← hcd]
        exact (stochasticStaticRev_at_costDiff_pos (Bω ω) (hcd ▸ hpos)).ne'
      rw [hsupp, measure_univ]
      exact zero_lt_one
    have hopt_top :
        (∫ ω, stochasticStaticRev (Bω ω) (zT - zC) ∂ℙ) ≤
          (∫ ω, stochasticStaticRev (Bω ω) τ_fix ∂ℙ) :=
      hτ_opt hdiff
    have hτ_le : τ_fix ≤ zT - zC := by
      by_contra hgt
      push Not at hgt
      have hzero_fn : (fun ω ↦ stochasticStaticRev (Bω ω) τ_fix) = (fun _ ↦ (0 : ℝ)) := by
        funext ω
        exact stochasticStaticRev_of_gt (Bω ω) (by simp [Bω, hgt])
      have h0 : ∫ ω, stochasticStaticRev (Bω ω) τ_fix ∂ℙ = 0 := by rw [hzero_fn, integral_zero]
      linarith
    have hrev_fix_int : Integrable (fun ω ↦ stochasticStaticRev (Bω ω) τ_fix) ℙ :=
      stochasticStaticRev_integrable ℙ ht he he1 hL hdiff hlam_meas hmu_meas hlam_pos hmu_pos
        hlam_int hτ_nn
    have htot_int : Integrable (fun ω ↦
        (Bω ω).carCost * (Bω ω).totalDemand + (Bω ω).costDiff * (Bω ω).totalDemand) ℙ := by
      have hrew : (fun ω ↦ (Bω ω).carCost * (Bω ω).totalDemand +
            (Bω ω).costDiff * (Bω ω).totalDemand) =
          (fun ω ↦ zT * (t₂ - t₁) * lam ω) := by
        funext ω
        simp only [Bω, realizeBottleneck_carCost, realizeBottleneck_costDiff,
          realizeBottleneck_totalDemand]
        ring
      rw [hrew]
      exact hlam_int.const_mul (zT * (t₂ - t₁))
    have hstep1 :
        ∫ ω, stochasticStaticSystemCost (Bω ω) τ_fix ∂ℙ ≤
          ∫ ω, ((Bω ω).carCost * (Bω ω).totalDemand + (Bω ω).costDiff * (Bω ω).totalDemand -
            stochasticStaticRev (Bω ω) τ_fix) ∂ℙ := by
      refine integral_mono hsc_fix_int (htot_int.sub hrev_fix_int) fun ω ↦ ?_
      exact stochasticStaticSystemCost_le_upper (Bω ω) (by simp [Bω, hτ_le])
    have hstep2 :
        ∫ ω, ((Bω ω).carCost * (Bω ω).totalDemand + (Bω ω).costDiff * (Bω ω).totalDemand -
            stochasticStaticRev (Bω ω) τ_fix) ∂ℙ ≤
          ∫ ω, ((Bω ω).carCost * (Bω ω).totalDemand + (Bω ω).costDiff * (Bω ω).totalDemand -
            stochasticStaticRev (Bω ω) (zT - zC)) ∂ℙ := by
      rw [integral_sub htot_int hrev_fix_int, integral_sub htot_int hrev_top_int]
      linarith
    have hstep3 :
        ∫ ω, ((Bω ω).carCost * (Bω ω).totalDemand + (Bω ω).costDiff * (Bω ω).totalDemand -
            stochasticStaticRev (Bω ω) (zT - zC)) ∂ℙ ≤
          2 * ∫ ω, stochasticMinSystemCost (Bω ω) ∂ℙ := by
      rw [← integral_const_mul]
      refine integral_mono (htot_int.sub hrev_top_int) (hsc_min_int.const_mul 2) fun ω ↦ ?_
      have hpt := stochastic_B_le_two_minSystemCost (Bω ω) (by simp [Bω, hcar])
        (by simp [Bω, hdiff]) (fun hc ↦ by
          simp only [Bω, realizeBottleneck_isCongested_iff] at hc
          simpa [Bω] using hle ω hc)
      simpa [Bω] using hpt
    exact hstep1.trans (hstep2.trans hstep3)

end StochasticTheory

/-! ### Non-Vacuity Witness (Calibrated Two-State Bay Bridge Instance) -/

/-- Two-state probability measure `(1 / 2) δ_true + (1 / 2) δ_false` on `Bool`, modeling an
uncongested off-peak state (`true`) and a Bay Bridge-calibrated congested state (`false`). -/
noncomputable def bayBridgeStochasticMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

lemma bayBridgeStochasticMeasure_isProb :
    IsProbabilityMeasure bayBridgeStochasticMeasure := by
  constructor
  rw [bayBridgeStochasticMeasure, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ,
    mul_one, ← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma bayBridgeStochastic_lam_int :
    Integrable (fun b : Bool ↦ if b then (8000 : ℝ) else 14000)
      bayBridgeStochasticMeasure := by
  have : IsProbabilityMeasure bayBridgeStochasticMeasure := bayBridgeStochasticMeasure_isProb
  refine Integrable.of_bound
    ((Measurable.of_discrete).aestronglyMeasurable) 14000
    (Filter.Eventually.of_forall fun b ↦ ?_)
  cases b <;> norm_num

/-- Unconditional joint-hypothesis non-vacuity witness for Theorems `thm:stochastic-extension` and
`thm:stochastic-system-cost`: Bay Bridge-calibrated two-state distribution with an uncongested
realization (`true`, `μ = 9600 ≥ 8000 = λ`) and a congested realization (`false`,
`μ = 9600 < 14000 = λ`), satisfying `0 ≤ z_C`, `0 < z_T - z_C`, `Integrable lam ℙ`,
`∀ ω, μ_ω < λ_ω → z_T - z_C ≤ T_{C,ω}`, and both the `1 / 2` expected-revenue and factor-`2`
expected-system-cost guarantees. -/
theorem bayBridgeStochasticWitness :
    let lam : Bool → ℝ := fun b ↦ if b then 8000 else 14000
    let mu : Bool → ℝ := fun _ ↦ 9600
    let ht : (5 : ℝ) < 10 := by norm_num
    let he : (0 : ℝ) < 61 / 100 := by norm_num
    let he1 : (61 / 100 : ℝ) < 1 := by norm_num
    let hL : (0 : ℝ) < 24 / 10 := by norm_num
    let hlam_pos : ∀ ω, 0 < lam ω := fun b ↦ by cases b <;> dsimp only [lam] <;> norm_num
    let hmu_pos : ∀ ω, 0 < mu ω := fun _ ↦ by dsimp only [mu]; norm_num
    IsProbabilityMeasure bayBridgeStochasticMeasure ∧
      Integrable lam bayBridgeStochasticMeasure ∧
      (mu false < lam false ∧ lam true ≤ mu true) ∧
      (0 ≤ (1714 / 1000 : ℝ) ∧ 0 < (2345 / 1000 - 1714 / 1000 : ℝ)) ∧
      (∀ ω, mu ω < lam ω →
        (2345 / 1000 - 1714 / 1000 : ℝ) ≤
          lam ω * (10 - 5) * (61 / 100) * (24 / 10) / (mu ω * (61 / 100 + 24 / 10))) ∧
      ∃ τ_fix ∈ Set.Icc (0 : ℝ) (2345 / 1000 - 1714 / 1000),
        (1 / 2 : ℝ) * (∫ ω, stochasticOptDynamicRev
          (realizeBottleneck 5 10 (61 / 100) (24 / 10) (1714 / 1000) (2345 / 1000)
            ht he he1 hL (hlam_pos ω) (hmu_pos ω)) ∂bayBridgeStochasticMeasure) ≤
          (∫ ω, stochasticStaticRev
            (realizeBottleneck 5 10 (61 / 100) (24 / 10) (1714 / 1000) (2345 / 1000)
              ht he he1 hL (hlam_pos ω) (hmu_pos ω)) τ_fix ∂bayBridgeStochasticMeasure) ∧
        (∫ ω, stochasticStaticSystemCost
          (realizeBottleneck 5 10 (61 / 100) (24 / 10) (1714 / 1000) (2345 / 1000)
            ht he he1 hL (hlam_pos ω) (hmu_pos ω)) τ_fix ∂bayBridgeStochasticMeasure) ≤
          2 * (∫ ω, stochasticMinSystemCost
            (realizeBottleneck 5 10 (61 / 100) (24 / 10) (1714 / 1000) (2345 / 1000)
              ht he he1 hL (hlam_pos ω) (hmu_pos ω)) ∂bayBridgeStochasticMeasure) := by
  intro lam mu ht he he1 hL hlam_pos hmu_pos
  have hdiff : (0 : ℝ) ≤ 2345 / 1000 - 1714 / 1000 := by norm_num
  have hcar : (0 : ℝ) ≤ 1714 / 1000 := by norm_num
  have : IsProbabilityMeasure bayBridgeStochasticMeasure := bayBridgeStochasticMeasure_isProb
  have hlam_meas : Measurable lam := Measurable.of_discrete
  have hmu_meas : Measurable mu := Measurable.of_discrete
  have hlam_int : Integrable lam bayBridgeStochasticMeasure := bayBridgeStochastic_lam_int
  have hle : ∀ ω, mu ω < lam ω →
      (2345 / 1000 - 1714 / 1000 : ℝ) ≤
        lam ω * (10 - 5) * (61 / 100) * (24 / 10) / (mu ω * (61 / 100 + 24 / 10)) := by
    intro ω hlt
    cases ω
    · norm_num [lam, mu]
    · exfalso; norm_num [lam, mu] at hlt
  obtain ⟨τ_fix, hτ_mem, hτ_opt, _, hrev_bd, _⟩ := stochastic_revenue_guarantee
    bayBridgeStochasticMeasure ht he he1 hL hdiff hlam_meas hmu_meas hlam_pos hmu_pos hlam_int
  have hsc_bd := stochastic_system_cost_guarantee bayBridgeStochasticMeasure ht he he1 hL hcar
    hdiff hlam_meas hmu_meas hlam_pos hmu_pos hlam_int hle hτ_mem.1 hτ_opt
  refine ⟨bayBridgeStochasticMeasure_isProb, hlam_int,
    ⟨by norm_num [lam, mu], by norm_num [lam, mu]⟩, ⟨hcar, by norm_num⟩, hle,
    ⟨τ_fix, hτ_mem, hrev_bd, hsc_bd⟩⟩

end Papers.arxiv_2602_21495

end
