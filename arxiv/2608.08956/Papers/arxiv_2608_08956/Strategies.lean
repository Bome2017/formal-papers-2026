module

/- Source paper attribution (adapted work):
   Adapted from: George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford,
   "Regional factors determine the feasibility of an elimination strategy",
   arXiv:2608.08956v1, https://arxiv.org/abs/2608.08956v1. Copyright (c) 2026
   George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_08956.Defs

import Papers.arxiv_2608_08956.WellPosedness

/-!
# Public Health Strategy Regimes, Regional Thresholds, and Resource Feasibility Analysis

Analytical characterization of reproduction numbers, disease-free growth thresholds, regional
parameter thresholds, exhaustive four-regime public health strategy classification, resource
sufficiency and exhaustion mechanisms, default simulation parameters, and concrete trajectory
witnesses under standard Lean axioms for George Adu-Boahen, Troy Day, Michael J. Plank, and
Amy Hurford, *"Regional factors determine the feasibility of an elimination strategy"*
(`arXiv:2608.08956v1`, `BMB-draft.tex`).

This module establishes:
- positivity, algebraic scaling, strict comparison, and regional-parameter monotonicity of the
  basic reproduction number $R_0 = \beta S_0 / \mu$ and control reproduction number
  $R_0^C = \beta S_0 / (\mu + u_{1\mathrm{max}})$, together with equivalence between $R_0^C < 1$,
  negativity of the traveller-free linearized growth rate $\beta S_0 - (\mu + u_{1\mathrm{max}})$,
  the community isolation threshold $u_{1\mathrm{max}}^{\mathrm{thres}} = \beta S_0 - \mu$, and the
  transmission threshold $\beta^{\mathrm{thres}} = (\mu + u_{1\mathrm{max}}) / S_0$;
- mutual exclusivity and resource-feasible exhaustiveness of the four public health outcome
  categories (`IsEliminationOrSuppression`, `IsMitigation`,
  `IsResurgenceAfterEliminationOrSuppression`, `IsResurgenceAfterMitigation`);
- analytical high-capacity non-resurgence guarantees, existence of immediate-implementation
  single-switch trajectories, and low-capacity premature resource exhaustion forcing resurgence;
- exact default parameter values and reproduction-number benchmarks, together with four joint
  intended-domain trajectory witnesses inhabiting all four public health strategy categories.

## Main declarations

- **Reproduction numbers, linearized growth threshold, and regional thresholds**:
  `Papers.arxiv_2608_08956.basicReproductionNumber_pos`,
  `Papers.arxiv_2608_08956.controlReproductionNumber_pos`,
  `Papers.arxiv_2608_08956.controlReproductionNumber_eq_basic_mul`,
  `Papers.arxiv_2608_08956.controlReproductionNumber_lt_basicReproductionNumber`,
  `Papers.arxiv_2608_08956.communityInfectedRate_zero_travellers`,
  `Papers.arxiv_2608_08956.diseaseFree_growthRate_neg_iff_controlReproductionNumber_lt_one`,
  `Papers.arxiv_2608_08956.diseaseFree_growthRate_eq_zero_iff_controlReproductionNumber_eq_one`,
  `Papers.arxiv_2608_08956.diseaseFree_growthRate_nonneg_iff_one_le_controlReproductionNumber`,
  `Papers.arxiv_2608_08956.diseaseFree_growthRate_pos_iff_one_lt_controlReproductionNumber`,
  `Papers.arxiv_2608_08956.controlReproductionNumber_lt_one_iff_communityIsolationThreshold`,
  `Papers.arxiv_2608_08956.controlReproductionNumber_eq_one_iff_communityIsolationThreshold`,
  `Papers.arxiv_2608_08956.one_le_controlReproductionNumber_iff_communityIsolationThreshold`,
  `Papers.arxiv_2608_08956.one_lt_controlReproductionNumber_iff_communityIsolationThreshold`,
  `Papers.arxiv_2608_08956.controlReproductionNumber_lt_one_iff_transmissionThreshold`,
  `Papers.arxiv_2608_08956.controlReproductionNumber_eq_one_iff_transmissionThreshold`,
  `Papers.arxiv_2608_08956.one_le_controlReproductionNumber_iff_transmissionThreshold`,
  `Papers.arxiv_2608_08956.one_lt_controlReproductionNumber_iff_transmissionThreshold`,
  `Papers.arxiv_2608_08956.strictMono_controlReproductionNumber_beta`,
  `Papers.arxiv_2608_08956.strictMono_controlReproductionNumber_initialSusceptible`,
  `Papers.arxiv_2608_08956.strictAntiOn_controlReproductionNumber_recovery`,
  `Papers.arxiv_2608_08956.strictAntiOn_controlReproductionNumber_isolation`.
- **Exhaustive & mutually exclusive four-regime strategy classification**:
  `Papers.arxiv_2608_08956.no_resurgence_iff_forall_lt_of_monotoneOn`,
  `Papers.arxiv_2608_08956.isEliminationOrSuppression_iff_forall_lt_of_monotoneOn`,
  `Papers.arxiv_2608_08956.isMitigation_iff_forall_lt_of_monotoneOn`,
  `Papers.arxiv_2608_08956.strategy_outcomes_mutually_exclusive`,
  `Papers.arxiv_2608_08956.communityResource_le_of_isResourceFeasible`,
  `Papers.arxiv_2608_08956.strategy_outcomes_exhaustive_of_isResourceFeasible`,
  `Papers.arxiv_2608_08956.strategy_outcomes_exhaustive_of_isEpidemicTrajectory`.
- **Analytical resource sufficiency, immediate implementation, and exhaustion mechanisms**:
  `Papers.arxiv_2608_08956.communityResource_lt_of_high_capacity`,
  `Papers.arxiv_2608_08956.isEliminationOrSuppression_of_high_capacity`,
  `Papers.arxiv_2608_08956.isMitigation_of_high_capacity`,
  `Papers.arxiv_2608_08956.communityResource_terminal_eq_at_switch`,
  `Papers.arxiv_2608_08956.exhaustion_before_horizon_of_low_capacity`,
  `Papers.arxiv_2608_08956.isResurgenceAfterEliminationOrSuppression_of_low_capacity`,
  `Papers.arxiv_2608_08956.isResurgenceAfterMitigation_of_low_capacity`,
  `Papers.arxiv_2608_08956.exists_immediateImplementation_trajectory`.
- **Default parameters & concrete four-regime trajectory witnesses**:
  `Papers.arxiv_2608_08956.defaultPopN`, `Papers.arxiv_2608_08956.defaultI1Init`,
  `Papers.arxiv_2608_08956.defaultSInit`, `Papers.arxiv_2608_08956.defaultMu`,
  `Papers.arxiv_2608_08956.defaultBeta`, `Papers.arxiv_2608_08956.defaultP`,
  `Papers.arxiv_2608_08956.defaultTheta`, `Papers.arxiv_2608_08956.defaultGamma`,
  `Papers.arxiv_2608_08956.defaultU1Max`, `Papers.arxiv_2608_08956.defaultU2Max`,
  `Papers.arxiv_2608_08956.defaultU1Budget`, `Papers.arxiv_2608_08956.defaultU2Budget`,
  `Papers.arxiv_2608_08956.defaultI2Init`, `Papers.arxiv_2608_08956.defaultHorizon`,
  `Papers.arxiv_2608_08956.defaultParams_in_domain_and_reproduction`,
  `Papers.arxiv_2608_08956.exists_eliminationOrSuppression_witness`,
  `Papers.arxiv_2608_08956.exists_mitigation_witness`,
  `Papers.arxiv_2608_08956.exists_resurgenceAfterEliminationOrSuppression_witness`,
  `Papers.arxiv_2608_08956.exists_resurgenceAfterMitigation_witness`.

## Source correspondence

Anchored to `BMB-draft.tex`:
- Section 2.7 (`\label{sec:PH_strategies}`, lines 214–225) and Section 3.2 (lines 539–547):
  reproduction numbers, traveller-free linearized growth rate, community isolation threshold
  $u_{1\mathrm{max}}^{\mathrm{thres}} = \beta S(0) - \mu$, transmission threshold
  $\beta^{\mathrm{thres}} = (\mu + u_{1\mathrm{max}}) / S(0)$, and regional-parameter monotonicity.
- Section 2.7, Table 1 (`\label{tab:strategy-defns}`, lines 226–247):
  `Papers.arxiv_2608_08956.no_resurgence_iff_forall_lt_of_monotoneOn`,
  `Papers.arxiv_2608_08956.strategy_outcomes_mutually_exclusive`,
  `Papers.arxiv_2608_08956.strategy_outcomes_exhaustive_of_isResourceFeasible`,
  `Papers.arxiv_2608_08956.strategy_outcomes_exhaustive_of_isEpidemicTrajectory`.
- Section 3.2 (lines 520–547, Figures `\label{fig:PHstrategies}` and `\label{fig:strategy}`):
  high-capacity non-resurgence (`isEliminationOrSuppression_of_high_capacity`,
  `Papers.arxiv_2608_08956.isMitigation_of_high_capacity`), immediate-implementation existence
  (`Papers.arxiv_2608_08956.exists_immediateImplementation_trajectory`), and low-capacity resurgence
  (`Papers.arxiv_2608_08956.isResurgenceAfterEliminationOrSuppression_of_low_capacity`,
  `Papers.arxiv_2608_08956.isResurgenceAfterMitigation_of_low_capacity`).
- Section 2.8, Table 2 (`\label{tab:params}`, lines 253–280) and Section 3.2
  (`\label{fig:PHstrategies}`, line 528; line 542):
  `Papers.arxiv_2608_08956.defaultPopN`–`Papers.arxiv_2608_08956.defaultHorizon`,
  `Papers.arxiv_2608_08956.defaultParams_in_domain_and_reproduction`, and the four regime witnesses
  `Papers.arxiv_2608_08956.exists_eliminationOrSuppression_witness`,
  `Papers.arxiv_2608_08956.exists_mitigation_witness`,
  `Papers.arxiv_2608_08956.exists_resurgenceAfterEliminationOrSuppression_witness`,
  `Papers.arxiv_2608_08956.exists_resurgenceAfterMitigation_witness`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_08956

/-! ### 1. Reproduction numbers, disease-free threshold, and regional parameter thresholds -/

section ReproductionAndThresholds

/-- Strict positivity `0 < basicReproductionNumber β μ S₀` for positive transmission rate `β`,
removal rate `μ`, and initial susceptible population `S₀`. -/
theorem basicReproductionNumber_pos {β μ S₀ : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hS₀ : 0 < S₀) :
    0 < basicReproductionNumber β μ S₀ := by
  rw [basicReproductionNumber_apply]
  positivity

/-- Strict positivity `0 < controlReproductionNumber β μ u₁max S₀` for `0 < β`, `0 < μ`,
`0 ≤ u₁max`, and `0 < S₀`. -/
theorem controlReproductionNumber_pos {β μ u₁max S₀ : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) (hS₀ : 0 < S₀) :
    0 < controlReproductionNumber β μ u₁max S₀ := by
  rw [controlReproductionNumber_apply]
  positivity

/-- Exact multiplicative relation `R₀^C = R₀ * (μ / (μ + u₁max))` for `0 < μ` and `0 ≤ u₁max`. -/
theorem controlReproductionNumber_eq_basic_mul {β μ u₁max S₀ : ℝ}
    (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    controlReproductionNumber β μ u₁max S₀ =
      basicReproductionNumber β μ S₀ * (μ / (μ + u₁max)) := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, basicReproductionNumber_apply]
  field_simp [hμ.ne', hden.ne']

/-- Strict reduction `controlReproductionNumber β μ u₁max S₀ < basicReproductionNumber β μ S₀`
whenever positive community isolation capacity `0 < u₁max` is available. -/
theorem controlReproductionNumber_lt_basicReproductionNumber {β μ u₁max S₀ : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hu₁max : 0 < u₁max) (hS₀ : 0 < S₀) :
    controlReproductionNumber β μ u₁max S₀ < basicReproductionNumber β μ S₀ := by
  rw [controlReproductionNumber_apply, basicReproductionNumber_apply]
  exact div_lt_div_of_pos_left (mul_pos hβ hS₀) hμ (by linarith)

/-- In the absence of non-isolating infectious travellers (`I₂ = 0`) at susceptible level `S₀` and
maximal community isolation `u₁max`, the community infection rate factors as the linear growth term
`(β * S₀ - (μ + u₁max)) * I₁`. -/
theorem communityInfectedRate_zero_travellers (β μ S₀ I₁ u₁max : ℝ) :
    communityInfectedRate β μ S₀ I₁ 0 u₁max = (β * S₀ - (μ + u₁max)) * I₁ := by
  rw [communityInfectedRate_apply]
  ring

/-- For `0 < μ` and `0 ≤ u₁max`, the traveller-free linearized community growth eigenvalue
`β * S₀ - (μ + u₁max)` is strictly negative if and only if `controlReproductionNumber < 1`. -/
theorem diseaseFree_growthRate_neg_iff_controlReproductionNumber_lt_one
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    β * S₀ - (μ + u₁max) < 0 ↔ controlReproductionNumber β μ u₁max S₀ < 1 := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, div_lt_one hden, sub_neg]

/-- For `0 < μ` and `0 ≤ u₁max`, the traveller-free linearized community growth eigenvalue
`β * S₀ - (μ + u₁max)` vanishes if and only if `controlReproductionNumber = 1`. -/
theorem diseaseFree_growthRate_eq_zero_iff_controlReproductionNumber_eq_one
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    β * S₀ - (μ + u₁max) = 0 ↔ controlReproductionNumber β μ u₁max S₀ = 1 := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, div_eq_one_iff_eq hden.ne', sub_eq_zero]

/-- For `0 < μ` and `0 ≤ u₁max`, the traveller-free linearized community growth eigenvalue
`β * S₀ - (μ + u₁max)` is nonnegative if and only if `1 ≤ controlReproductionNumber`. -/
theorem diseaseFree_growthRate_nonneg_iff_one_le_controlReproductionNumber
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    0 ≤ β * S₀ - (μ + u₁max) ↔ 1 ≤ controlReproductionNumber β μ u₁max S₀ := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, one_le_div hden, sub_nonneg]

/-- For `0 < μ` and `0 ≤ u₁max`, the traveller-free linearized community growth eigenvalue
`β * S₀ - (μ + u₁max)` is strictly positive if and only if `1 < controlReproductionNumber`. -/
theorem diseaseFree_growthRate_pos_iff_one_lt_controlReproductionNumber
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    0 < β * S₀ - (μ + u₁max) ↔ 1 < controlReproductionNumber β μ u₁max S₀ := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, one_lt_div hden, sub_pos]

/-- Elimination/suppression reproduction regime `R₀^C < 1` holds if and only if `u₁max` strictly
exceeds `communityIsolationThreshold β μ S₀ = β * S₀ - μ` (for `0 < μ` and `0 ≤ u₁max`). -/
theorem controlReproductionNumber_lt_one_iff_communityIsolationThreshold
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    controlReproductionNumber β μ u₁max S₀ < 1 ↔
      communityIsolationThreshold β μ S₀ < u₁max := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, communityIsolationThreshold_apply, div_lt_one hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Critical reproduction equality `R₀^C = 1` holds if and only if
`u₁max = communityIsolationThreshold β μ S₀` (for `0 < μ` and `0 ≤ u₁max`). -/
theorem controlReproductionNumber_eq_one_iff_communityIsolationThreshold
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    controlReproductionNumber β μ u₁max S₀ = 1 ↔
      u₁max = communityIsolationThreshold β μ S₀ := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, communityIsolationThreshold_apply,
    div_eq_one_iff_eq hden.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Mitigation reproduction regime `1 ≤ R₀^C` holds if and only if
`u₁max ≤ communityIsolationThreshold β μ S₀` (for `0 < μ` and `0 ≤ u₁max`). -/
theorem one_le_controlReproductionNumber_iff_communityIsolationThreshold
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    1 ≤ controlReproductionNumber β μ u₁max S₀ ↔
      u₁max ≤ communityIsolationThreshold β μ S₀ := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, communityIsolationThreshold_apply, one_le_div hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Supercritical reproduction regime `1 < R₀^C` holds if and only if
`u₁max < communityIsolationThreshold β μ S₀` (for `0 < μ` and `0 ≤ u₁max`). -/
theorem one_lt_controlReproductionNumber_iff_communityIsolationThreshold
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    1 < controlReproductionNumber β μ u₁max S₀ ↔
      u₁max < communityIsolationThreshold β μ S₀ := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, communityIsolationThreshold_apply, one_lt_div hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Elimination/suppression reproduction regime `R₀^C < 1` holds if and only if the community
transmission rate `β` lies strictly below `transmissionThreshold μ u₁max S₀ = (μ + u₁max) / S₀`
(for `0 < μ`, `0 ≤ u₁max`, and `0 < S₀`). -/
theorem controlReproductionNumber_lt_one_iff_transmissionThreshold
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) (hS₀ : 0 < S₀) :
    controlReproductionNumber β μ u₁max S₀ < 1 ↔
      β < transmissionThreshold μ u₁max S₀ := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, transmissionThreshold_apply, div_lt_one hden,
    lt_div_iff₀ hS₀]

/-- Critical reproduction equality `R₀^C = 1` holds if and only if
`β = transmissionThreshold μ u₁max S₀` (for `0 < μ`, `0 ≤ u₁max`, and `0 < S₀`). -/
theorem controlReproductionNumber_eq_one_iff_transmissionThreshold
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) (hS₀ : 0 < S₀) :
    controlReproductionNumber β μ u₁max S₀ = 1 ↔
      β = transmissionThreshold μ u₁max S₀ := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, transmissionThreshold_apply, div_eq_one_iff_eq hden.ne',
    eq_div_iff hS₀.ne']

/-- Mitigation reproduction regime `1 ≤ R₀^C` holds if and only if
`transmissionThreshold μ u₁max S₀ ≤ β` (for `0 < μ`, `0 ≤ u₁max`, and `0 < S₀`). -/
theorem one_le_controlReproductionNumber_iff_transmissionThreshold
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) (hS₀ : 0 < S₀) :
    1 ≤ controlReproductionNumber β μ u₁max S₀ ↔
      transmissionThreshold μ u₁max S₀ ≤ β := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, transmissionThreshold_apply, one_le_div hden,
    div_le_iff₀ hS₀]

/-- Supercritical reproduction regime `1 < R₀^C` holds if and only if
`transmissionThreshold μ u₁max S₀ < β` (for `0 < μ`, `0 ≤ u₁max`, and `0 < S₀`). -/
theorem one_lt_controlReproductionNumber_iff_transmissionThreshold
    {β μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) (hS₀ : 0 < S₀) :
    1 < controlReproductionNumber β μ u₁max S₀ ↔
      transmissionThreshold μ u₁max S₀ < β := by
  have hden : 0 < μ + u₁max := by linarith
  rw [controlReproductionNumber_apply, transmissionThreshold_apply, one_lt_div hden,
    div_lt_iff₀ hS₀]

/-- Strict monotonicity of `controlReproductionNumber` in the transmission rate `β` when `0 < μ`,
`0 ≤ u₁max`, and `0 < S₀`. -/
theorem strictMono_controlReproductionNumber_beta
    {μ u₁max S₀ : ℝ} (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) (hS₀ : 0 < S₀) :
    StrictMono (fun β ↦ controlReproductionNumber β μ u₁max S₀) := by
  have hden : 0 < μ + u₁max := by linarith
  intro β₁ β₂ hlt
  dsimp only
  rw [controlReproductionNumber_apply, controlReproductionNumber_apply]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hS₀) hden

/-- Strict monotonicity of `controlReproductionNumber` in the initial susceptible population `S₀`
when `0 < β`, `0 < μ`, and `0 ≤ u₁max`. -/
theorem strictMono_controlReproductionNumber_initialSusceptible
    {β μ u₁max : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hu₁max : 0 ≤ u₁max) :
    StrictMono (fun S₀ ↦ controlReproductionNumber β μ u₁max S₀) := by
  have hden : 0 < μ + u₁max := by linarith
  intro S₁ S₂ hlt
  dsimp only
  rw [controlReproductionNumber_apply, controlReproductionNumber_apply]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hβ) hden

/-- Strict antitonicity of `controlReproductionNumber` in the community removal rate `μ` on
`(0, ∞)` when `0 < β`, `0 ≤ u₁max`, and `0 < S₀`. -/
theorem strictAntiOn_controlReproductionNumber_recovery
    {β u₁max S₀ : ℝ} (hβ : 0 < β) (hu₁max : 0 ≤ u₁max) (hS₀ : 0 < S₀) :
    StrictAntiOn (fun μ ↦ controlReproductionNumber β μ u₁max S₀) (Ioi 0) := by
  intro μ₁ hμ₁ μ₂ _ hlt
  have hμ₁_pos : 0 < μ₁ := hμ₁
  dsimp only
  rw [controlReproductionNumber_apply, controlReproductionNumber_apply]
  exact div_lt_div_of_pos_left (mul_pos hβ hS₀) (by linarith) (by linarith)

/-- Strict antitonicity of `controlReproductionNumber` in the maximum community isolation rate
`u₁max` on `[0, ∞)` when `0 < β`, `0 < μ`, and `0 < S₀`. -/
theorem strictAntiOn_controlReproductionNumber_isolation
    {β μ S₀ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hS₀ : 0 < S₀) :
    StrictAntiOn (fun u₁max ↦ controlReproductionNumber β μ u₁max S₀) (Ici 0) := by
  intro u₁ hu₁ u₂ _ hlt
  have hu₁_nn : 0 ≤ u₁ := hu₁
  dsimp only
  rw [controlReproductionNumber_apply, controlReproductionNumber_apply]
  exact div_lt_div_of_pos_left (mul_pos hβ hS₀) (by linarith) (by linarith)

end ReproductionAndThresholds

/-! ### 2. Exhaustive and mutually exclusive four-regime strategy classification -/

section StrategyClassification

/-- For any function `U₁` monotone on `[0, T]` (`0 ≤ T`) satisfying the terminal budget bound
`U₁ T ≤ U₁max`, non-exhaustion before `T` together with pointwise budget feasibility on `[0, T]`
is equivalent to strict budget slack `U₁ t < U₁max` on `[0, T)`. -/
theorem no_resurgence_iff_forall_lt_of_monotoneOn {U₁ : ℝ → ℝ} {T U₁max : ℝ}
    (hT : 0 ≤ T) (hmono : MonotoneOn U₁ (Icc 0 T)) (hUT : U₁ T ≤ U₁max) :
    ((∀ t ∈ Icc 0 T, U₁ t ≤ U₁max) ∧ ¬ ∃ t ∈ Ico 0 T, U₁ t = U₁max) ↔
      ∀ t ∈ Ico 0 T, U₁ t < U₁max := by
  constructor
  · rintro ⟨hle, hne⟩ t ht
    exact lt_of_le_of_ne (hle t ⟨ht.1, ht.2.le⟩) fun heq ↦ hne ⟨t, ht, heq⟩
  · intro hlt
    refine ⟨fun t ht ↦ (hmono ht (right_mem_Icc.mpr hT) ht.2).trans hUT, ?_⟩
    rintro ⟨t, ht, heq⟩
    exact (hlt t ht).ne heq

/-- Under monotonicity of `U₁` on `[0, T]` (`0 ≤ T`) and `U₁ T ≤ U₁max`,
`IsEliminationOrSuppression` is equivalent to `R₀^C < 1 ∧ ∀ t ∈ [0, T), U₁ t < U₁max`. -/
theorem isEliminationOrSuppression_iff_forall_lt_of_monotoneOn
    {β μ u₁max U₁max T S₀ : ℝ} {U₁ : ℝ → ℝ}
    (hT : 0 ≤ T) (hmono : MonotoneOn U₁ (Icc 0 T)) (hUT : U₁ T ≤ U₁max) :
    IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ↔
      controlReproductionNumber β μ u₁max S₀ < 1 ∧ ∀ t ∈ Ico 0 T, U₁ t < U₁max := by
  rw [isEliminationOrSuppression_iff, no_resurgence_iff_forall_lt_of_monotoneOn hT hmono hUT]

/-- Under monotonicity of `U₁` on `[0, T]` (`0 ≤ T`) and `U₁ T ≤ U₁max`, `IsMitigation` is
equivalent to `1 ≤ R₀^C ∧ ∀ t ∈ [0, T), U₁ t < U₁max`. -/
theorem isMitigation_iff_forall_lt_of_monotoneOn
    {β μ u₁max U₁max T S₀ : ℝ} {U₁ : ℝ → ℝ}
    (hT : 0 ≤ T) (hmono : MonotoneOn U₁ (Icc 0 T)) (hUT : U₁ T ≤ U₁max) :
    IsMitigation β μ u₁max U₁max T S₀ U₁ ↔
      1 ≤ controlReproductionNumber β μ u₁max S₀ ∧ ∀ t ∈ Ico 0 T, U₁ t < U₁max := by
  rw [isMitigation_iff, no_resurgence_iff_forall_lt_of_monotoneOn hT hmono hUT]

/-- Pairwise mutual exclusivity of all six unordered pairs among the four public health strategy
outcome categories `IsEliminationOrSuppression`, `IsMitigation`,
`IsResurgenceAfterEliminationOrSuppression`, and `IsResurgenceAfterMitigation`. -/
theorem strategy_outcomes_mutually_exclusive
    (β μ u₁max U₁max T S₀ : ℝ) (U₁ : ℝ → ℝ) :
    ¬ (IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ∧
        IsMitigation β μ u₁max U₁max T S₀ U₁) ∧
    ¬ (IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ∧
        IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁) ∧
    ¬ (IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ∧
        IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁) ∧
    ¬ (IsMitigation β μ u₁max U₁max T S₀ U₁ ∧
        IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁) ∧
    ¬ (IsMitigation β μ u₁max U₁max T S₀ U₁ ∧
        IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁) ∧
    ¬ (IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ∧
        IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁) := by
  simp only [isEliminationOrSuppression_iff, isMitigation_iff,
    isResurgenceAfterEliminationOrSuppression_iff, isResurgenceAfterMitigation_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; linarith
  · rintro ⟨⟨_, _, hne⟩, ⟨_, hex⟩⟩; exact hne hex
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; linarith
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; linarith
  · rintro ⟨⟨_, _, hne⟩, ⟨_, hex⟩⟩; exact hne hex
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; linarith

/-- Along any resource-feasible Carathéodory epidemic trajectory on `[0, T]` (`0 ≤ T`), cumulative
community resource consumption satisfies `U₁ t ≤ U₁ T` and `U₁ T ≤ U₁max` (hence `U₁ t ≤ U₁max`)
for all `t ∈ [0, T]`. -/
theorem communityResource_le_of_isResourceFeasible
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hfeas : IsResourceFeasible U₁max U₂max T U₁ U₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∀ t ∈ Icc 0 T, U₁ t ≤ U₁ T ∧ U₁ T ≤ U₁max := by
  have hmono := monotoneOn_communityResource htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  rw [isResourceFeasible_iff] at hfeas
  exact fun t ht ↦ ⟨hmono ht (right_mem_Icc.mpr hT) ht.2, hfeas.1⟩

/-- Exhaustiveness of the four public health strategy categories along any resource-feasible
Carathéodory epidemic trajectory on `[0, T]` (`0 ≤ T`): combined with
`strategy_outcomes_mutually_exclusive`, every resource-feasible trajectory inhabits a unique
category. -/
theorem strategy_outcomes_exhaustive_of_isResourceFeasible
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hfeas : IsResourceFeasible U₁max U₂max T U₁ U₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ∨
      IsMitigation β μ u₁max U₁max T S₀ U₁ ∨
      IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ∨
      IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁ := by
  have hbd := communityResource_le_of_isResourceFeasible htraj hu hfeas hT hβ hp hθ hu₂max
    hS₀ hI₁₀ hI₂₀
  have hle : ∀ t ∈ Icc 0 T, U₁ t ≤ U₁max := fun t ht ↦ (hbd t ht).1.trans (hbd t ht).2
  rcases lt_or_ge (controlReproductionNumber β μ u₁max S₀) 1 with hRC | hRC
  · by_cases hex : ∃ t ∈ Ico 0 T, U₁ t = U₁max
    · exact Or.inr (Or.inr (Or.inl
        ((isResurgenceAfterEliminationOrSuppression_iff _ _ _ _ _ _ _).mpr ⟨hRC, hex⟩)))
    · exact Or.inl ((isEliminationOrSuppression_iff _ _ _ _ _ _ _).mpr ⟨hRC, hle, hex⟩)
  · by_cases hex : ∃ t ∈ Ico 0 T, U₁ t = U₁max
    · exact Or.inr (Or.inr (Or.inr
        ((isResurgenceAfterMitigation_iff _ _ _ _ _ _ _).mpr ⟨hRC, hex⟩)))
    · exact Or.inr (Or.inl ((isMitigation_iff _ _ _ _ _ _ _).mpr ⟨hRC, hle, hex⟩))

/-- Piecewise-differentiable specialization of `strategy_outcomes_exhaustive_of_isResourceFeasible`:
along any admissible, resource-feasible `IsEpidemicTrajectory` on `[0, T]` (`0 ≤ T`), at least one
(hence a unique) public health strategy category holds. -/
theorem strategy_outcomes_exhaustive_of_isEpidemicTrajectory
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsAdmissibleControl u₁max u₂max T u₁ u₂)
    (hfeas : IsResourceFeasible U₁max U₂max T U₁ U₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ∨
      IsMitigation β μ u₁max U₁max T S₀ U₁ ∨
      IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ ∨
      IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁ :=
  strategy_outcomes_exhaustive_of_isResourceFeasible
    ((isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT hu).mp htraj)
    (hu.isMeasurableAdmissibleControl hT) hfeas hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀

end StrategyClassification

/-! ### 3. Analytical resource sufficiency, immediate implementation, and exhaustion mechanisms -/

section ResourceMechanisms

/-- High community resource capacity `u₁max * (S₀ + I₁₀) * T < U₁max` guarantees strict budget
slack `U₁ t < U₁max` throughout `[0, T]` along every measurable admissible Carathéodory epidemic
trajectory. -/
theorem communityResource_lt_of_high_capacity
    {β μ θ p γ u₁max u₂max U₁max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hcap : u₁max * (S₀ + I₁₀) * T < U₁max) :
    ∀ t ∈ Icc 0 T, U₁ t < U₁max := fun t ht ↦
  (communityResource_le_of_isCaratheodoryEpidemicTrajectory htraj hu hT hβ hμ hp hθ hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ t ht).trans_lt hcap

/-- High community resource capacity `u₁max * (S₀ + I₁₀) * T < U₁max` combined with `R₀^C < 1`
guarantees elimination or suppression without resurgence (`IsEliminationOrSuppression`) along any
measurable admissible Carathéodory epidemic trajectory. -/
theorem isEliminationOrSuppression_of_high_capacity
    {β μ θ p γ u₁max u₂max U₁max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hRC : controlReproductionNumber β μ u₁max S₀ < 1)
    (hcap : u₁max * (S₀ + I₁₀) * T < U₁max) :
    IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ := by
  have hlt := communityResource_lt_of_high_capacity htraj hu hT hβ hμ hp hθ hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hcap
  rw [isEliminationOrSuppression_iff]
  refine ⟨hRC, fun t ht ↦ (hlt t ht).le, ?_⟩
  rintro ⟨t, ht, heq⟩
  exact (hlt t ⟨ht.1, ht.2.le⟩).ne heq

/-- High community resource capacity `u₁max * (S₀ + I₁₀) * T < U₁max` combined with `1 ≤ R₀^C`
guarantees mitigation without resurgence (`IsMitigation`) along any measurable admissible
Carathéodory epidemic trajectory. -/
theorem isMitigation_of_high_capacity
    {β μ θ p γ u₁max u₂max U₁max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hRC : 1 ≤ controlReproductionNumber β μ u₁max S₀)
    (hcap : u₁max * (S₀ + I₁₀) * T < U₁max) :
    IsMitigation β μ u₁max U₁max T S₀ U₁ := by
  have hlt := communityResource_lt_of_high_capacity htraj hu hT hβ hμ hp hθ hu₁max hu₂max
    hS₀ hI₁₀ hI₂₀ hcap
  rw [isMitigation_iff]
  refine ⟨hRC, fun t ht ↦ (hlt t ht).le, ?_⟩
  rintro ⟨t, ht, heq⟩
  exact (hlt t ⟨ht.1, ht.2.le⟩).ne heq

private lemma bangBangControl_ae_eq_on_Icc {uMax a b : ℝ} (hab : a ≤ b) :
    bangBangControl uMax a =ᵐ[volume.restrict (Icc 0 a)] bangBangControl uMax b := by
  have hne : ∀ᵐ t ∂volume, t ≠ a := compl_mem_ae_iff.mpr (measure_singleton a)
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t hta ht
  have hlt : t < a := lt_of_le_of_ne ht.2 hta
  rw [bangBangControl_of_lt hlt, bangBangControl_of_lt (hlt.trans_le hab)]

private lemma bangBangControl_ae_eq_const_on_Icc (uMax a : ℝ) :
    bangBangControl uMax a =ᵐ[volume.restrict (Icc 0 a)] fun _ ↦ uMax := by
  have hne : ∀ᵐ t ∂volume, t ≠ a := compl_mem_ae_iff.mpr (measure_singleton a)
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t hta ht
  exact bangBangControl_of_lt (lt_of_le_of_ne ht.2 hta)

/-- Along any Carathéodory epidemic trajectory driven by `u₁ = bangBangControl u₁max τ₁` with
`τ₁ ∈ [0, T]`, cumulative community resource consumption freezes after `τ₁`, so `U₁ T = U₁ τ₁`. -/
theorem communityResource_terminal_eq_at_switch
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ τ₁ : ℝ}
    {u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (bangBangControl u₁max τ₁) u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T (bangBangControl u₁max τ₁) u₂)
    (hτ₁ : τ₁ ∈ Icc 0 T) :
    U₁ T = U₁ τ₁ := by
  have hT : 0 ≤ T := hτ₁.1.trans hτ₁.2
  obtain ⟨hcS, hcI₁, hcI₂, _, _, hint_eq⟩ :=
    (isCaratheodoryEpidemicTrajectory_iff_integral hT hu).mp htraj
  obtain ⟨_, _, _, hiU₁, _⟩ := integrableOn_epidemicRates β μ θ p γ hu hcS hcI₁ hcI₂
  have h1 : IntervalIntegrable
      (fun s ↦ communityResourceRate (I₁ s) (bangBangControl u₁max τ₁ s)) volume 0 τ₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1).mpr
      (hiU₁.mono_set (Icc_subset_Icc_right hτ₁.2))
  have h2 : IntervalIntegrable
      (fun s ↦ communityResourceRate (I₁ s) (bangBangControl u₁max τ₁ s)) volume τ₁ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.2).mpr
      (hiU₁.mono_set (Icc_subset_Icc_left hτ₁.1))
  rw [(hint_eq T (right_mem_Icc.mpr hT)).2.2.2.1, (hint_eq τ₁ hτ₁).2.2.2.1,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hzero : (∫ s in τ₁..T, communityResourceRate (I₁ s) (bangBangControl u₁max τ₁ s)) = 0 := by
    have hcongr : EqOn (fun s ↦ communityResourceRate (I₁ s) (bangBangControl u₁max τ₁ s))
        (fun _ ↦ (0 : ℝ)) (uIcc τ₁ T) := by
      intro s hs
      rw [uIcc_of_le hτ₁.2] at hs
      simp [communityResourceRate_apply, bangBangControl_of_ge hs.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  linarith

private lemma switch_lt_horizon_and_eq_max_of_low_capacity
    {β μ θ p γ u₁max u₂max U₁max T S₀ I₁₀ I₂₀ τ₁ : ℝ}
    {u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (bangBangControl u₁max τ₁) u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T (bangBangControl u₁max τ₁) u₂)
    (hτ₁ : τ₁ ∈ Icc 0 T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hUT : U₁ T ≤ U₁max) (hswitch : τ₁ < T → U₁ T = U₁max)
    (hlow : U₁max < u₁max * I₁₀ * T * Real.exp (-(μ + u₁max) * T)) :
    τ₁ ∈ Ico 0 T ∧ U₁ τ₁ = U₁max := by
  have hT : 0 ≤ T := hτ₁.1.trans hτ₁.2
  have hτ_lt : τ₁ < T := by
    by_contra hnot
    have hτ_eq : τ₁ = T := le_antisymm hτ₁.2 (not_lt.mp hnot)
    subst hτ_eq
    have hge := communityResource_terminal_ge_of_eq_max htraj hu hT hβ hμ hp hθ hu₁max hu₂max
      hS₀ hI₁₀ hI₂₀ (bangBangControl_ae_eq_const_on_Icc u₁max τ₁)
    linarith
  have hUT_eq : U₁ T = U₁max := hswitch hτ_lt
  have hfreeze := communityResource_terminal_eq_at_switch htraj hu hτ₁
  exact ⟨⟨hτ₁.1, hτ_lt⟩, hfreeze.symm.trans hUT_eq⟩

/-- Under immediate implementation `u₁ = bangBangControl u₁max τ₁` (`τ₁ ∈ [0, T]`) with terminal
feasibility `U₁ T ≤ U₁max` and budget saturation `τ₁ < T → U₁ T = U₁max`, a positive but
insufficient budget `0 < U₁max < u₁max * I₁₀ * T * exp (-(μ + u₁max) * T)` forces interior
switching `τ₁ ∈ (0, T)` with exact exhaustion `U₁ τ₁ = U₁max`. -/
theorem exhaustion_before_horizon_of_low_capacity
    {β μ θ p γ u₁max u₂max U₁max T S₀ I₁₀ I₂₀ τ₁ : ℝ}
    {u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (bangBangControl u₁max τ₁) u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T (bangBangControl u₁max τ₁) u₂)
    (hτ₁ : τ₁ ∈ Icc 0 T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hU₁max : 0 < U₁max) (hUT : U₁ T ≤ U₁max) (hswitch : τ₁ < T → U₁ T = U₁max)
    (hlow : U₁max < u₁max * I₁₀ * T * Real.exp (-(μ + u₁max) * T)) :
    τ₁ ∈ Ioo 0 T ∧ U₁ τ₁ = U₁max := by
  obtain ⟨hτ_Ico, hUτ⟩ := switch_lt_horizon_and_eq_max_of_low_capacity htraj hu hτ₁
    hβ hμ hp hθ hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hUT hswitch hlow
  have hU0 : U₁ 0 = 0 := ((isCaratheodoryEpidemicTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    htraj).2.2.2.1
  have h0_lt : 0 < τ₁ := by
    refine lt_of_le_of_ne hτ_Ico.1 ?_
    intro h0
    rw [← h0, hU0] at hUτ
    linarith
  exact ⟨⟨h0_lt, hτ_Ico.2⟩, hUτ⟩

/-- Low community resource capacity `U₁max < u₁max * I₁₀ * T * exp (-(μ + u₁max) * T)` under
immediate implementation `u₁ = bangBangControl u₁max τ₁` (`τ₁ ∈ [0, T]`, `U₁ T ≤ U₁max`,
`τ₁ < T → U₁ T = U₁max`) in the regime `R₀^C < 1` forces resurgence after elimination or
suppression (`IsResurgenceAfterEliminationOrSuppression`). -/
theorem isResurgenceAfterEliminationOrSuppression_of_low_capacity
    {β μ θ p γ u₁max u₂max U₁max T S₀ I₁₀ I₂₀ τ₁ : ℝ}
    {u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (bangBangControl u₁max τ₁) u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T (bangBangControl u₁max τ₁) u₂)
    (hτ₁ : τ₁ ∈ Icc 0 T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hUT : U₁ T ≤ U₁max) (hswitch : τ₁ < T → U₁ T = U₁max)
    (hRC : controlReproductionNumber β μ u₁max S₀ < 1)
    (hlow : U₁max < u₁max * I₁₀ * T * Real.exp (-(μ + u₁max) * T)) :
    IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ := by
  obtain ⟨hτ_Ico, hUτ⟩ := switch_lt_horizon_and_eq_max_of_low_capacity htraj hu hτ₁
    hβ hμ hp hθ hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hUT hswitch hlow
  exact (isResurgenceAfterEliminationOrSuppression_iff _ _ _ _ _ _ _).mpr ⟨hRC, τ₁, hτ_Ico, hUτ⟩

/-- Low community resource capacity `U₁max < u₁max * I₁₀ * T * exp (-(μ + u₁max) * T)` under
immediate implementation `u₁ = bangBangControl u₁max τ₁` (`τ₁ ∈ [0, T]`, `U₁ T ≤ U₁max`,
`τ₁ < T → U₁ T = U₁max`) in the regime `1 ≤ R₀^C` forces resurgence after mitigation
(`IsResurgenceAfterMitigation`). -/
theorem isResurgenceAfterMitigation_of_low_capacity
    {β μ θ p γ u₁max u₂max U₁max T S₀ I₁₀ I₂₀ τ₁ : ℝ}
    {u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (bangBangControl u₁max τ₁) u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T (bangBangControl u₁max τ₁) u₂)
    (hτ₁ : τ₁ ∈ Icc 0 T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hUT : U₁ T ≤ U₁max) (hswitch : τ₁ < T → U₁ T = U₁max)
    (hRC : 1 ≤ controlReproductionNumber β μ u₁max S₀)
    (hlow : U₁max < u₁max * I₁₀ * T * Real.exp (-(μ + u₁max) * T)) :
    IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁ := by
  obtain ⟨hτ_Ico, hUτ⟩ := switch_lt_horizon_and_eq_max_of_low_capacity htraj hu hτ₁
    hβ hμ hp hθ hu₁max hu₂max hS₀ hI₁₀ hI₂₀ hUT hswitch hlow
  exact (isResurgenceAfterMitigation_iff _ _ _ _ _ _ _).mpr ⟨hRC, τ₁, hτ_Ico, hUτ⟩

private lemma isCaratheodoryEpidemicTrajectory_mono_right
    {β μ θ p γ T t₁ S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (ht₁ : t₁ ∈ Icc 0 T) :
    IsCaratheodoryEpidemicTrajectory β μ θ p γ t₁ S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ := by
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
  have hsub_u : uIcc 0 t₁ ⊆ uIcc 0 T := by rwa [uIcc_of_le ht₁.1, uIcc_of_le hT]
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj ⊢
  rcases htraj with ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, hacS, hacI₁, hacI₂, hacU₁, hacU₂, hderiv⟩
  exact ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, hacS.mono hsub_u, hacI₁.mono hsub_u, hacI₂.mono hsub_u,
    hacU₁.mono hsub_u, hacU₂.mono hsub_u, ae_restrict_of_ae_restrict_of_subset hsub hderiv⟩

private lemma isMeasurableAdmissibleControl_mono_right
    {u₁max u₂max T t₁ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) (ht₁ : t₁ ∈ Icc 0 T) :
    IsMeasurableAdmissibleControl u₁max u₂max t₁ u₁ u₂ := by
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
  rw [isMeasurableAdmissibleControl_iff] at hu ⊢
  exact ⟨hu.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    hu.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    ae_restrict_of_ae_restrict_of_subset hsub hu.2.2.1,
    ae_restrict_of_ae_restrict_of_subset hsub hu.2.2.2⟩

private lemma travellerResource_terminal_bangBang_eq
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ τ₂ : ℝ}
    {u₁ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      u₁ (bangBangControl u₂max τ₂) S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ (bangBangControl u₂max τ₂))
    (hτ₂ : τ₂ ∈ Icc 0 T) :
    U₂ T = θ * u₂max * τ₂ := by
  have hT : 0 ≤ T := hτ₂.1.trans hτ₂.2
  obtain ⟨hcS, hcI₁, hcI₂, _, _, hint_eq⟩ :=
    (isCaratheodoryEpidemicTrajectory_iff_integral hT hu).mp htraj
  obtain ⟨_, _, _, _, hiU₂⟩ := integrableOn_epidemicRates β μ θ p γ hu hcS hcI₁ hcI₂
  have h1 : IntervalIntegrable
      (fun s ↦ travellerResourceRate θ (bangBangControl u₂max τ₂ s)) volume 0 τ₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₂.1).mpr
      (hiU₂.mono_set (Icc_subset_Icc_right hτ₂.2))
  have h2 : IntervalIntegrable
      (fun s ↦ travellerResourceRate θ (bangBangControl u₂max τ₂ s)) volume τ₂ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₂.2).mpr
      (hiU₂.mono_set (Icc_subset_Icc_left hτ₂.1))
  rw [(hint_eq T (right_mem_Icc.mpr hT)).2.2.2.2,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint1 : (∫ s in (0 : ℝ)..τ₂, travellerResourceRate θ (bangBangControl u₂max τ₂ s)) =
      θ * u₂max * τ₂ := by
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 τ₂ →
        travellerResourceRate θ (bangBangControl u₂max τ₂ s) = θ * u₂max := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton τ₂)] with s hsne hs
      rw [uIoc_of_le hτ₂.1] at hs
      have hslt : s < τ₂ := lt_of_le_of_ne hs.2 hsne
      simp [travellerResourceRate_apply, bangBangControl_of_lt hslt]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    ring
  have hint2 : (∫ s in τ₂..T, travellerResourceRate θ (bangBangControl u₂max τ₂ s)) = 0 := by
    have hcongr : EqOn (fun s ↦ travellerResourceRate θ (bangBangControl u₂max τ₂ s))
        (fun _ ↦ (0 : ℝ)) (uIcc τ₂ T) := by
      intro s hs
      rw [uIcc_of_le hτ₂.2] at hs
      simp [travellerResourceRate_apply, bangBangControl_of_ge hs.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hint1, hint2, add_zero]

/-- Existence of an admissible, resource-feasible immediate-implementation trajectory: for any
positive epidemiological parameters and budgets, there exist switching times `τ₁, τ₂ ∈ [0, T]` and
a piecewise-differentiable `IsEpidemicTrajectory` driven by
`(bangBangControl u₁max τ₁, bangBangControl u₂max τ₂)` that is resource-feasible and switches off
each control before `T` only upon exact resource exhaustion. -/
theorem exists_immediateImplementation_trajectory
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∃ τ₁ ∈ Icc 0 T, ∃ τ₂ ∈ Icc 0 T, ∃ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
      IsAdmissibleControl u₁max u₂max T
        (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) ∧
      IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
        (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) S I₁ I₂ U₁ U₂ ∧
      IsResourceFeasible U₁max U₂max T U₁ U₂ ∧
      (τ₁ < T → U₁ T = U₁max) ∧
      (τ₂ < T → U₂ T = U₂max) := by
  have hθu₂_pos : 0 < θ * u₂max := mul_pos hθ hu₂max.1
  let τ₂ : ℝ := min T (U₂max / (θ * u₂max))
  have hτ₂_mem : τ₂ ∈ Icc 0 T := ⟨le_min hT.le (div_nonneg hU₂max.le hθu₂_pos.le), min_le_left _ _⟩
  have hu₂_Ico : u₂max ∈ Ico 0 1 := ⟨hu₂max.1.le, hu₂max.2⟩
  have hu_full : IsAdmissibleControl u₁max u₂max T
      (bangBangControl u₁max T) (bangBangControl u₂max τ₂) :=
    isAdmissibleControl_bangBangControl hu₁max.le hu₂max.1.le
  obtain ⟨Sf, I₁f, I₂f, U₁f, U₂f, htraj_f⟩ := exists_isEpidemicTrajectory hT.le hβ hμ hθ hp hγ
    hu₁max.le hu₂_Ico hS₀ hI₁₀ hI₂₀ hu_full
  have hcar_f : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (bangBangControl u₁max T) (bangBangControl u₂max τ₂) Sf I₁f I₂f U₁f U₂f :=
    (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT.le hu_full).mp htraj_f
  have hU₂_check : ∀ {τ₁ : ℝ} {S I₁ I₂ U₁ U₂ : ℝ → ℝ},
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
        (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) S I₁ I₂ U₁ U₂ →
      IsMeasurableAdmissibleControl u₁max u₂max T
        (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) →
      U₂ T ≤ U₂max ∧ (τ₂ < T → U₂ T = U₂max) := by
    intro τ₁ S I₁ I₂ U₁ U₂ hcar hum
    have hU₂T := travellerResource_terminal_bangBang_eq hcar hum hτ₂_mem
    refine ⟨?_, fun hlt ↦ ?_⟩
    · rw [hU₂T]
      calc θ * u₂max * τ₂ ≤ θ * u₂max * (U₂max / (θ * u₂max)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hθu₂_pos.le
        _ = U₂max := mul_div_cancel₀ U₂max hθu₂_pos.ne'
    · have hle : U₂max / (θ * u₂max) ≤ T := by
        by_contra hgt
        have heq : τ₂ = T := min_eq_left (not_le.mp hgt).le
        exact hlt.ne heq
      rw [hU₂T, show τ₂ = U₂max / (θ * u₂max) from min_eq_right hle,
        mul_div_cancel₀ U₂max hθu₂_pos.ne']
  rcases le_or_gt (U₁f T) U₁max with hUf_le | hUf_gt
  · obtain ⟨hU₂_le, hU₂_sw⟩ := hU₂_check hcar_f (hu_full.isMeasurableAdmissibleControl hT.le)
    refine ⟨T, right_mem_Icc.mpr hT.le, τ₂, hτ₂_mem, Sf, I₁f, I₂f, U₁f, U₂f,
      hu_full, htraj_f, (isResourceFeasible_iff _ _ _ _ _).mpr ⟨hUf_le, hU₂_le⟩,
      fun hlt ↦ (lt_irrefl T hlt).elim, hU₂_sw⟩
  · have htraj_f_unfold := (isEpidemicTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp htraj_f
    have hUf0 : U₁f 0 = 0 := htraj_f_unfold.2.2.2.1
    have hcUf : ContinuousOn U₁f (Icc 0 T) := htraj_f_unfold.2.2.2.2.2.2.2.2.1
    have hmem_val : U₁max ∈ Icc (U₁f 0) (U₁f T) := ⟨by linarith, hUf_gt.le⟩
    obtain ⟨τ₁, hτ₁_mem, hUf_τ₁⟩ := intermediate_value_Icc hT.le hcUf hmem_val
    have hu_sw : IsAdmissibleControl u₁max u₂max T
        (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) :=
      isAdmissibleControl_bangBangControl hu₁max.le hu₂max.1.le
    obtain ⟨S, I₁, I₂, U₁, U₂, htraj⟩ := exists_isEpidemicTrajectory hT.le hβ hμ hθ hp hγ
      hu₁max.le hu₂_Ico hS₀ hI₁₀ hI₂₀ hu_sw
    have hcar : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
        (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) S I₁ I₂ U₁ U₂ :=
      (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT.le hu_sw).mp htraj
    have hum_sw := hu_sw.isMeasurableAdmissibleControl hT.le
    have hum_full := hu_full.isMeasurableAdmissibleControl hT.le
    have h_eqOn := eqOn_of_isCaratheodoryEpidemicTrajectory hτ₁_mem.1 hβ hμ hθ hp hγ
      hu₁max.le hu₂_Ico hS₀ hI₁₀ hI₂₀
      (isMeasurableAdmissibleControl_mono_right hum_sw hτ₁_mem)
      (isMeasurableAdmissibleControl_mono_right hum_full hτ₁_mem)
      (bangBangControl_ae_eq_on_Icc hτ₁_mem.2) Filter.EventuallyEq.rfl
      (isCaratheodoryEpidemicTrajectory_mono_right hcar hτ₁_mem)
      (isCaratheodoryEpidemicTrajectory_mono_right hcar_f hτ₁_mem)
    have hU₁_τ₁ : U₁ τ₁ = U₁max :=
      (h_eqOn.2.2.2.1 (right_mem_Icc.mpr hτ₁_mem.1)).trans hUf_τ₁
    have hU₁_T : U₁ T = U₁max :=
      (communityResource_terminal_eq_at_switch hcar hum_sw hτ₁_mem).trans hU₁_τ₁
    obtain ⟨hU₂_le, hU₂_sw⟩ := hU₂_check hcar hum_sw
    refine ⟨τ₁, hτ₁_mem, τ₂, hτ₂_mem, S, I₁, I₂, U₁, U₂, hu_sw, htraj,
      (isResourceFeasible_iff _ _ _ _ _).mpr ⟨hU₁_T.le, hU₂_le⟩, fun _ ↦ hU₁_T, hU₂_sw⟩

end ResourceMechanisms

/-! ### 4. Default parameters and concrete non-vacuity witnesses for all four regimes -/

section DefaultParametersAndWitnesses

/-- Default total community population size `N = 10000`. -/
def defaultPopN : ℝ := 10000

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultPopN`. -/
theorem defaultPopN_def : defaultPopN = 10000 := rfl

@[simp, grind =]
theorem defaultPopN_eq : defaultPopN = 10000 := rfl

/-- Default initial infectious community prevalence `I₁(0) = 1`. -/
def defaultI1Init : ℝ := 1

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultI1Init`. -/
theorem defaultI1Init_def : defaultI1Init = 1 := rfl

@[simp, grind =]
theorem defaultI1Init_eq : defaultI1Init = 1 := rfl

/-- Default initial susceptible community population `S(0) = 9999 = N - I₁(0)`. -/
def defaultSInit : ℝ := 9999

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultSInit`. -/
theorem defaultSInit_def : defaultSInit = 9999 := rfl

@[simp, grind =]
theorem defaultSInit_eq : defaultSInit = 9999 := rfl

/-- Default daily community removal rate `μ = 1 / 10`. -/
noncomputable def defaultMu : ℝ := 1 / 10

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultMu`. -/
theorem defaultMu_def : defaultMu = 1 / 10 := rfl

@[simp, grind =]
theorem defaultMu_eq : defaultMu = 1 / 10 := rfl

/-- Default community transmission rate `β = 2 * (1 / 10) / 9999 = R₀ * μ / S(0)`. -/
noncomputable def defaultBeta : ℝ := 2 * (1 / 10) / 9999

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultBeta`. -/
theorem defaultBeta_def : defaultBeta = 2 * (1 / 10) / 9999 := rfl

@[simp, grind =]
theorem defaultBeta_eq : defaultBeta = 2 * (1 / 10) / 9999 := rfl

/-- Default infected fraction among arriving travellers `p = 1 / 1000`. -/
noncomputable def defaultP : ℝ := 1 / 1000

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultP`. -/
theorem defaultP_def : defaultP = 1 / 1000 := rfl

@[simp, grind =]
theorem defaultP_eq : defaultP = 1 / 1000 := rfl

/-- Default daily traveller arrival rate `θ = 500`. -/
def defaultTheta : ℝ := 500

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultTheta`. -/
theorem defaultTheta_def : defaultTheta = 500 := rfl

@[simp, grind =]
theorem defaultTheta_eq : defaultTheta = 500 := rfl

/-- Default daily traveller removal rate `γ = 1 / 5 = 2 * μ`. -/
noncomputable def defaultGamma : ℝ := 1 / 5

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultGamma`. -/
theorem defaultGamma_def : defaultGamma = 1 / 5 := rfl

@[simp, grind =]
theorem defaultGamma_eq : defaultGamma = 1 / 5 := rfl

/-- Default maximum daily community isolation rate `u₁max = 3 / 20` (`0.15` per day). -/
noncomputable def defaultU1Max : ℝ := 3 / 20

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultU1Max`. -/
theorem defaultU1Max_def : defaultU1Max = 3 / 20 := rfl

@[simp, grind =]
theorem defaultU1Max_eq : defaultU1Max = 3 / 20 := rfl

/-- Default maximum traveller isolation probability `u₂max = 99 / 100` (`0.99`). -/
noncomputable def defaultU2Max : ℝ := 99 / 100

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultU2Max`. -/
theorem defaultU2Max_def : defaultU2Max = 99 / 100 := rfl

@[simp, grind =]
theorem defaultU2Max_eq : defaultU2Max = 99 / 100 := rfl

/-- Default total community isolation resource budget `U₁max = 1000`. -/
def defaultU1Budget : ℝ := 1000

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultU1Budget`. -/
theorem defaultU1Budget_def : defaultU1Budget = 1000 := rfl

@[simp, grind =]
theorem defaultU1Budget_eq : defaultU1Budget = 1000 := rfl

/-- Default total traveller isolation resource budget `U₂max = (4 / 5) * 365 * 500`. -/
noncomputable def defaultU2Budget : ℝ := (4 / 5) * 365 * 500

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultU2Budget`. -/
theorem defaultU2Budget_def : defaultU2Budget = (4 / 5) * 365 * 500 := rfl

@[simp, grind =]
theorem defaultU2Budget_eq : defaultU2Budget = (4 / 5) * 365 * 500 := rfl

/-- Default initial non-isolating infectious traveller prevalence
`I₂(0) = (1 / 1000) * 500 / (1 / 5) = p * θ / γ`. -/
noncomputable def defaultI2Init : ℝ := (1 / 1000) * 500 / (1 / 5)

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultI2Init`. -/
theorem defaultI2Init_def : defaultI2Init = (1 / 1000) * 500 / (1 / 5) := rfl

@[simp, grind =]
theorem defaultI2Init_eq : defaultI2Init = (1 / 1000) * 500 / (1 / 5) := rfl

/-- Default epidemic control horizon `T = 365` days. -/
def defaultHorizon : ℝ := 365

/-- Definitional unfolding of `Papers.arxiv_2608_08956.defaultHorizon`. -/
theorem defaultHorizon_def : defaultHorizon = 365 := rfl

@[simp, grind =]
theorem defaultHorizon_eq : defaultHorizon = 365 := rfl

/-- Simultaneous verification of all standing epidemiological domain hypotheses, structural
defining relations, reproduction numbers (`R₀ = 2`, `R₀^C = 4 / 5 < 1`), critical thresholds
(`u₁max^thres = 1 / 10`, `β^thres = 1 / 39996`), and alternative community isolation benchmarks
(`u₁max = 3 / 10 ⟹ R₀^C = 1 / 2 < 1`; `u₁max = 7 / 100 ⟹ R₀^C = 20 / 17 > 1`) for the default
parameters. -/
theorem defaultParams_in_domain_and_reproduction :
    0 < defaultBeta ∧
    0 < defaultMu ∧
    0 < defaultTheta ∧
    defaultP ∈ Ioo 0 1 ∧
    defaultMu < defaultGamma ∧
    0 < defaultU1Max ∧
    defaultU2Max ∈ Ioo 0 1 ∧
    0 < defaultU1Budget ∧
    0 < defaultU2Budget ∧
    0 < defaultSInit ∧
    0 < defaultI1Init ∧
    0 < defaultI2Init ∧
    0 < defaultHorizon ∧
    defaultSInit = defaultPopN - defaultI1Init ∧
    defaultGamma = 2 * defaultMu ∧
    defaultU2Budget = (4 / 5) * defaultHorizon * defaultTheta ∧
    defaultI2Init = defaultP * defaultTheta / defaultGamma ∧
    basicReproductionNumber defaultBeta defaultMu defaultSInit = 2 ∧
    controlReproductionNumber defaultBeta defaultMu defaultU1Max defaultSInit = 4 / 5 ∧
    controlReproductionNumber defaultBeta defaultMu defaultU1Max defaultSInit < 1 ∧
    communityIsolationThreshold defaultBeta defaultMu defaultSInit = 1 / 10 ∧
    transmissionThreshold defaultMu defaultU1Max defaultSInit = 1 / 39996 ∧
    controlReproductionNumber defaultBeta defaultMu (3 / 10) defaultSInit = 1 / 2 ∧
    controlReproductionNumber defaultBeta defaultMu (3 / 10) defaultSInit < 1 ∧
    controlReproductionNumber defaultBeta defaultMu (7 / 100) defaultSInit = 20 / 17 ∧
    1 < controlReproductionNumber defaultBeta defaultMu (7 / 100) defaultSInit := by
  simp only [defaultBeta_eq, defaultMu_eq, defaultTheta_eq, defaultP_eq, defaultGamma_eq,
    defaultU1Max_eq, defaultU2Max_eq, defaultU1Budget_eq, defaultU2Budget_eq, defaultSInit_eq,
    defaultPopN_eq, defaultI1Init_eq, defaultI2Init_eq, defaultHorizon_eq,
    basicReproductionNumber_apply, controlReproductionNumber_apply,
    communityIsolationThreshold_apply, transmissionThreshold_apply, mem_Ioo]
  norm_num

/-- Concrete intended-domain inhabitation witness for **elimination or suppression without
resurgence** (`IsEliminationOrSuppression`): there exist parameters satisfying every standing model
inequality and an admissible, resource-feasible `IsEpidemicTrajectory` in the
`IsEliminationOrSuppression` regime. -/
theorem exists_eliminationOrSuppression_witness :
    ∃ (β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ)
      (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ),
      0 < β ∧ 0 < μ ∧ 0 < θ ∧ p ∈ Ioo 0 1 ∧ μ < γ ∧
      0 < u₁max ∧ u₂max ∈ Ioo 0 1 ∧ 0 < U₁max ∧ 0 < U₂max ∧
      0 < S₀ ∧ 0 < I₁₀ ∧ 0 < I₂₀ ∧ 0 < T ∧
      IsAdmissibleControl u₁max u₂max T u₁ u₂ ∧
      IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ∧
      IsResourceFeasible U₁max U₂max T U₁ U₂ ∧
      IsEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ := by
  have hd := defaultParams_in_domain_and_reproduction
  let U₁max : ℝ := 600000
  let U₂max : ℝ := 200000
  have hU₁max : 0 < U₁max := by norm_num [U₁max]
  have hU₂max : 0 < U₂max := by norm_num [U₂max]
  obtain ⟨τ₁, _, τ₂, _, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, _, _⟩ :=
    exists_immediateImplementation_trajectory hd.2.2.2.2.2.2.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1
      hd.2.2.2.1 (hd.2.1.trans hd.2.2.2.2.1) hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hU₁max hU₂max
      hd.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_nn : 0 ≤ defaultHorizon := hd.2.2.2.2.2.2.2.2.2.2.2.2.1.le
  have hcar := (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT_nn hu).mp htraj
  have hcap : defaultU1Max * (defaultSInit + defaultI1Init) * defaultHorizon < U₁max := by
    simp only [defaultU1Max_eq, defaultSInit_eq, defaultI1Init_eq, defaultHorizon_eq, U₁max]
    norm_num
  have helim := isEliminationOrSuppression_of_high_capacity hcar
    (hu.isMeasurableAdmissibleControl hT_nn) hT_nn hd.1.le hd.2.1.le hd.2.2.2.1.1.le hd.2.2.1.le
    hd.2.2.2.2.2.1.le hd.2.2.2.2.2.2.1.2.le hd.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.1
    hd.2.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcap
  exact ⟨defaultBeta, defaultMu, defaultTheta, defaultP, defaultGamma, defaultU1Max, defaultU2Max,
    U₁max, U₂max, defaultHorizon, defaultSInit, defaultI1Init, defaultI2Init,
    bangBangControl defaultU1Max τ₁, bangBangControl defaultU2Max τ₂, S, I₁, I₂, U₁, U₂,
    hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hU₁max, hU₂max, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hu, htraj, hfeas, helim⟩

/-- Concrete intended-domain inhabitation witness for **mitigation without resurgence**
(`IsMitigation`): there exist parameters satisfying every standing model inequality and an
admissible, resource-feasible `IsEpidemicTrajectory` in the `IsMitigation` regime. -/
theorem exists_mitigation_witness :
    ∃ (β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ)
      (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ),
      0 < β ∧ 0 < μ ∧ 0 < θ ∧ p ∈ Ioo 0 1 ∧ μ < γ ∧
      0 < u₁max ∧ u₂max ∈ Ioo 0 1 ∧ 0 < U₁max ∧ 0 < U₂max ∧
      0 < S₀ ∧ 0 < I₁₀ ∧ 0 < I₂₀ ∧ 0 < T ∧
      IsAdmissibleControl u₁max u₂max T u₁ u₂ ∧
      IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ∧
      IsResourceFeasible U₁max U₂max T U₁ U₂ ∧
      IsMitigation β μ u₁max U₁max T S₀ U₁ := by
  have hd := defaultParams_in_domain_and_reproduction
  let u₁max : ℝ := 7 / 100
  let U₁max : ℝ := 300000
  let U₂max : ℝ := 200000
  have hu₁max : 0 < u₁max := by norm_num [u₁max]
  have hU₁max : 0 < U₁max := by norm_num [U₁max]
  have hU₂max : 0 < U₂max := by norm_num [U₂max]
  obtain ⟨τ₁, _, τ₂, _, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, _, _⟩ :=
    exists_immediateImplementation_trajectory hd.2.2.2.2.2.2.2.2.2.2.2.2.1 hd.1 hd.2.1 hd.2.2.1
      hd.2.2.2.1 (hd.2.1.trans hd.2.2.2.2.1) hu₁max hd.2.2.2.2.2.2.1 hU₁max hU₂max
      hd.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_nn : 0 ≤ defaultHorizon := hd.2.2.2.2.2.2.2.2.2.2.2.2.1.le
  have hcar := (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT_nn hu).mp htraj
  have hcap : u₁max * (defaultSInit + defaultI1Init) * defaultHorizon < U₁max := by
    simp only [u₁max, defaultSInit_eq, defaultI1Init_eq, defaultHorizon_eq, U₁max]
    norm_num
  have hRC : 1 ≤ controlReproductionNumber defaultBeta defaultMu u₁max defaultSInit :=
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le
  have hmit := isMitigation_of_high_capacity hcar (hu.isMeasurableAdmissibleControl hT_nn) hT_nn
    hd.1.le hd.2.1.le hd.2.2.2.1.1.le hd.2.2.1.le hu₁max.le hd.2.2.2.2.2.2.1.2.le
    hd.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.2.1 hRC hcap
  exact ⟨defaultBeta, defaultMu, defaultTheta, defaultP, defaultGamma, u₁max, defaultU2Max,
    U₁max, U₂max, defaultHorizon, defaultSInit, defaultI1Init, defaultI2Init,
    bangBangControl u₁max τ₁, bangBangControl defaultU2Max τ₂, S, I₁, I₂, U₁, U₂,
    hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hu₁max, hd.2.2.2.2.2.2.1,
    hU₁max, hU₂max, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hu, htraj, hfeas, hmit⟩

private lemma exists_low_capacity_trajectory_for_beta {β : ℝ} (hβ : 0 < β) :
    ∃ τ₁ ∈ Icc (0 : ℝ) 1, ∃ τ₂ ∈ Icc (0 : ℝ) 1, ∃ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
      IsAdmissibleControl (1 / 4) (1 / 2) 1
        (bangBangControl (1 / 4) τ₁) (bangBangControl (1 / 2) τ₂) ∧
      IsEpidemicTrajectory β (1 / 4) 10 (1 / 10) (1 / 2) 1 100 10 1
        (bangBangControl (1 / 4) τ₁) (bangBangControl (1 / 2) τ₂) S I₁ I₂ U₁ U₂ ∧
      IsResourceFeasible 1 10 1 U₁ U₂ ∧
      (τ₁ < 1 → U₁ 1 = 1) ∧
      (1 : ℝ) < (1 / 4 : ℝ) * 10 * 1 * Real.exp (-((1 / 4 : ℝ) + 1 / 4) * 1) := by
  have hp : (1 / 10 : ℝ) ∈ Ioo 0 1 := by simp only [mem_Ioo]; norm_num
  have hu₂max : (1 / 2 : ℝ) ∈ Ioo 0 1 := by simp only [mem_Ioo]; norm_num
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, hsw₁, _⟩ :=
    exists_immediateImplementation_trajectory (by norm_num : (0 : ℝ) < 1) hβ
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 10) hp
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4) hu₂max
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1)
  have hlow : (1 : ℝ) < (1 / 4 : ℝ) * 10 * 1 * Real.exp (-((1 / 4 : ℝ) + 1 / 4) * 1) := by
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-((1 / 4 : ℝ) + 1 / 4) * 1) := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have heq : -((1 / 4 : ℝ) + 1 / 4) * 1 = -(1 / 2 : ℝ) := by norm_num
      rw [heq]
      linarith
    nlinarith
  exact ⟨τ₁, hτ₁, τ₂, hτ₂, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, hsw₁, hlow⟩

/-- Concrete intended-domain inhabitation witness for **resurgence after elimination or
suppression** (`IsResurgenceAfterEliminationOrSuppression`): there exist parameters satisfying
every standing model inequality and an admissible, resource-feasible `IsEpidemicTrajectory` in the
`IsResurgenceAfterEliminationOrSuppression` regime. -/
theorem exists_resurgenceAfterEliminationOrSuppression_witness :
    ∃ (β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ)
      (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ),
      0 < β ∧ 0 < μ ∧ 0 < θ ∧ p ∈ Ioo 0 1 ∧ μ < γ ∧
      0 < u₁max ∧ u₂max ∈ Ioo 0 1 ∧ 0 < U₁max ∧ 0 < U₂max ∧
      0 < S₀ ∧ 0 < I₁₀ ∧ 0 < I₂₀ ∧ 0 < T ∧
      IsAdmissibleControl u₁max u₂max T u₁ u₂ ∧
      IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ∧
      IsResourceFeasible U₁max U₂max T U₁ U₂ ∧
      IsResurgenceAfterEliminationOrSuppression β μ u₁max U₁max T S₀ U₁ := by
  have hβ : (0 : ℝ) < 3 / 800 := by norm_num
  obtain ⟨τ₁, hτ₁, τ₂, _, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, hsw₁, hlow⟩ :=
    exists_low_capacity_trajectory_for_beta hβ
  have hT_nn : (0 : ℝ) ≤ 1 := by norm_num
  have hcar := (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT_nn hu).mp htraj
  have hRC : controlReproductionNumber (3 / 800) (1 / 4) (1 / 4) 100 < 1 := by
    rw [controlReproductionNumber_apply]
    norm_num
  have hres := isResurgenceAfterEliminationOrSuppression_of_low_capacity hcar
    (hu.isMeasurableAdmissibleControl hT_nn) hτ₁ hβ.le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((isResourceFeasible_iff _ _ _ _ _).mp hfeas).1 hsw₁ hRC hlow
  refine ⟨3 / 800, 1 / 4, 10, 1 / 10, 1 / 2, 1 / 4, 1 / 2, 1, 10, 1, 100, 10, 1,
    bangBangControl (1 / 4) τ₁, bangBangControl (1 / 2) τ₂, S, I₁, I₂, U₁, U₂,
    hβ, by norm_num, by norm_num, by simp only [mem_Ioo]; norm_num, by norm_num, by norm_num,
    by simp only [mem_Ioo]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hu, htraj, hfeas, hres⟩

/-- Concrete intended-domain inhabitation witness for **resurgence after mitigation**
(`IsResurgenceAfterMitigation`): there exist parameters satisfying every standing model inequality
and an admissible, resource-feasible `IsEpidemicTrajectory` in the `IsResurgenceAfterMitigation`
regime. -/
theorem exists_resurgenceAfterMitigation_witness :
    ∃ (β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ)
      (u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ),
      0 < β ∧ 0 < μ ∧ 0 < θ ∧ p ∈ Ioo 0 1 ∧ μ < γ ∧
      0 < u₁max ∧ u₂max ∈ Ioo 0 1 ∧ 0 < U₁max ∧ 0 < U₂max ∧
      0 < S₀ ∧ 0 < I₁₀ ∧ 0 < I₂₀ ∧ 0 < T ∧
      IsAdmissibleControl u₁max u₂max T u₁ u₂ ∧
      IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ∧
      IsResourceFeasible U₁max U₂max T U₁ U₂ ∧
      IsResurgenceAfterMitigation β μ u₁max U₁max T S₀ U₁ := by
  have hβ : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨τ₁, hτ₁, τ₂, _, S, I₁, I₂, U₁, U₂, hu, htraj, hfeas, hsw₁, hlow⟩ :=
    exists_low_capacity_trajectory_for_beta hβ
  have hT_nn : (0 : ℝ) ≤ 1 := by norm_num
  have hcar := (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT_nn hu).mp htraj
  have hRC : 1 ≤ controlReproductionNumber (1 / 100) (1 / 4) (1 / 4) 100 := by
    rw [controlReproductionNumber_apply]
    norm_num
  have hres := isResurgenceAfterMitigation_of_low_capacity hcar
    (hu.isMeasurableAdmissibleControl hT_nn) hτ₁ hβ.le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((isResourceFeasible_iff _ _ _ _ _).mp hfeas).1 hsw₁ hRC hlow
  refine ⟨1 / 100, 1 / 4, 10, 1 / 10, 1 / 2, 1 / 4, 1 / 2, 1, 10, 1, 100, 10, 1,
    bangBangControl (1 / 4) τ₁, bangBangControl (1 / 2) τ₂, S, I₁, I₂, U₁, U₂,
    hβ, by norm_num, by norm_num, by simp only [mem_Ioo]; norm_num, by norm_num, by norm_num,
    by simp only [mem_Ioo]; norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hu, htraj, hfeas, hres⟩

end DefaultParametersAndWitnesses

end Papers.arxiv_2608_08956

end
