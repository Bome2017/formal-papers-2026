module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilun Chen, Jiaqi Lu, "Bandit Allocational
   Instability", arXiv:2602.07472 (v1), https://arxiv.org/abs/2602.07472v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07472.Impossibility
public import Papers.arxiv_2602_07472.Achievability

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bandit Allocational Instability: Pareto Frontier, Achievable Region, and Regret Variability

This module formalizes the asymptotic Pareto frontier characterization, the achievable region above
the Pareto frontier via two-phase `UCB-f` + round-robin policies, and the contrast between
allocation variability and random pseudo-regret variability from:

* Yilun Chen, Jiaqi Lu, *"Bandit Allocational Instability"*, arXiv:2602.07472v1.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_07472.exists_isBigO_sSup_twoArmVariability_of_worstCaseRegret_isTheta`,
  `Papers.arxiv_2602_07472.exists_isBigO_sSup_twoArmVariability_of_policyWorstCaseRegret_isTheta`,
  `exists_isBigO_sSup_allocVariability_twoArmGaussianScaled_of_policyWorstCaseRegret_isTheta`:
  `IsTheta`/`IsBigO` wrappers for vanishing-gap hard-instance localization.
* `Papers.arxiv_2602_07472.pareto_frontier_impossibility`,
  `Papers.arxiv_2602_07472.not_exists_policy_regret_mul_variability_isLittleO`,
  `Papers.arxiv_2602_07472.pareto_frontier_achievability`: both optimality and full-curve
  achievability of the `\Theta(T^{3/2})` Pareto frontier.
* `Papers.arxiv_2602_07472.rrPullCount`,
  `Papers.arxiv_2602_07472.ucbThenRoundRobinAlgorithm`,
  `Papers.arxiv_2602_07472.ucbThenRoundRobinPolicy`,
  `Papers.arxiv_2602_07472.regularPhase1Len`,
  `Papers.arxiv_2602_07472.regularUcbThenRoundRobinPolicy`,
  `Papers.arxiv_2602_07472.isRegularPolicy_regularUcbThenRoundRobinPolicy`,
  `Papers.arxiv_2602_07472.dropHistory`,
  `Papers.arxiv_2602_07472.dropHistoryTo`,
  `Papers.arxiv_2602_07472.expectedPulls_ucbThenRoundRobin`,
  `Papers.arxiv_2602_07472.pseudoRegret_ucbThenRoundRobin`,
  `Papers.arxiv_2602_07472.allocVariability_ucbThenRoundRobin`,
  `Papers.arxiv_2602_07472.policyWorstCaseVariability_ucbThenRoundRobin`,
  `Papers.arxiv_2602_07472.pareto_region_achievability`: regular two-phase `UCB-f` +
  cycle-aligned round-robin construction and achievability of interior rate pairs.
* `Papers.arxiv_2602_07472.worstCaseRegretVariability_lower_bound`,
  `Papers.arxiv_2602_07472.liminf_worstCaseRegretVariability_gt`,
  `Papers.arxiv_2602_07472.policyWorstCaseRegretVariability_lower_bound`,
  `Papers.arxiv_2602_07472.liminf_policyWorstCaseRegretVariability_gt`,
  `Papers.arxiv_2602_07472.limsup_ucbF_twoArm_regretVariability_lt`,
  `Papers.arxiv_2602_07472.liminf_ucbF_twoArm_regretVariability_lt`: lower and `UCB-f`
  achievability bounds on worst-case regret variability.

## Source correspondence

* `Arxiv_main.tex`, Sections 3 and 4, Appendices A and D:
  `\label{cor:hard-instance}`,
  and `\label{prop:regret-variability}` (using shifted `gapSeqPos` starting at
  `\sigma / (4 \sqrt{T})` in place of `\Delta_{0, T} = 0` in the Appendix D lower-bound proof).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_07472

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- Local measurable-space instance on `History K t` for kernel and integral synthesis. -/
local instance instMeasurableSpaceHistoryParetoLocal (K t : ℕ) :
    MeasurableSpace (History K t) :=
  instMeasurableSpaceHistory K t

/-! ### 1. Vanishing-Gap Hard-Instance Localization (`cor:hard-instance`) -/

private lemma isBigO_rpow_of_eventually_mul_le {f : ℕ → ℝ} {p c' : ℝ} (hc' : 0 < c')
    (h : ∀ᶠ T : ℕ in atTop, c' * (T : ℝ) ^ p ≤ f T) :
    (fun T : ℕ ↦ (T : ℝ) ^ p) =O[atTop] f := by
  refine IsBigO.of_bound (1 / c') ?_
  filter_upwards [h] with T hT
  have hrpow_nn : 0 ≤ (T : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg T) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nn,
    abs_of_nonneg ((mul_nonneg hc'.le hrpow_nn).trans hT), one_div_mul_eq_div, le_div_iff₀ hc',
    mul_comm]
  exact hT

private lemma eventually_twoArm_regret_le_of_policy_isBigO {pol : BanditPolicy} {M σ Kbar p : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar)
    (hreg : (fun T : ℕ ↦ policyWorstCaseRegret pol M σ Kbar T) =O[atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ p)) :
    ∃ C : ℝ, ∀ᶠ T : ℕ in atTop, worstCaseRegret (pol.alg 2) M σ T ≤ C * (T : ℝ) ^ p := by
  obtain ⟨C, _, hC⟩ := isBigO_iff'.mp hreg
  refine ⟨C, ?_⟩
  filter_upwards [hC] with T hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (policyWorstCaseRegret_nonneg pol hM hσ hKbar T),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)] at hT
  exact (worstCaseRegret_le_policyWorstCaseRegret pol hM hσ le_rfl (by exact_mod_cast hKbar)
    T).trans hT

/-- **Vanishing-gap hard-instance localization** for a two-armed bandit algorithm: if
`worstCaseRegret π M σ T = Θ(T^{1/2 + α})` with `α ∈ [0, 1/2)`,
then there exists `c > 0` such that
`\sup_{Δ ∈ [0, c T^{α - 1/2}]} S_T(Δ) = Ω(T^{1 - α})`. -/
theorem exists_isBigO_sSup_twoArmVariability_of_worstCaseRegret_isTheta
    {π : BanditAlgorithm 2} {M σ α : ℝ} (hM : 0 < M) (hσ : 1 ≤ σ)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hπ : IsRegularAlgorithm π)
    (hreg : (fun T : ℕ ↦ worstCaseRegret π M σ T) =Θ[atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ ((1 / 2 : ℝ) + α))) :
    ∃ c > (0 : ℝ), (fun T : ℕ ↦ (T : ℝ) ^ (1 - α)) =O[atTop]
      fun T : ℕ ↦ sSup ((fun Δ : ℝ ↦ twoArmVariability π T Δ) ''
        Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ)))) := by
  obtain ⟨C, _, hC⟩ := isBigO_iff'.mp hreg.isBigO
  have hreg_le : ∀ᶠ T : ℕ in atTop,
      worstCaseRegret π M σ T ≤ C * (T : ℝ) ^ ((1 / 2 : ℝ) + α) := by
    filter_upwards [hC] with T hT
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (worstCaseRegret_nonneg π le_rfl hM (zero_lt_one.trans_le hσ) T),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)] at hT
  obtain ⟨c, hc_pos, c', hc'_pos, hsup⟩ :=
    exists_sSup_twoArmVariability_ge_of_regret_le_rpow hM hσ hα hπ hreg_le
  exact ⟨c, hc_pos, isBigO_rpow_of_eventually_mul_le hc'_pos hsup⟩

/-- **Vanishing-gap hard-instance localization** for a multi-arm bandit policy. -/
theorem exists_isBigO_sSup_twoArmVariability_of_policyWorstCaseRegret_isTheta
    {pol : BanditPolicy} {M σ Kbar α : ℝ} (hM : 0 < M) (hσ : 1 ≤ σ) (hKbar : 2 ≤ Kbar)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hpol : IsRegularPolicy pol)
    (hreg : (fun T : ℕ ↦ policyWorstCaseRegret pol M σ Kbar T) =Θ[atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ ((1 / 2 : ℝ) + α))) :
    ∃ c > (0 : ℝ), (fun T : ℕ ↦ (T : ℝ) ^ (1 - α)) =O[atTop]
      fun T : ℕ ↦ sSup ((fun Δ : ℝ ↦ twoArmVariability (pol.alg 2) T Δ) ''
        Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ)))) := by
  obtain ⟨_, hreg_le⟩ := eventually_twoArm_regret_le_of_policy_isBigO hM (zero_lt_one.trans_le hσ)
    hKbar hreg.isBigO
  obtain ⟨c, hc_pos, c', hc'_pos, hsup⟩ :=
    exists_sSup_twoArmVariability_ge_of_regret_le_rpow hM hσ hα (hpol 2 le_rfl) hreg_le
  exact ⟨c, hc_pos, isBigO_rpow_of_eventually_mul_le hc'_pos hsup⟩

/-- **Vanishing-gap hard-instance localization on `σ`-scaled two-armed Gaussian instances**
(`0 < M`, `0 < σ`, `2 ≤ Kbar`). -/
theorem exists_isBigO_sSup_allocVariability_twoArmGaussianScaled_of_policyWorstCaseRegret_isTheta
    {pol : BanditPolicy} {M σ Kbar α : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hpol : IsRegularPolicy pol)
    (hreg : (fun T : ℕ ↦ policyWorstCaseRegret pol M σ Kbar T) =Θ[atTop]
      (fun T : ℕ ↦ (T : ℝ) ^ ((1 / 2 : ℝ) + α))) :
    ∃ c > (0 : ℝ), (fun T : ℕ ↦ (T : ℝ) ^ (1 - α)) =O[atTop]
      fun T : ℕ ↦ sSup ((fun Δ : ℝ ↦ allocVariability (pol.alg 2)
        (twoArmGaussianScaled σ Δ) T) '' Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ)))) := by
  obtain ⟨_, hreg_le⟩ := eventually_twoArm_regret_le_of_policy_isBigO hM hσ hKbar hreg.isBigO
  obtain ⟨c, hc_pos, c', hc'_pos, hsup⟩ :=
    exists_sSup_allocVariability_twoArmGaussianScaled_ge_of_regret_le_rpow hM hσ hα (hpol 2 le_rfl)
      hreg_le
  exact ⟨c, hc_pos, isBigO_rpow_of_eventually_mul_le hc'_pos hsup⟩

/-! ### 2. Pareto Frontier (`cor:pareto`) -/

/-- **Pareto optimality (impossibility boundary)** over `BoundedArmSubgaussianClass M σ Kbar`:
every regular active-learning policy satisfies
`C * T^{3/2} ≤ \mathcal{R}_T \cdot \mathcal{S}_T` eventually. -/
theorem pareto_frontier_impossibility {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) :
    ∃ C > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol →
      IsActiveLearningPolicy pol M σ Kbar →
      ∀ᶠ T : ℕ in atTop,
        C * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
          policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_const_eventually_policyWorstCaseRegret_mul_Variability_ge hM hσ hKbar
  refine ⟨C, hC_pos, fun pol hpol hact ↦ ?_⟩
  filter_upwards [hC pol hpol hact, eventually_ge_atTop 1] with T hT hT1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _)).mp hT

/-- No regular active-learning policy can achieve `\mathcal{R}_T \cdot \mathcal{S}_T = o(T^{3/2})`
over `BoundedArmSubgaussianClass M σ Kbar`. -/
theorem not_exists_policy_regret_mul_variability_isLittleO {M σ Kbar : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) :
    ¬ ∃ (pol : BanditPolicy), IsRegularPolicy pol ∧ IsActiveLearningPolicy pol M σ Kbar ∧
      (fun T : ℕ ↦
        policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T) =o[atTop]
          (fun T : ℕ ↦ (T : ℝ) ^ ((3 : ℝ) / 2)) := by
  rintro ⟨pol, hpol, hact, hlo⟩
  obtain ⟨C, hC_pos, hC⟩ := pareto_frontier_impossibility hM hσ hKbar
  have hsmall := hlo.def (half_pos hC_pos)
  obtain ⟨T, hge, hlt, hT1⟩ :=
    ((hC pol hpol hact).and (hsmall.and (eventually_ge_atTop 1))).exists
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hrpow_pos : 0 < (T : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hT_pos _
  have hprod_nn : 0 ≤
      policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T :=
    mul_nonneg (policyWorstCaseRegret_nonneg pol hM hσ hKbar T)
      (policyWorstCaseVariability_nonneg pol hM hσ hKbar T)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hprod_nn,
    abs_of_nonneg hrpow_pos.le] at hlt
  nlinarith

/-- **Pareto achievability along the entire frontier**: for every
`γ ∈ [0, 1/2)`, `pol := ucbFPolicy (powLogExploration γ)` is regular and active-learning over
`BoundedArmSubgaussianClass M σ Kbar`, and satisfies explicit eventual two-sided polylog bounds on
`\mathcal{R}_T`, `\mathcal{S}_T`, and `\mathcal{R}_T \cdot \mathcal{S}_T`. -/
theorem pareto_frontier_achievability {M σ Kbar γ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) (hγ : γ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    let pol := ucbFPolicy (powLogExploration γ)
    IsRegularPolicy pol ∧ IsActiveLearningPolicy pol M σ Kbar ∧
      ∃ c_R > (0 : ℝ), ∃ C_R > (0 : ℝ), ∃ c_S > (0 : ℝ), ∃ C_S > (0 : ℝ),
        ∃ c_P > (0 : ℝ), ∃ C_P > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
          (c_R * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) ≤ policyWorstCaseRegret pol M σ Kbar T ∧
            policyWorstCaseRegret pol M σ Kbar T ≤
              C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T : ℝ)) ∧
          (c_S * (T : ℝ) ^ (1 - γ) / Real.log (T : ℝ) ≤
              policyWorstCaseVariability pol M σ Kbar T ∧
            policyWorstCaseVariability pol M σ Kbar T ≤ C_S * (T : ℝ) ^ (1 - γ)) ∧
          (c_P * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
              policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T ∧
            policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T ≤
              C_P * (T : ℝ) ^ ((3 : ℝ) / 2) * Real.log (T : ℝ)) := by
  intro pol
  have hpol : IsRegularPolicy pol := isRegularPolicy_ucbFPolicy (powLogExploration γ)
  have hact : IsActiveLearningPolicy pol M σ Kbar :=
    isActiveLearningPolicy_ucbFPolicy_powLogExploration hM hσ hKbar hγ
  obtain ⟨C_R, hCR_pos, C_S, hCS_pos, hucb⟩ :=
    ucbFPolicy_powLogExploration_bounds hM hσ hKbar ⟨hγ.1, hγ.2.le⟩
  obtain ⟨c_P, hcP_pos, hprod⟩ := pareto_frontier_impossibility hM hσ hKbar
  refine ⟨hpol, hact, c_P / C_S, div_pos hcP_pos hCS_pos, C_R, hCR_pos,
    c_P / C_R, div_pos hcP_pos hCR_pos, C_S, hCS_pos,
    c_P, hcP_pos, C_R * C_S, mul_pos hCR_pos hCS_pos, ?_⟩
  filter_upwards [hucb, hprod pol hpol hact, eventually_ge_atTop 2] with T ⟨hR_ub, hS_ub⟩ hP_lb hT2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hR_nn := policyWorstCaseRegret_nonneg pol hM hσ hKbar T
  have hS_nn := policyWorstCaseVariability_nonneg pol hM hσ hKbar T
  have hrpow_add :
      (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * (T : ℝ) ^ (1 - γ) = (T : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add hT_pos]; congr 1; ring
  have hrpow1_pos : 0 < (T : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hT_pos _
  have hrpow2_pos : 0 < (T : ℝ) ^ ((1 / 2 : ℝ) + γ) := Real.rpow_pos_of_pos hT_pos _
  have hR_lb :
      c_P / C_S * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) ≤ policyWorstCaseRegret pol M σ Kbar T := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hCS_pos]
    have hmul : (c_P * (T : ℝ) ^ ((1 / 2 : ℝ) + γ)) * (T : ℝ) ^ (1 - γ) ≤
        (policyWorstCaseRegret pol M σ Kbar T * C_S) * (T : ℝ) ^ (1 - γ) := by
      calc (c_P * (T : ℝ) ^ ((1 / 2 : ℝ) + γ)) * (T : ℝ) ^ (1 - γ)
          = c_P * ((T : ℝ) ^ ((1 / 2 : ℝ) + γ) * (T : ℝ) ^ (1 - γ)) := by ring
        _ = c_P * (T : ℝ) ^ ((3 : ℝ) / 2) := by rw [hrpow_add]
        _ ≤ policyWorstCaseRegret pol M σ Kbar T *
              policyWorstCaseVariability pol M σ Kbar T := hP_lb
        _ ≤ policyWorstCaseRegret pol M σ Kbar T * (C_S * (T : ℝ) ^ (1 - γ)) :=
            mul_le_mul_of_nonneg_left hS_ub hR_nn
        _ = (policyWorstCaseRegret pol M σ Kbar T * C_S) * (T : ℝ) ^ (1 - γ) := by ring
    exact le_of_mul_le_mul_right hmul hrpow1_pos
  have hS_lb : c_P / C_R * (T : ℝ) ^ (1 - γ) / Real.log (T : ℝ) ≤
      policyWorstCaseVariability pol M σ Kbar T := by
    rw [div_le_iff₀ hlog_pos, div_mul_eq_mul_div, div_le_iff₀ hCR_pos]
    have hmul : (c_P * (T : ℝ) ^ (1 - γ)) * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) ≤
        (policyWorstCaseVariability pol M σ Kbar T * Real.log (T : ℝ) * C_R) *
          (T : ℝ) ^ ((1 / 2 : ℝ) + γ) := by
      calc (c_P * (T : ℝ) ^ (1 - γ)) * (T : ℝ) ^ ((1 / 2 : ℝ) + γ)
          = c_P * ((T : ℝ) ^ ((1 / 2 : ℝ) + γ) * (T : ℝ) ^ (1 - γ)) := by ring
        _ = c_P * (T : ℝ) ^ ((3 : ℝ) / 2) := by rw [hrpow_add]
        _ ≤ policyWorstCaseRegret pol M σ Kbar T *
              policyWorstCaseVariability pol M σ Kbar T := hP_lb
        _ ≤ (C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T : ℝ)) *
              policyWorstCaseVariability pol M σ Kbar T :=
            mul_le_mul_of_nonneg_right hR_ub hS_nn
        _ = (policyWorstCaseVariability pol M σ Kbar T * Real.log (T : ℝ) * C_R) *
              (T : ℝ) ^ ((1 / 2 : ℝ) + γ) := by ring
    exact le_of_mul_le_mul_right hmul hrpow2_pos
  have hP_ub :
      policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T ≤
        (C_R * C_S) * (T : ℝ) ^ ((3 : ℝ) / 2) * Real.log (T : ℝ) := by
    calc policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T
        ≤ (C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T : ℝ)) * (C_S * (T : ℝ) ^ (1 - γ)) :=
          mul_le_mul hR_ub hS_ub hS_nn (by positivity)
      _ = (C_R * C_S) * ((T : ℝ) ^ ((1 / 2 : ℝ) + γ) * (T : ℝ) ^ (1 - γ)) * Real.log (T : ℝ) := by
          ring
      _ = (C_R * C_S) * (T : ℝ) ^ ((3 : ℝ) / 2) * Real.log (T : ℝ) := by rw [hrpow_add]
  exact ⟨⟨hR_lb, hR_ub⟩, ⟨hS_lb, hS_ub⟩, ⟨hP_lb, hP_ub⟩⟩

/-! ### 3. Two-Phase `UCB-f` + Round-Robin Construction (`prop:pareto-region-achievability`) -/

/-- Number of times arm `i : Fin K` is selected in `m` rounds of deterministic round-robin. -/
def rrPullCount (K m : ℕ) (i : Fin K) : ℕ :=
  ((Finset.range m).filter (fun s ↦ s % K = i.val)).card

theorem rrPullCount_def (K m : ℕ) (i : Fin K) :
    rrPullCount K m i = ((Finset.range m).filter (fun s ↦ s % K = i.val)).card := by rfl

@[simp]
theorem rrPullCount_zero (K : ℕ) (i : Fin K) : rrPullCount K 0 i = 0 := by simp [rrPullCount]

@[simp]
theorem rrPullCount_succ (K m : ℕ) (i : Fin K) :
    rrPullCount K (m + 1) i = rrPullCount K m i + if m % K = i.val then 1 else 0 := by
  simp only [rrPullCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
  · simp

/-- Total pull counts across all `K` arms over `m` round-robin rounds equal `m`. -/
theorem sum_rrPullCount {K : ℕ} [NeZero K] (m : ℕ) : ∑ i : Fin K, rrPullCount K m i = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [rrPullCount_succ, Finset.sum_add_distrib, ih]
    let i₀ : Fin K := ⟨m % K, Nat.mod_lt m (NeZero.pos K)⟩
    have h1 : ∑ i : Fin K, (if m % K = i.val then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro i _ hi
        have hne : m % K ≠ i.val := fun heq ↦ hi (Fin.ext heq.symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    rw [h1]

/-- Lower bound `m / K ≤ rrPullCount K m i` on round-robin pull counts. -/
theorem div_le_rrPullCount {K : ℕ} [NeZero K] (m : ℕ) (i : Fin K) :
    m / K ≤ rrPullCount K m i := by
  have hK : 0 < K := NeZero.pos K
  let f : ℕ → ℕ := fun q ↦ q * K + i.val
  have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦ by
    dsimp [f] at hq
    have hdiv := congrArg (· / K) hq
    rw [mul_comm q₁ K, mul_comm q₂ K, Nat.mul_add_div hK, Nat.mul_add_div hK,
      Nat.div_eq_of_lt i.isLt] at hdiv
    simpa using hdiv
  have hsub : (Finset.range (m / K)).image f ⊆ (Finset.range m).filter (fun s ↦ s % K = i.val) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
    rw [Finset.mem_range] at hq
    have hmul : (q + 1) * K ≤ m :=
      (Nat.mul_le_mul_right K hq).trans (Nat.div_mul_le_self m K)
    have hlt : f q < m := by dsimp [f]; nlinarith [i.isLt]
    have hmod : f q % K = i.val := by
      dsimp [f]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmod⟩
  calc m / K = (Finset.range (m / K)).card := (Finset.card_range _).symm
    _ = ((Finset.range (m / K)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ ((Finset.range m).filter (fun s ↦ s % K = i.val)).card := Finset.card_le_card hsub

/-- Upper bound `rrPullCount K m i ≤ m / K + 1` on round-robin pull counts. -/
theorem rrPullCount_le_div_add_one {K : ℕ} (m : ℕ) (i : Fin K) :
    rrPullCount K m i ≤ m / K + 1 := by
  let f : ℕ → ℕ := fun q ↦ q * K + i.val
  have hsub : (Finset.range m).filter (fun s ↦ s % K = i.val) ⊆
      (Finset.range (m / K + 1)).image f := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_lt, hs_mod⟩
    rw [Finset.mem_range] at hs_lt
    refine Finset.mem_image.mpr ⟨s / K, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right hs_lt.le)
    · dsimp [f]; rw [← hs_mod, mul_comm (s / K) K, Nat.div_add_mod s K]
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans_eq (Finset.card_range _))

/-- Two-phase `K`-armed algorithm running `ucbFAlgorithm K f` with horizon parameter `phase1Len T`
for rounds `t < phase1Len T`, and deterministic round-robin for rounds `t ≥ phase1Len T`. -/
noncomputable def ucbThenRoundRobinAlgorithm (K : ℕ) [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) : BanditAlgorithm K where
  rule T t :=
    if t < phase1Len T then (ucbFAlgorithm K f).rule (phase1Len T) t
    else Kernel.const (History K t)
      (Measure.dirac ⟨(t - phase1Len T) % K, Nat.mod_lt _ (NeZero.pos K)⟩)
  isMarkovKernel T t := by
    split_ifs
    · exact (ucbFAlgorithm K f).isMarkovKernel (phase1Len T) t
    · infer_instance

@[simp, grind =]
theorem ucbThenRoundRobinAlgorithm_rule (K : ℕ) [NeZero K] (f : ℕ → ℝ) (phase1Len : ℕ → ℕ)
    (T t : ℕ) :
    (ucbThenRoundRobinAlgorithm K f phase1Len).rule T t =
      if t < phase1Len T then (ucbFAlgorithm K f).rule (phase1Len T) t
      else Kernel.const (History K t)
        (Measure.dirac ⟨(t - phase1Len T) % K, Nat.mod_lt _ (NeZero.pos K)⟩) := by rfl

theorem ucbThenRoundRobinAlgorithm_rule_of_lt {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) {T t : ℕ} (ht : t < phase1Len T) :
    (ucbThenRoundRobinAlgorithm K f phase1Len).rule T t =
      (ucbFAlgorithm K f).rule (phase1Len T) t := by
  simp [ht]

theorem ucbThenRoundRobinAlgorithm_rule_of_ge {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) {T t : ℕ} (ht : phase1Len T ≤ t) :
    (ucbThenRoundRobinAlgorithm K f phase1Len).rule T t =
      Kernel.const (History K t)
        (Measure.dirac ⟨(t - phase1Len T) % K, Nat.mod_lt _ (NeZero.pos K)⟩) := by
  simp [not_lt.mpr ht]

/-- Multi-arm policy family assigning `ucbThenRoundRobinAlgorithm K f phase1Len` to each
arm count `K ≥ 1`. -/
noncomputable def ucbThenRoundRobinPolicy (f : ℕ → ℝ) (phase1Len : ℕ → ℕ) : BanditPolicy where
  alg K _ := ucbThenRoundRobinAlgorithm K f phase1Len

@[simp, grind =]
theorem ucbThenRoundRobinPolicy_alg (f : ℕ → ℝ) (phase1Len : ℕ → ℕ) (K : ℕ) [NeZero K] :
    (ucbThenRoundRobinPolicy f phase1Len).alg K =
      ucbThenRoundRobinAlgorithm K f phase1Len := by rfl

/-- Forgetful projection dropping the last `k` rounds from a `(T₁ + k)`-round history. -/
def dropHistory (K T₁ : ℕ) : (k : ℕ) → History K (T₁ + k) → History K T₁
  | 0, h => h
  | k + 1, ((h, _), _) => dropHistory K T₁ k h

@[simp]
theorem dropHistory_zero (K T₁ : ℕ) (h : History K T₁) : dropHistory K T₁ 0 h = h := by rfl

@[simp]
theorem dropHistory_succ (K T₁ k : ℕ) (h : History K (T₁ + k)) (a : Fin K) (r : ℝ) :
    dropHistory K T₁ (k + 1) ((h, a), r) = dropHistory K T₁ k h := by rfl

@[fun_prop]
theorem measurable_dropHistory (K T₁ : ℕ) : (k : ℕ) → Measurable (dropHistory K T₁ k)
  | 0 => measurable_id
  | k + 1 => (measurable_dropHistory K T₁ k).comp (measurable_fst.comp measurable_fst)

/-- Forgetful history projection from horizon `T` to `T₁` whenever `T₁ ≤ T`. -/
def dropHistoryTo (K T₁ T : ℕ) (hT : T₁ ≤ T) (h : History K T) : History K T₁ :=
  dropHistory K T₁ (T - T₁) (cast (congrArg (History K) (Nat.add_sub_of_le hT).symm) h)

theorem dropHistoryTo_def (K T₁ T : ℕ) (hT : T₁ ≤ T) (h : History K T) :
    dropHistoryTo K T₁ T hT h =
      dropHistory K T₁ (T - T₁)
        (cast (congrArg (History K) (Nat.add_sub_of_le hT).symm) h) := by rfl

private lemma measurable_cast_history (K : ℕ) {t₁ t₂ : ℕ} (ht : t₁ = t₂) :
    Measurable (cast (congrArg (History K) ht) : History K t₁ → History K t₂) := by
  subst ht; exact measurable_id

@[fun_prop]
theorem measurable_dropHistoryTo (K T₁ T : ℕ) (hT : T₁ ≤ T) :
    Measurable (dropHistoryTo K T₁ T hT) :=
  (measurable_dropHistory K T₁ (T - T₁)).comp
    (measurable_cast_history K (Nat.add_sub_of_le hT).symm)

theorem interactionMeasureAux_ucbThenRoundRobin_eq_of_le {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) (ν : BanditInstance K) (T : ℕ) :
    ∀ {t : ℕ}, t ≤ phase1Len T →
      interactionMeasureAux (ucbThenRoundRobinAlgorithm K f phase1Len) ν T t =
        interactionMeasureAux (ucbFAlgorithm K f) ν (phase1Len T) t
  | 0, _ => by simp
  | t + 1, ht => by
    have ih := interactionMeasureAux_ucbThenRoundRobin_eq_of_le f phase1Len ν T
      (Nat.le_of_succ_le ht)
    rw [interactionMeasureAux_succ, interactionMeasureAux_succ, ih,
      ucbThenRoundRobinAlgorithm_rule_of_lt f phase1Len (Nat.lt_of_succ_le ht)]

theorem interactionMeasureAux_ucbThenRoundRobin_map_dropHistory {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) (ν : BanditInstance K) (T : ℕ) :
    ∀ k : ℕ,
      (interactionMeasureAux (ucbThenRoundRobinAlgorithm K f phase1Len) ν T
          (phase1Len T + k)).map (dropHistory K (phase1Len T) k) =
        interactionMeasure (ucbFAlgorithm K f) ν (phase1Len T)
  | 0 => by
    have hdrop0 : dropHistory K (phase1Len T) 0 = id := by
      funext h; exact dropHistory_zero K (phase1Len T) h
    rw [hdrop0, Measure.map_id]
    change interactionMeasureAux (ucbThenRoundRobinAlgorithm K f phase1Len) ν T (phase1Len T) =
      interactionMeasureAux (ucbFAlgorithm K f) ν (phase1Len T) (phase1Len T)
    exact interactionMeasureAux_ucbThenRoundRobin_eq_of_le f phase1Len ν T le_rfl
  | k + 1 => by
    set π := ucbThenRoundRobinAlgorithm K f phase1Len
    set T₁ := phase1Len T
    have ih := interactionMeasureAux_ucbThenRoundRobin_map_dropHistory f phase1Len ν T k
    have hdrop : dropHistory K T₁ (k + 1) = (dropHistory K T₁ k ∘ Prod.fst) ∘ Prod.fst := by
      funext ⟨⟨h, a⟩, r⟩; exact dropHistory_succ K T₁ k h a r
    change (interactionMeasureAux π ν T (T₁ + k + 1)).map (dropHistory K T₁ (k + 1)) =
      interactionMeasure (ucbFAlgorithm K f) ν T₁
    rw [interactionMeasureAux_succ, hdrop,
      ← Measure.map_map ((measurable_dropHistory K T₁ k).comp measurable_fst) measurable_fst,
      show ∀ (μ : Measure (History K (T₁ + k) × Fin K))
        (κ : Kernel (History K (T₁ + k) × Fin K) ℝ), (μ ⊗ₘ κ).map Prod.fst = (μ ⊗ₘ κ).fst from
          fun _ _ ↦ rfl,
      Measure.fst_compProd,
      ← Measure.map_map (measurable_dropHistory K T₁ k) measurable_fst,
      show ∀ (μ : Measure (History K (T₁ + k))) (κ : Kernel (History K (T₁ + k)) (Fin K)),
        (μ ⊗ₘ κ).map Prod.fst = (μ ⊗ₘ κ).fst from fun _ _ ↦ rfl,
      Measure.fst_compProd, ih]

private lemma map_cast_interactionMeasureAux {K : ℕ} (π : BanditAlgorithm K)
    (ν : BanditInstance K) (T : ℕ) {t₁ t₂ : ℕ} (ht : t₁ = t₂) :
    (interactionMeasureAux π ν T t₂).map (cast (congrArg (History K) ht.symm)) =
      interactionMeasureAux π ν T t₁ := by
  subst ht; exact Measure.map_id

theorem interactionMeasure_ucbThenRoundRobin_map_dropHistoryTo {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) (ν : BanditInstance K) {T : ℕ} (hT : phase1Len T ≤ T) :
    (interactionMeasure (ucbThenRoundRobinAlgorithm K f phase1Len) ν T).map
        (dropHistoryTo K (phase1Len T) T hT) =
      interactionMeasure (ucbFAlgorithm K f) ν (phase1Len T) := by
  set T₁ := phase1Len T
  have hcast_eq :
      dropHistoryTo K T₁ T hT =
        dropHistory K T₁ (T - T₁) ∘ cast (congrArg (History K) (Nat.add_sub_of_le hT).symm) := by
    funext h; exact dropHistoryTo_def K T₁ T hT h
  rw [interactionMeasure_def, hcast_eq,
    ← Measure.map_map (measurable_dropHistory K T₁ (T - T₁))
      (measurable_cast_history K (Nat.add_sub_of_le hT).symm),
    map_cast_interactionMeasureAux _ ν T (Nat.add_sub_of_le hT)]
  exact interactionMeasureAux_ucbThenRoundRobin_map_dropHistory f phase1Len ν T (T - T₁)

theorem pullCount_ae_ucbThenRoundRobinAux {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) (ν : BanditInstance K) (T : ℕ) :
    ∀ k : ℕ,
      ∀ᵐ h ∂(interactionMeasureAux (ucbThenRoundRobinAlgorithm K f phase1Len) ν T
          (phase1Len T + k)),
        ∀ i : Fin K,
          pullCount i (phase1Len T + k) h =
            pullCount i (phase1Len T) (dropHistory K (phase1Len T) k h) + rrPullCount K k i
  | 0 => ae_of_all _ fun h i ↦ by simp
  | k + 1 => by
    set π := ucbThenRoundRobinAlgorithm K f phase1Len
    set T₁ := phase1Len T
    set s := T₁ + k
    set μs := interactionMeasureAux π ν T s
    set a₀ : Fin K := ⟨(s - T₁) % K, Nat.mod_lt _ (NeZero.pos K)⟩
    have ha₀_val : a₀.val = k % K := by dsimp [a₀, s]; simp
    have hrule : π.rule T s = Kernel.const (History K s) (Measure.dirac a₀) :=
      ucbThenRoundRobinAlgorithm_rule_of_ge f phase1Len (Nat.le_add_right T₁ k)
    set ρ := μs ⊗ₘ π.rule T s
    have hρ_eq : ρ = μs.prod (Measure.dirac a₀) := by rw [← Measure.compProd_const, ← hrule]
    have hih : ∀ᵐ h ∂μs, ∀ i : Fin K,
        pullCount i s h = pullCount i T₁ (dropHistory K T₁ k h) + rrPullCount K k i :=
      pullCount_ae_ucbThenRoundRobinAux f phase1Len ν T k
    let S₁ : Set (History K s) := {h | ¬ ∀ i : Fin K,
      pullCount i s h = pullCount i T₁ (dropHistory K T₁ k h) + rrPullCount K k i}
    have hS₁_meas : MeasurableSet S₁ := by
      have heq : S₁ = (⋂ i : Fin K, {h : History K s |
          pullCount i s h = pullCount i T₁ (dropHistory K T₁ k h) + rrPullCount K k i})ᶜ := by
        ext h; simp [S₁]
      rw [heq]
      refine (MeasurableSet.iInter fun i ↦ ?_).compl
      change MeasurableSet ((fun h : History K s ↦ (pullCount i s h,
        pullCount i T₁ (dropHistory K T₁ k h) + rrPullCount K k i)) ⁻¹' {p : ℕ × ℕ | p.1 = p.2})
      exact MeasurableSet.of_discrete.preimage ((measurable_pullCount i s).prodMk
        ((measurable_pullCount i T₁).comp (measurable_dropHistory K T₁ k) |>.add measurable_const))
    let E₁ : Set (History K s × Fin K) := Prod.fst ⁻¹' S₁
    let S₂ : Set (Fin K) := {a | a ≠ a₀}
    let E₂ : Set (History K s × Fin K) := Prod.snd ⁻¹' S₂
    let Bad₁ : Set (History K (s + 1)) := Prod.fst ⁻¹' E₁
    let Bad₂ : Set (History K (s + 1)) := Prod.fst ⁻¹' E₂
    have hBad₁_null : interactionMeasureAux π ν T (s + 1) Bad₁ = 0 := by
      rw [interactionMeasureAux_succ]
      change (ρ ⊗ₘ rewardKernel ν s) (Prod.fst ⁻¹' E₁) = 0
      rw [← Measure.map_apply measurable_fst (hS₁_meas.preimage measurable_fst),
        show (ρ ⊗ₘ rewardKernel ν s).map Prod.fst = (ρ ⊗ₘ rewardKernel ν s).fst from rfl,
        Measure.fst_compProd]
      change ρ (Prod.fst ⁻¹' S₁) = 0
      rw [← Measure.map_apply measurable_fst hS₁_meas,
        show ρ.map Prod.fst = ρ.fst from rfl, Measure.fst_compProd]
      exact ae_iff.mp hih
    have hBad₂_null : interactionMeasureAux π ν T (s + 1) Bad₂ = 0 := by
      rw [interactionMeasureAux_succ]
      change (ρ ⊗ₘ rewardKernel ν s) (Prod.fst ⁻¹' E₂) = 0
      rw [← Measure.map_apply measurable_fst (MeasurableSet.of_discrete.preimage measurable_snd),
        show (ρ ⊗ₘ rewardKernel ν s).map Prod.fst = (ρ ⊗ₘ rewardKernel ν s).fst from rfl,
        Measure.fst_compProd, hρ_eq]
      rw [← Measure.map_apply measurable_snd MeasurableSet.of_discrete,
        show (μs.prod (Measure.dirac a₀)).map Prod.snd =
          (μs.prod (Measure.dirac a₀)).snd from rfl, Measure.snd_prod]
      simp [S₂]
    rw [ae_iff]
    change (interactionMeasureAux π ν T (s + 1))
      {p : History K (s + 1) | ¬ ∀ i : Fin K, pullCount i (s + 1) p =
        pullCount i T₁ (dropHistory K T₁ (k + 1) p) + rrPullCount K (k + 1) i} = 0
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hBad₁_null hBad₂_null)
    rcases p with ⟨⟨h, a⟩, r⟩
    by_cases h1 : ∀ i : Fin K,
        pullCount i s h = pullCount i T₁ (dropHistory K T₁ k h) + rrPullCount K k i
    · by_cases h2 : a = a₀
      · exfalso; apply hp; intro i
        rw [pullCount_succ, h1 i, dropHistory_succ, rrPullCount_succ]
        have hiff : a = i ↔ k % K = i.val := by
          rw [h2, ← ha₀_val]; exact ⟨fun h' ↦ by subst h'; rfl, fun h' ↦ Fin.ext h'⟩
        simp [hiff]; omega
      · exact Or.inr h2
    · exact Or.inl h1

private lemma pullCount_ae_transport {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (T T₁ k : ℕ) {t : ℕ} (ht : T₁ + k = t)
    (h : ∀ᵐ x ∂(interactionMeasureAux π ν T (T₁ + k)), ∀ i : Fin K,
      pullCount i (T₁ + k) x = pullCount i T₁ (dropHistory K T₁ k x) + rrPullCount K k i) :
    ∀ᵐ x ∂(interactionMeasureAux π ν T t), ∀ i : Fin K,
      pullCount i t x =
        pullCount i T₁ (dropHistory K T₁ k (cast (congrArg (History K) ht.symm) x)) +
          rrPullCount K k i := by
  subst ht; exact h

theorem pullCount_ae_ucbThenRoundRobin {K : ℕ} [NeZero K] (f : ℕ → ℝ) (phase1Len : ℕ → ℕ)
    (ν : BanditInstance K) {T : ℕ} (hT : phase1Len T ≤ T) :
    ∀ᵐ h ∂(interactionMeasure (ucbThenRoundRobinAlgorithm K f phase1Len) ν T),
      ∀ i : Fin K,
        pullCount i T h =
          pullCount i (phase1Len T) (dropHistoryTo K (phase1Len T) T hT h) +
            rrPullCount K (T - phase1Len T) i :=
  pullCount_ae_transport (ucbThenRoundRobinAlgorithm K f phase1Len) ν T (phase1Len T)
    (T - phase1Len T) (Nat.add_sub_of_le hT)
    (pullCount_ae_ucbThenRoundRobinAux f phase1Len ν T (T - phase1Len T))

theorem expectedPulls_ucbThenRoundRobin {K : ℕ} [NeZero K] (f : ℕ → ℝ) (phase1Len : ℕ → ℕ)
    (ν : BanditInstance K) {T : ℕ} (hT : phase1Len T ≤ T) (i : Fin K) :
    expectedPulls (ucbThenRoundRobinAlgorithm K f phase1Len) ν T i =
      expectedPulls (ucbFAlgorithm K f) ν (phase1Len T) i +
        (rrPullCount K (T - phase1Len T) i : ℝ) := by
  set π := ucbThenRoundRobinAlgorithm K f phase1Len
  set T₁ := phase1Len T
  set P := interactionMeasure π ν T
  set P₁ := interactionMeasure (ucbFAlgorithm K f) ν T₁
  have hae : (fun h : History K T ↦ (pullCount i T h : ℝ)) =ᵐ[P]
      (fun h : History K T ↦
        (pullCount i T₁ (dropHistoryTo K T₁ T hT h) : ℝ) + (rrPullCount K (T - T₁) i : ℝ)) := by
    filter_upwards [pullCount_ae_ucbThenRoundRobin f phase1Len ν hT] with h hh
    exact_mod_cast hh i
  have hint_drop :
      Integrable (fun h : History K T ↦ (pullCount i T₁ (dropHistoryTo K T₁ T hT h) : ℝ)) P := by
    change Integrable ((fun h' : History K T₁ ↦ (pullCount i T₁ h' : ℝ)) ∘
      dropHistoryTo K T₁ T hT) P
    rw [← integrable_map_measure (measurable_coe_pullCount i T₁).aestronglyMeasurable
      (measurable_dropHistoryTo K T₁ T hT).aemeasurable,
      interactionMeasure_ucbThenRoundRobin_map_dropHistoryTo f phase1Len ν hT]
    exact integrable_pullCount i T₁ P₁
  rw [expectedPulls_def, integral_congr_ae hae, integral_add hint_drop (integrable_const _),
    integral_const, probReal_univ, one_smul]
  congr 1
  rw [← integral_map (measurable_dropHistoryTo K T₁ T hT).aemeasurable
      (measurable_coe_pullCount i T₁).aestronglyMeasurable,
    interactionMeasure_ucbThenRoundRobin_map_dropHistoryTo f phase1Len ν hT, expectedPulls_def]

theorem pseudoRegret_ucbThenRoundRobin {K : ℕ} [NeZero K] (f : ℕ → ℝ) (phase1Len : ℕ → ℕ)
    (ν : BanditInstance K) {T : ℕ} (hT : phase1Len T ≤ T) :
    pseudoRegret (ucbThenRoundRobinAlgorithm K f phase1Len) ν T =
      pseudoRegret (ucbFAlgorithm K f) ν (phase1Len T) +
        ∑ i : Fin K, armGap ν i * (rrPullCount K (T - phase1Len T) i : ℝ) := by
  simp only [pseudoRegret_def, expectedPulls_ucbThenRoundRobin f phase1Len ν hT, mul_add,
    Finset.sum_add_distrib]

theorem allocVariability_ucbThenRoundRobin {K : ℕ} [NeZero K] (f : ℕ → ℝ) (phase1Len : ℕ → ℕ)
    (ν : BanditInstance K) {T : ℕ} (hT : phase1Len T ≤ T) :
    allocVariability (ucbThenRoundRobinAlgorithm K f phase1Len) ν T =
      allocVariability (ucbFAlgorithm K f) ν (phase1Len T) := by
  set π := ucbThenRoundRobinAlgorithm K f phase1Len
  set T₁ := phase1Len T
  set P := interactionMeasure π ν T
  simp only [allocVariability_def, armPullStdDev_def]
  congr 1; ext i; congr 1
  have hae : (fun h : History K T ↦ (pullCount i T h : ℝ)) =ᵐ[P]
      (fun h : History K T ↦
        (pullCount i T₁ (dropHistoryTo K T₁ T hT h) : ℝ) + (rrPullCount K (T - T₁) i : ℝ)) := by
    filter_upwards [pullCount_ae_ucbThenRoundRobin f phase1Len ν hT] with h hh
    exact_mod_cast hh i
  have hm_drop : AEStronglyMeasurable
      (fun h : History K T ↦ (pullCount i T₁ (dropHistoryTo K T₁ T hT h) : ℝ)) P :=
    ((measurable_coe_pullCount i T₁).comp (measurable_dropHistoryTo K T₁ T hT)).aestronglyMeasurable
  rw [variance_congr hae, variance_add_const hm_drop (rrPullCount K (T - T₁) i : ℝ),
    ← interactionMeasure_ucbThenRoundRobin_map_dropHistoryTo f phase1Len ν hT,
    variance_map (measurable_coe_pullCount i T₁).aemeasurable
      (measurable_dropHistoryTo K T₁ T hT).aemeasurable]
  rfl

theorem policyWorstCaseVariability_ucbThenRoundRobin (f : ℕ → ℝ) (phase1Len : ℕ → ℕ)
    (M σ Kbar : ℝ) {T : ℕ} (hT : phase1Len T ≤ T) :
    policyWorstCaseVariability (ucbThenRoundRobinPolicy f phase1Len) M σ Kbar T =
      policyWorstCaseVariability (ucbFPolicy f) M σ Kbar (phase1Len T) := by
  rw [policyWorstCaseVariability_def, policyWorstCaseVariability_def]
  congr 1; ext r
  constructor
  · rintro ⟨K, hK0, ν, hmem, rfl⟩
    exact ⟨K, hK0, ν, hmem, by
      rw [ucbThenRoundRobinPolicy_alg, ucbFPolicy_alg]
      exact allocVariability_ucbThenRoundRobin f phase1Len ν hT⟩
  · rintro ⟨K, hK0, ν, hmem, rfl⟩
    exact ⟨K, hK0, ν, hmem, by
      rw [ucbThenRoundRobinPolicy_alg, ucbFPolicy_alg]
      exact (allocVariability_ucbThenRoundRobin f phase1Len ν hT).symm⟩

/-- For any positive `K` and `q`, `K * q` rounds of round-robin pull every arm `i : Fin K`
exactly `q` times. -/
theorem rrPullCount_mul_eq {K : ℕ} [NeZero K] (q : ℕ) (i : Fin K) :
    rrPullCount K (K * q) i = q := by
  have hge : ∀ j : Fin K, q ≤ rrPullCount K (K * q) j := fun j ↦ by
    simpa [Nat.mul_div_cancel_left q (NeZero.pos K)] using div_le_rrPullCount (K * q) j
  have hsum : ∑ j : Fin K, rrPullCount K (K * q) j = ∑ _j : Fin K, q := by
    rw [sum_rrPullCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine le_antisymm ?_ (hge i)
  by_contra! hlt
  have hgt : ∑ _j : Fin K, q < ∑ j : Fin K, rrPullCount K (K * q) j :=
    Finset.sum_lt_sum (fun j _ ↦ hge j) ⟨i, Finset.mem_univ i, hlt⟩
  omega

/-- A two-phase `UCB-f` + round-robin algorithm is regular whenever at every horizon `T`,
`phase1Len T ≤ T`, `K ∣ (T - phase1Len T)`, and `K ≤ T → K ≤ phase1Len T`. -/
theorem isRegularAlgorithm_ucbThenRoundRobinAlgorithm {K : ℕ} [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) (hle : ∀ T, phase1Len T ≤ T)
    (hdvd : ∀ T, K ∣ (T - phase1Len T)) (hinit : ∀ T, K ≤ T → K ≤ phase1Len T) :
    IsRegularAlgorithm (ucbThenRoundRobinAlgorithm K f phase1Len) where
  symm_expectedPulls ν T i j hij := by
    obtain ⟨q, hq⟩ := hdvd T
    rw [expectedPulls_ucbThenRoundRobin f phase1Len ν (hle T) i,
      expectedPulls_ucbThenRoundRobin f phase1Len ν (hle T) j, hq,
      rrPullCount_mul_eq q i, rrPullCount_mul_eq q j,
      (isRegularAlgorithm_ucbFAlgorithm f).symm_expectedPulls ν (phase1Len T) i j hij]
  one_le_expectedPulls ν T i hKT := by
    rw [expectedPulls_ucbThenRoundRobin f phase1Len ν (hle T) i]
    have h1 := (isRegularAlgorithm_ucbFAlgorithm f).one_le_expectedPulls ν (phase1Len T) i
      (hinit T hKT)
    have h2 : (0 : ℝ) ≤ (rrPullCount K (T - phase1Len T) i : ℝ) := Nat.cast_nonneg _
    linarith

/-- Cycle-aligned Phase-1 length for `K` arms given a target Phase-2 length `L T`: rounds `L T`
up to a multiple of `K` whenever at least `K` rounds remain for Phase 1, and falls back to `T`
otherwise so that the resulting two-phase policy satisfies standing regularity for all `T`. -/
def regularPhase1Len (K : ℕ) (L : ℕ → ℕ) (T : ℕ) : ℕ :=
  if K + K * ((L T + K - 1) / K) ≤ T then T - K * ((L T + K - 1) / K) else T

theorem regularPhase1Len_le (K : ℕ) (L : ℕ → ℕ) (T : ℕ) : regularPhase1Len K L T ≤ T := by
  unfold regularPhase1Len; split_ifs <;> omega

theorem dvd_sub_regularPhase1Len (K : ℕ) (L : ℕ → ℕ) (T : ℕ) :
    K ∣ (T - regularPhase1Len K L T) := by
  unfold regularPhase1Len; split_ifs with h
  · rw [Nat.sub_sub_self (by omega)]; exact dvd_mul_right K _
  · simp

theorem le_regularPhase1Len_of_le (K : ℕ) (L : ℕ → ℕ) {T : ℕ} (hKT : K ≤ T) :
    K ≤ regularPhase1Len K L T := by
  unfold regularPhase1Len; split_ifs <;> omega

/-- Regular multi-arm two-phase `UCB-f` + cycle-aligned round-robin policy family. -/
noncomputable def regularUcbThenRoundRobinPolicy (f : ℕ → ℝ) (L : ℕ → ℕ) : BanditPolicy where
  alg K _ := ucbThenRoundRobinAlgorithm K f (regularPhase1Len K L)

@[simp, grind =]
theorem regularUcbThenRoundRobinPolicy_alg (f : ℕ → ℝ) (L : ℕ → ℕ) (K : ℕ) [NeZero K] :
    (regularUcbThenRoundRobinPolicy f L).alg K =
      ucbThenRoundRobinAlgorithm K f (regularPhase1Len K L) := by rfl

/-- `regularUcbThenRoundRobinPolicy f L` satisfies the standing regularity conditions
(`IsRegularPolicy`) for every exploration schedule `f` and target Phase-2 length `L`. -/
theorem isRegularPolicy_regularUcbThenRoundRobinPolicy (f : ℕ → ℝ) (L : ℕ → ℕ) :
    IsRegularPolicy (regularUcbThenRoundRobinPolicy f L) := fun K _ _ ↦
  isRegularAlgorithm_ucbThenRoundRobinAlgorithm f (regularPhase1Len K L)
    (regularPhase1Len_le K L) (dvd_sub_regularPhase1Len K L)
    (fun _ hKT ↦ le_regularPhase1Len_of_le K L hKT)

theorem worstCaseVariability_ucbThenRoundRobin (K : ℕ) [NeZero K] (f : ℕ → ℝ)
    (phase1Len : ℕ → ℕ) (M σ : ℝ) {T : ℕ} (hT : phase1Len T ≤ T) :
    worstCaseVariability (ucbThenRoundRobinAlgorithm K f phase1Len) M σ T =
      worstCaseVariability (ucbFAlgorithm K f) M σ (phase1Len T) := by
  rw [worstCaseVariability_def, worstCaseVariability_def]
  congr 1; ext r
  constructor
  · rintro ⟨ν, hν, rfl⟩; exact ⟨ν, hν, (allocVariability_ucbThenRoundRobin f phase1Len ν hT).symm⟩
  · rintro ⟨ν, hν, rfl⟩; exact ⟨ν, hν, allocVariability_ucbThenRoundRobin f phase1Len ν hT⟩

private lemma regularPhase1Len_sub_bounds {K : ℕ} (hK : 0 < K) (L : ℕ → ℕ) {T : ℕ}
    (hfit : K + (L T + K) ≤ T) :
    L T ≤ T - regularPhase1Len K L T ∧ T - regularPhase1Len K L T ≤ L T + K := by
  set m := K * ((L T + K - 1) / K)
  have hmod_lt : (L T + K - 1) % K < K := Nat.mod_lt _ hK
  have hdiv : m + (L T + K - 1) % K = L T + K - 1 := Nat.div_add_mod (L T + K - 1) K
  have hm_ge : L T ≤ m := by omega
  have hm_le : m ≤ L T + K - 1 := by omega
  have hcond : K + m ≤ T := by omega
  have hsub : T - regularPhase1Len K L T = m := by
    simp [regularPhase1Len, m, hcond, Nat.sub_sub_self (by omega : m ≤ T)]
  rw [hsub]; omega

/-- **Achievable region above the Pareto frontier**:
for any `α ∈ (0, 1/2)` and `β ∈ (0, α]`, the regular two-phase `UCB-f` (`f(t) = t^{α-β} \log t`)
+ cycle-aligned round-robin policy (targeting `⌈T^{1/2 + α}⌉` round-robin rounds) satisfies both
`IsRegularPolicy` and `IsActiveLearningPolicy` over `BoundedArmSubgaussianClass M σ Kbar`, with
`\mathcal{R}_T = \Theta(T^{1/2 + α})` and
`c_1 T^{1 - α + β} / \log T ≤ \mathcal{S}_T ≤ c_2 T^{1 - α + β}` eventually. -/
theorem pareto_region_achievability {M σ Kbar α β : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioc (0 : ℝ) α) :
    let f := powLogExploration (α - β)
    let L : ℕ → ℕ := fun T ↦ Nat.ceil ((T : ℝ) ^ ((1 / 2 : ℝ) + α))
    let pol := regularUcbThenRoundRobinPolicy f L
    IsRegularPolicy pol ∧ IsActiveLearningPolicy pol M σ Kbar ∧
      (fun T : ℕ ↦ policyWorstCaseRegret pol M σ Kbar T) =Θ[atTop]
        (fun T : ℕ ↦ (T : ℝ) ^ ((1 / 2 : ℝ) + α)) ∧
      (∃ c_R > (0 : ℝ), ∃ C_R > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
        c_R * (T : ℝ) ^ ((1 / 2 : ℝ) + α) ≤ policyWorstCaseRegret pol M σ Kbar T ∧
          policyWorstCaseRegret pol M σ Kbar T ≤ C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + α)) ∧
      (∃ c_S > (0 : ℝ), ∃ C_S > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
        c_S * (T : ℝ) ^ (1 - α + β) / Real.log (T : ℝ) ≤
            policyWorstCaseVariability pol M σ Kbar T ∧
          policyWorstCaseVariability pol M σ Kbar T ≤ C_S * (T : ℝ) ^ (1 - α + β)) := by
  intro f L pol
  set γ : ℝ := α - β
  have hγ : γ ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨sub_nonneg.mpr hβ.2, by linarith [hα.2, hβ.1]⟩
  have hγ_exp : 1 - γ = 1 - α + β := by dsimp [γ]; ring
  have hγ_reg : (1 / 2 : ℝ) + γ + β = (1 / 2 : ℝ) + α := by dsimp [γ]; ring
  have hreg_pol : IsRegularPolicy pol := isRegularPolicy_regularUcbThenRoundRobinPolicy f L
  let ucbPol := ucbFPolicy (powLogExploration γ)
  obtain ⟨C₁, hC₁_pos, C_S, hCS_pos, hucb_ev⟩ :=
    ucbFPolicy_powLogExploration_bounds hM hσ hKbar ⟨hγ.1, hγ.2.le⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hucb_ev
  obtain ⟨C_P, hCP_pos, hprod_ev⟩ :=
    exists_const_eventually_worstCaseRegret_mul_worstCaseVariability_ge hM hσ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hprod_ev (ucbFAlgorithm 2 f) (isRegularAlgorithm_ucbFAlgorithm f)
      (isActiveLearning_ucbFAlgorithm_powLogExploration hM hσ le_rfl hγ))
  have hpow_div_tend : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (α - (1 / 2 : ℝ))) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by linarith [hα.2] : 0 < (1 / 2 : ℝ) - α)).comp
      tendsto_natCast_atTop_atTop).congr fun T ↦ by dsimp; congr 1; ring
  have hpow_top : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ ((1 / 2 : ℝ) + α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hα.1] : 0 < (1 / 2 : ℝ) + α)).comp tendsto_natCast_atTop_atTop
  have hev_small : ∀ᶠ T : ℕ in atTop,
      ((L T : ℝ) + 2 * (⌊Kbar⌋₊ : ℝ) ≤ (T : ℝ) / 2) ∧ (⌊Kbar⌋₊ : ℝ) ≤ (L T : ℝ) := by
    filter_upwards [hpow_div_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hpow_top.eventually_ge_atTop (⌊Kbar⌋₊ : ℝ),
      eventually_ge_atTop (max 4 (4 * (2 * ⌊Kbar⌋₊ + 1)))] with T hdiv hge hTbig
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hT_big : (4 : ℝ) * (2 * (⌊Kbar⌋₊ : ℝ) + 1) ≤ (T : ℝ) := by
      exact_mod_cast (le_max_right 4 _).trans hTbig
    have hrpow_eq : (T : ℝ) * (T : ℝ) ^ (α - (1 / 2 : ℝ)) = (T : ℝ) ^ ((1 / 2 : ℝ) + α) := by
      rw [← Real.rpow_one_add' hT_pos.le (by linarith [hα.1] : 1 + (α - (1 / 2 : ℝ)) ≠ 0)]
      congr 1; ring
    have hpow_le : (T : ℝ) ^ ((1 / 2 : ℝ) + α) ≤ (T : ℝ) / 4 := by
      linarith [mul_le_mul_of_nonneg_left hdiv.le hT_pos.le]
    have hL_lt : (L T : ℝ) < (T : ℝ) ^ ((1 / 2 : ℝ) + α) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hT_pos.le _)
    exact ⟨by linarith, hge.trans (Nat.le_ceil _)⟩
  have hev_log_le : ∀ᶠ T : ℕ in atTop, Real.log (T : ℝ) ≤ (T : ℝ) ^ β := by
    have hlo : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ β) := by
      simpa using isLittleO_log_rpow_rpow_atTop 1 hβ.1
    filter_upwards [(hlo.comp_tendsto tendsto_natCast_atTop_atTop).def zero_lt_one,
      eventually_ge_atTop 2] with T hT hT2
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    dsimp only [Function.comp_apply] at hT
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      abs_of_nonneg (Real.rpow_nonneg hT_pos.le _), one_mul] at hT
  have hev_bounds :
      ∀ᶠ T : ℕ in atTop,
        ((M / 2) * (T : ℝ) ^ ((1 / 2 : ℝ) + α) ≤ policyWorstCaseRegret pol M σ Kbar T ∧
          policyWorstCaseRegret pol M σ Kbar T ≤ (C₁ + 8 * M) * (T : ℝ) ^ ((1 / 2 : ℝ) + α)) ∧
        ((C_P / C₁) * (1 / 2 : ℝ) ^ (1 - α + β) * (T : ℝ) ^ (1 - α + β) / Real.log (T : ℝ) ≤
            policyWorstCaseVariability pol M σ Kbar T ∧
          policyWorstCaseVariability pol M σ Kbar T ≤ C_S * (T : ℝ) ^ (1 - α + β)) := by
    filter_upwards [hev_small, hev_log_le,
      eventually_ge_atTop (max 4 (max (2 * N₁) (2 * N₂)))] with T ⟨hsmall, hK_le_L⟩ hlog_beta hTbig
    have hT4 : 4 ≤ T := (le_max_left 4 _).trans hTbig
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hL_le_2pow : (L T : ℝ) ≤ 2 * (T : ℝ) ^ ((1 / 2 : ℝ) + α) := by
      have h1 : (1 : ℝ) ≤ (T : ℝ) ^ ((1 / 2 : ℝ) + α) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ T)) (by linarith [hα.1])
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hT_pos.le ((1 / 2 : ℝ) + α))]
    have hK_info : ∀ K ∈ Finset.Icc 2 ⌊Kbar⌋₊,
        let T₁ := regularPhase1Len K L T
        L T ≤ T - T₁ ∧ T - T₁ ≤ 2 * L T ∧ (T : ℝ) / 2 ≤ (T₁ : ℝ) ∧
        max N₁ (max N₂ 2) ≤ T₁ ∧ T₁ ≤ T := by
      intro K hK
      have hK_lo : 2 ≤ K := (Finset.mem_Icc.mp hK).1
      have hK_real : (K : ℝ) ≤ (⌊Kbar⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hK).2
      have hfit : K + (L T + K) ≤ T := by
        have : (K + (L T + K) : ℝ) ≤ (T : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨hsub_ge, hsub_le⟩ := regularPhase1Len_sub_bounds (by omega : 0 < K) L hfit
      have hT1_le : regularPhase1Len K L T ≤ T := regularPhase1Len_le K L T
      have hsub_le_half : ((T - regularPhase1Len K L T : ℕ) : ℝ) ≤ (T : ℝ) / 2 :=
        (Nat.cast_le.mpr hsub_le).trans (by push_cast; linarith)
      have hT1_ge_half : (T : ℝ) / 2 ≤ (regularPhase1Len K L T : ℝ) := by
        rw [Nat.cast_sub hT1_le] at hsub_le_half; linarith
      have hT1_big : max N₁ (max N₂ 2) ≤ regularPhase1Len K L T := by
        have h2 : 2 * max N₁ (max N₂ 2) ≤ T := by
          have := (le_max_left (2 * N₁) (2 * N₂)).trans ((le_max_right 4 _).trans hTbig)
          have := (le_max_right (2 * N₁) (2 * N₂)).trans ((le_max_right 4 _).trans hTbig)
          omega
        have hN_real : (max N₁ (max N₂ 2) : ℝ) ≤ (T : ℝ) / 2 := by
          have hcast : (2 * max N₁ (max N₂ 2) : ℝ) ≤ (T : ℝ) := by exact_mod_cast h2
          push_cast at hcast; linarith
        exact_mod_cast hN_real.trans hT1_ge_half
      have hK_le_L_nat : K ≤ L T := by exact_mod_cast hK_real.trans hK_le_L
      exact ⟨hsub_ge, by omega, hT1_ge_half, hT1_big, hT1_le⟩
    obtain ⟨hsub2_ge, _, hT12_ge_half, hT12_big, hT12_le⟩ :=
      hK_info 2 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor hKbar⟩)
    set T₁₂ := regularPhase1Len 2 L T
    have hR_lb : (M / 2) * (T : ℝ) ^ ((1 / 2 : ℝ) + α) ≤ policyWorstCaseRegret pol M σ Kbar T := by
      let ν := twoArmGaussianScaled σ M
      have hν_mem : ⟨2, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar :=
        ⟨by linarith, by exact_mod_cast hKbar,
          isSubgaussianInstance_twoArmGaussianScaled hM hσ hM.le le_rfl⟩
      obtain ⟨q, hq⟩ := dvd_sub_regularPhase1Len 2 L T
      have h2q_ge : (L T : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (hq ▸ hsub2_ge : L T ≤ 2 * q)
      have hq_ge : (T : ℝ) ^ ((1 / 2 : ℝ) + α) / 2 ≤ (q : ℝ) := by
        linarith [Nat.le_ceil ((T : ℝ) ^ ((1 / 2 : ℝ) + α))]
      have hopt := optMean_twoArmGaussianScaled_of_nonneg σ hM.le
      calc (M / 2) * (T : ℝ) ^ ((1 / 2 : ℝ) + α)
          = M * ((T : ℝ) ^ ((1 / 2 : ℝ) + α) / 2) := by ring
        _ ≤ M * (q : ℝ) := mul_le_mul_of_nonneg_left hq_ge hM.le
        _ = M * (rrPullCount 2 (T - T₁₂) 1 : ℝ) := by rw [hq, rrPullCount_mul_eq q 1]
        _ = ∑ i : Fin 2, armGap ν i * (rrPullCount 2 (T - T₁₂) i : ℝ) := by
            simp [Fin.sum_univ_two, armGap_def, hopt, ν]
        _ ≤ pseudoRegret (ucbFAlgorithm 2 f) ν T₁₂ +
              ∑ i : Fin 2, armGap ν i * (rrPullCount 2 (T - T₁₂) i : ℝ) :=
            le_add_of_nonneg_left (pseudoRegret_nonneg _ ν T₁₂)
        _ = pseudoRegret (pol.alg 2) ν T := by
            dsimp [pol]; rw [regularUcbThenRoundRobinPolicy_alg]
            exact (pseudoRegret_ucbThenRoundRobin f (regularPhase1Len 2 L) ν hT12_le).symm
        _ ≤ policyWorstCaseRegret pol M σ Kbar T := le_policyWorstCaseRegret pol hν_mem T
    have hR_ub : policyWorstCaseRegret pol M σ Kbar T ≤
        (C₁ + 8 * M) * (T : ℝ) ^ ((1 / 2 : ℝ) + α) := by
      refine policyWorstCaseRegret_le_of_forall_arms pol hM hσ hKbar T fun K _ hK ↦ ?_
      obtain ⟨_, hsubK_le, _, hT1K_big, hT1K_le⟩ := hK_info K hK
      set T₁ := regularPhase1Len K L T
      have hKle : (K : ℝ) ≤ Kbar :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hK).2).trans (Nat.floor_le (by linarith))
      have hT1_pos : (0 : ℝ) < T₁ := Nat.cast_pos.mpr (by omega)
      have hT1_cast_le : (T₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1K_le
      have hlog1_pos : 0 < Real.log (T₁ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < T₁))
      have hR1_ub := (hN₁ T₁ ((le_max_left _ _).trans hT1K_big)).1
      refine csSup_le ((subgaussianClass_nonempty (Finset.mem_Icc.mp hK).1 hM hσ).image _) ?_
      rintro _ ⟨ν, hν, rfl⟩
      change pseudoRegret (ucbThenRoundRobinAlgorithm K f (regularPhase1Len K L)) ν T ≤ _
      rw [pseudoRegret_ucbThenRoundRobin f (regularPhase1Len K L) ν hT1K_le]
      have hp1 : pseudoRegret (ucbFAlgorithm K f) ν T₁ ≤ C₁ * (T : ℝ) ^ ((1 / 2 : ℝ) + α) := by
        have h1 : pseudoRegret (ucbFAlgorithm K f) ν T₁ ≤
            policyWorstCaseRegret ucbPol M σ Kbar T₁ := by
          rw [← ucbFPolicy_alg (powLogExploration γ) K]
          exact le_policyWorstCaseRegret ucbPol ⟨by linarith, hKle, hν⟩ T₁
        have h2 := Real.rpow_le_rpow hT1_pos.le hT1_cast_le (by linarith [hγ.1] : 0 ≤ 1 / 2 + γ)
        have h3 : (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T : ℝ) ≤
            (T : ℝ) ^ ((1 / 2 : ℝ) + α) :=
          (mul_le_mul_of_nonneg_left hlog_beta (Real.rpow_nonneg hT_pos.le _)).trans_eq
            (by rw [← Real.rpow_add hT_pos, hγ_reg])
        calc pseudoRegret (ucbFAlgorithm K f) ν T₁
            ≤ C₁ * (T₁ : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T₁ : ℝ) := h1.trans hR1_ub
          _ ≤ C₁ * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2 hC₁_pos.le)
                (Real.log_le_log hT1_pos hT1_cast_le) hlog1_pos.le (by positivity)
          _ ≤ C₁ * (T : ℝ) ^ ((1 / 2 : ℝ) + α) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hC₁_pos.le
      have hp2 : ∑ i : Fin K, armGap ν i * (rrPullCount K (T - T₁) i : ℝ) ≤
          8 * M * (T : ℝ) ^ ((1 / 2 : ℝ) + α) := by
        have hsum1 : ∑ i : Fin K, armGap ν i * (rrPullCount K (T - T₁) i : ℝ) ≤
            2 * M * ((T - T₁ : ℕ) : ℝ) :=
          (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hν.armGap_le_two_mul i) (Nat.cast_nonneg _)).trans_eq
            (by rw [← Finset.mul_sum]; congr 1; exact_mod_cast sum_rrPullCount (K := K) (T - T₁))
        have hsub_real : ((T - T₁ : ℕ) : ℝ) ≤ 2 * (L T : ℝ) := by exact_mod_cast hsubK_le
        nlinarith
      linarith
    have hS_lb : (C_P / C₁) * (1 / 2 : ℝ) ^ (1 - α + β) * (T : ℝ) ^ (1 - α + β) /
        Real.log (T : ℝ) ≤ policyWorstCaseVariability pol M σ Kbar T := by
      have hT12_pos : (0 : ℝ) < T₁₂ := Nat.cast_pos.mpr (by omega)
      have hT12_cast_le : (T₁₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT12_le
      have hlog12_pos : 0 < Real.log (T₁₂ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < T₁₂))
      have hR12_ub : worstCaseRegret (ucbFAlgorithm 2 f) M σ T₁₂ ≤
          C₁ * (T₁₂ : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T₁₂ : ℝ) := by
        rw [← ucbFPolicy_alg (powLogExploration γ) 2]
        exact (worstCaseRegret_le_policyWorstCaseRegret ucbPol hM hσ le_rfl
          (by exact_mod_cast hKbar) T₁₂).trans (hN₁ T₁₂ ((le_max_left _ _).trans hT12_big)).1
      have hP12_lb : C_P * (T₁₂ : ℝ) ^ ((3 : ℝ) / 2) ≤
          worstCaseRegret (ucbFAlgorithm 2 f) M σ T₁₂ *
            worstCaseVariability (ucbFAlgorithm 2 f) M σ T₁₂ :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hT12_pos _)).mp
          (hN₂ T₁₂ ((le_max_left _ _).trans ((le_max_right _ _).trans hT12_big)))
      have hrpow_add : (T₁₂ : ℝ) ^ ((1 / 2 : ℝ) + γ) * (T₁₂ : ℝ) ^ (1 - γ) =
          (T₁₂ : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hT12_pos]; congr 1; ring
      have h1_lb : (C_P / C₁) * (T₁₂ : ℝ) ^ (1 - γ) / Real.log (T₁₂ : ℝ) ≤
          worstCaseVariability (ucbFAlgorithm 2 f) M σ T₁₂ := by
        have hmul := hP12_lb.trans (mul_le_mul_of_nonneg_right hR12_ub
          (worstCaseVariability_nonneg (ucbFAlgorithm 2 f) le_rfl hM hσ T₁₂))
        rw [div_le_iff₀ hlog12_pos, div_mul_eq_mul_div, div_le_iff₀ hC₁_pos]
        refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hT12_pos ((1 / 2 : ℝ) + γ))
        have hEq1 : (C_P * (T₁₂ : ℝ) ^ (1 - γ)) * (T₁₂ : ℝ) ^ ((1 / 2 : ℝ) + γ) =
            C_P * (T₁₂ : ℝ) ^ ((3 : ℝ) / 2) := by rw [← hrpow_add]; ring
        linarith
      have hpow1_ge : (1 / 2 : ℝ) ^ (1 - α + β) * (T : ℝ) ^ (1 - α + β) ≤ (T₁₂ : ℝ) ^ (1 - γ) := by
        rw [hγ_exp, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hT_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith [hα.2, hβ.1])
      have hrat : (C_P / C₁) * ((1 / 2 : ℝ) ^ (1 - α + β) * (T : ℝ) ^ (1 - α + β)) /
            Real.log (T : ℝ) ≤
          (C_P / C₁) * (T₁₂ : ℝ) ^ (1 - γ) / Real.log (T₁₂ : ℝ) :=
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow1_ge (div_nonneg hCP_pos.le hC₁_pos.le))
          hlog_pos.le).trans (div_le_div_of_nonneg_left (by positivity) hlog12_pos
            (Real.log_le_log hT12_pos hT12_cast_le))
      have hS2_eq : worstCaseVariability (pol.alg 2) M σ T =
          worstCaseVariability (ucbFAlgorithm 2 f) M σ T₁₂ := by
        dsimp [pol]; rw [regularUcbThenRoundRobinPolicy_alg]
        exact worstCaseVariability_ucbThenRoundRobin 2 f (regularPhase1Len 2 L) M σ hT12_le
      exact (by ring : (C_P / C₁) * (1 / 2 : ℝ) ^ (1 - α + β) * (T : ℝ) ^ (1 - α + β) /
        Real.log (T : ℝ) = _).le.trans (hrat.trans (h1_lb.trans (hS2_eq.symm.trans_le
          (worstCaseVariability_le_policyWorstCaseVariability pol hM hσ le_rfl
            (by exact_mod_cast hKbar) T))))
    have hS_ub : policyWorstCaseVariability pol M σ Kbar T ≤ C_S * (T : ℝ) ^ (1 - α + β) := by
      refine policyWorstCaseVariability_le_of_forall_arms pol hM hσ hKbar T fun K _ hK ↦ ?_
      obtain ⟨_, _, _, hT1K_big, hT1K_le⟩ := hK_info K hK
      set T₁ := regularPhase1Len K L T
      have hT1_pos : (0 : ℝ) < T₁ := Nat.cast_pos.mpr (by omega)
      have hKle : (K : ℝ) ≤ Kbar :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hK).2).trans (Nat.floor_le (by linarith))
      dsimp [pol]; rw [regularUcbThenRoundRobinPolicy_alg,
        worstCaseVariability_ucbThenRoundRobin K f (regularPhase1Len K L) M σ hT1K_le]
      have h1 : worstCaseVariability (ucbFAlgorithm K f) M σ T₁ ≤ C_S * (T₁ : ℝ) ^ (1 - γ) := by
        rw [← ucbFPolicy_alg (powLogExploration γ) K]
        exact (worstCaseVariability_le_policyWorstCaseVariability ucbPol hM hσ
          (Finset.mem_Icc.mp hK).1 hKle T₁).trans (hN₁ T₁ ((le_max_left _ _).trans hT1K_big)).2
      rw [← hγ_exp]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT1_pos.le (by exact_mod_cast hT1K_le) (by linarith [hγ.2])) hCS_pos.le)
    exact ⟨⟨hR_lb, hR_ub⟩, ⟨hS_lb, hS_ub⟩⟩
  have hact : IsActiveLearningPolicy pol M σ Kbar := by
    rw [isActiveLearningPolicy_def]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hpow_div_tend.const_mul (C₁ + 8 * M)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with T _
      exact div_nonneg (policyWorstCaseRegret_nonneg pol hM hσ hKbar T) (Nat.cast_nonneg T)
    · filter_upwards [hev_bounds, eventually_ge_atTop 1] with T hT hT1
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
      refine (div_le_div_of_nonneg_right hT.1.2 hT_pos.le).trans_eq ?_
      have hdiv : (T : ℝ) ^ ((1 / 2 : ℝ) + α) / (T : ℝ) = (T : ℝ) ^ (α - (1 / 2 : ℝ)) := by
        rw [div_eq_iff hT_pos.ne', ← Real.rpow_add_one hT_pos.ne']; congr 1; ring
      rw [mul_div_assoc, hdiv]
  have htheta :
      (fun T : ℕ ↦ policyWorstCaseRegret pol M σ Kbar T) =Θ[atTop]
        (fun T : ℕ ↦ (T : ℝ) ^ ((1 / 2 : ℝ) + α)) := by
    refine IsBigO.antisymm (IsBigO.of_bound (C₁ + 8 * M) ?_) (IsBigO.of_bound (2 / M) ?_)
    · filter_upwards [hev_bounds] with T hT
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (policyWorstCaseRegret_nonneg pol hM hσ hKbar T),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)]
      exact hT.1.2
    · filter_upwards [hev_bounds] with T hT
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (policyWorstCaseRegret_nonneg pol hM hσ hKbar T),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)]
      exact (by field_simp [hM.ne'] : (T : ℝ) ^ ((1 / 2 : ℝ) + α) =
        (2 / M) * ((M / 2) * (T : ℝ) ^ ((1 / 2 : ℝ) + α))).le.trans
        (mul_le_mul_of_nonneg_left hT.1.1 (by positivity))
  refine ⟨hreg_pol, hact, htheta, ⟨M / 2, by positivity, C₁ + 8 * M, by positivity, ?_⟩,
    ⟨(C_P / C₁) * (1 / 2 : ℝ) ^ (1 - α + β), by positivity, C_S, hCS_pos, ?_⟩⟩
  · filter_upwards [hev_bounds] with T hT; exact hT.1
  · filter_upwards [hev_bounds] with T hT; exact hT.2

/-! ### 4. Allocation Variability vs. Regret Variability (`prop:regret-variability`) -/

private noncomputable abbrev gScaled (π : BanditAlgorithm 2) (σ : ℝ) (T : ℕ) (Δ : ℝ) : ℝ :=
  expectedPulls π (twoArmGaussianScaled σ Δ) T 1

private noncomputable abbrev cLoc : ℝ := √((1 / 2 : ℝ) * Real.exp (-1 / 2)) / 4

/-- On `twoArmGaussianScaled σ Δ` with `Δ ≥ 0`, `\hat{R}_T = Δ N_{2, T}`, so
`\mathrm{sd}(\hat{R}_T) = Δ S_T(σ, Δ)`. -/
theorem regretVariability_twoArmGaussianScaled_of_nonneg (π : BanditAlgorithm 2) (σ : ℝ)
    (T : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    regretVariability π (twoArmGaussianScaled σ Δ) T =
      Δ * allocVariability π (twoArmGaussianScaled σ Δ) T := by
  have hopt := optMean_twoArmGaussianScaled_of_nonneg σ hΔ
  have hgap0 : armGap (twoArmGaussianScaled σ Δ) 0 = 0 := by simp [armGap_def, hopt]
  have hgap1 : armGap (twoArmGaussianScaled σ Δ) 1 = Δ := by simp [armGap_def, hopt]
  have heq : randomPseudoRegret (twoArmGaussianScaled σ Δ) T =
      fun h : History 2 T ↦ Δ * (pullCount 1 T h : ℝ) := by
    ext h; simp [randomPseudoRegret_def, Fin.sum_univ_two, hgap0, hgap1]
  rw [regretVariability_def, heq, variance_const_mul, Real.sqrt_mul (sq_nonneg Δ),
    Real.sqrt_sq hΔ, ← armPullStdDev_def, ← allocVariability_two_eq_armPullStdDev_one]

/-- Shifted recursive gap sequence starting at `\tilde\Delta_{0, T} = \sigma / (4 \sqrt{T})`. -/
private noncomputable def gapSeqPos (π : BanditAlgorithm 2) (σ : ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => σ / (4 * √(T : ℝ))
  | m + 1 => gapSeqPos π σ T m + σ / √(gScaled π σ T (gapSeqPos π σ T m))

private lemma gapSeqPos_nonneg (π : BanditAlgorithm 2) {σ : ℝ} (hσ : 0 ≤ σ) (T : ℕ) :
    ∀ m : ℕ, 0 ≤ gapSeqPos π σ T m
  | 0 => by dsimp [gapSeqPos]; positivity
  | m + 1 => add_nonneg (gapSeqPos_nonneg π hσ T m) (div_nonneg hσ (Real.sqrt_nonneg _))

private lemma gapSeqPos_mono (π : BanditAlgorithm 2) {σ : ℝ} (hσ : 0 ≤ σ) (T : ℕ) :
    Monotone (gapSeqPos π σ T) :=
  monotone_nat_of_le_succ fun _ ↦ le_add_of_nonneg_right (div_nonneg hσ (Real.sqrt_nonneg _))

private lemma add_quarter_mul_div_sqrt_le_gapSeqPos {π : BanditAlgorithm 2}
    (hπ : IsRegularAlgorithm π) {σ : ℝ} (hσ : 0 ≤ σ) {T : ℕ} (hT : 2 ≤ T) :
    ∀ m : ℕ, ((m : ℝ) + 1 / 4) * σ / √(T : ℝ) ≤ gapSeqPos π σ T m
  | 0 => by
    dsimp [gapSeqPos]; simp only [Nat.cast_zero, zero_add]
    exact (by ring : (1 / 4 : ℝ) * σ / √(T : ℝ) = σ / (4 * √(T : ℝ))).le
  | m + 1 => by
    rw [gapSeqPos, Nat.cast_succ]
    have h1 := hπ.one_le_expectedPulls (twoArmGaussianScaled σ (gapSeqPos π σ T m)) T 1 hT
    have hle := expectedPulls_le π (twoArmGaussianScaled σ (gapSeqPos π σ T m)) T 1
    have hstep : σ / √(T : ℝ) ≤ σ / √(gScaled π σ T (gapSeqPos π σ T m)) :=
      div_le_div_of_nonneg_left hσ (Real.sqrt_pos.mpr (zero_lt_one.trans_le h1))
        (Real.sqrt_le_sqrt hle)
    rw [show ((m : ℝ) + 1 + 1 / 4) * σ / √(T : ℝ) =
      ((m : ℝ) + 1 / 4) * σ / √(T : ℝ) + σ / √(T : ℝ) by ring]
    exact add_le_add (add_quarter_mul_div_sqrt_le_gapSeqPos hπ hσ hT m) hstep

private lemma mul_div_sqrt_lt_gapSeqPos {π : BanditAlgorithm 2} (hπ : IsRegularAlgorithm π)
    {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 2 ≤ T) (m : ℕ) :
    (m : ℝ) * σ / √(T : ℝ) < gapSeqPos π σ T m := by
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hσ) hsqrtT_pos).trans_le
    (add_quarter_mul_div_sqrt_le_gapSeqPos hπ hσ.le hT m)

private lemma gapSeqPos_zero_pull_ge {π : BanditAlgorithm 2} (hπ : IsRegularAlgorithm π)
    {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 ≤ T) :
    (3 : ℝ) * (T : ℝ) / 8 ≤ gScaled π σ T (gapSeqPos π σ T 0) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  let Δ₀ := gapSeqPos π σ T 0
  have hdiff := expectedPulls_sub_le_mul_sqrt_klDiv π (twoArmGaussianScaled σ 0)
    (twoArmGaussianScaled σ Δ₀) T
    (klDiv_interactionMeasure_twoArmGaussianScaled_ne_top π hσ.ne' T 0 Δ₀)
  change gScaled π σ T 0 - gScaled π σ T Δ₀ ≤ _ at hdiff
  rw [toReal_klDiv_interactionMeasure_twoArmGaussianScaled π hσ.ne' T 0 Δ₀,
    expectedPulls_twoArmGaussianScaled_zero hπ σ T] at hdiff
  have hΔ₀_sq : Δ₀ ^ 2 = σ ^ 2 / (16 * (T : ℝ)) := by
    dsimp [Δ₀, gapSeqPos]; rw [div_pow, mul_pow, Real.sq_sqrt hT_pos.le]; norm_num
  have hkl_eq : ((T : ℝ) / 2 * ((0 - Δ₀) ^ 2 / (2 * σ ^ 2))) / 2 = 1 / 128 := by
    rw [zero_sub, neg_sq, hΔ₀_sq]; field_simp [hT_pos.ne', hσ.ne']; norm_num
  have hsqrt_le : √(((T : ℝ) / 2 * ((0 - Δ₀) ^ 2 / (2 * σ ^ 2))) / 2) ≤ 1 / 8 := by
    rw [hkl_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le hT_pos.le
  dsimp [gScaled] at hdiff ⊢
  linarith [expectedPulls_twoArmGaussianScaled_zero hπ σ T]

private lemma sum_range_sub_gapSeqPos (π : BanditAlgorithm 2) (σ : ℝ) (T : ℕ) (g : ℝ → ℝ) :
    ∀ n : ℕ,
      ∑ m ∈ Finset.range n, (g (gapSeqPos π σ T m) - g (gapSeqPos π σ T (m + 1))) =
        g (gapSeqPos π σ T 0) - g (gapSeqPos π σ T n)
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_range_sub_gapSeqPos π σ T g n]; ring

private lemma harmonic_sum_le_one_add_log :
    ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.range n, (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 + Real.log (n : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := harmonic_sum_le_one_add_log (n + 1) (by omega)
    rw [Finset.sum_range_succ]
    have hlog := Real.log_le_sub_one_of_pos
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / ((n : ℝ) + 2))
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    have hdiff : ((n : ℝ) + 1) / ((n : ℝ) + 2) - 1 = -((1 : ℝ) / ((n : ℝ) + 2)) := by
      field_simp; ring
    have h1 : (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have h3 : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log ((n + 2 : ℕ) : ℝ) ≤
        -((1 : ℝ) / ((n : ℝ) + 2)) := by rw [← h1, ← h2]; linarith [hlog, hdiff]
    rw [h3]; linarith

private lemma one_add_half_mul_log_le_log {T : ℕ} (hT8 : 8 ≤ T) :
    1 + (1 / 2 : ℝ) * Real.log (T : ℝ) ≤ Real.log (T : ℝ) := by
  have hexp_lt : Real.exp (2 : ℝ) < 8 := by
    have h1 : Real.exp (1 : ℝ) < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h1_nn : 0 ≤ Real.exp (1 : ℝ) := (Real.exp_pos 1).le
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hlog2 : (2 : ℝ) ≤ Real.log (T : ℝ) :=
    (Real.log_exp 2).symm.le.trans
      (Real.log_le_log (Real.exp_pos 2) (hexp_lt.le.trans (by exact_mod_cast hT8)))
  linarith

private lemma gapSeqPos_stop_lt_B {π : BanditAlgorithm 2} {M σ B : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hB : 0 < B) (hBM : B ≤ M) {T : ℕ} (hT_pos : (0 : ℝ) < T)
    (hT_scale : (4 * σ / B) ^ 2 ≤ (T : ℝ))
    (hreg : worstCaseRegret π M σ T < (B / 8) * (T : ℝ)) {τ : ℕ} (hτ : 1 ≤ τ)
    (hbefore : ∀ m < τ, (T : ℝ) / 4 ≤ gScaled π σ T (gapSeqPos π σ T m) ∧
      gapSeqPos π σ T m < B) :
    gapSeqPos π σ T τ < B := by
  by_contra! hge_B
  let m₀ := τ - 1
  have hm₀_lt : m₀ < τ := Nat.sub_lt hτ zero_lt_one
  let Δ₀ := gapSeqPos π σ T m₀
  have hg_ge := (hbefore m₀ hm₀_lt).1
  have hstep_le : σ / √(gScaled π σ T Δ₀) ≤ B / 2 := by
    have hsq : (2 * σ / B) ^ 2 ≤ gScaled π σ T Δ₀ :=
      ((by ring : (2 * σ / B) ^ 2 = (4 * σ / B) ^ 2 / 4).le.trans
        (div_le_div_of_nonneg_right hT_scale (by norm_num))).trans hg_ge
    have hle := (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (by positivity : 0 ≤ 2 * σ / B))
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have hmul := mul_le_mul_of_nonneg_left hle (half_pos hB).le
    have hsimp : (B / 2) * (2 * σ / B) = σ := by field_simp [hB.ne']
    linarith
  have hsucc : gapSeqPos π σ T τ = Δ₀ + σ / √(gScaled π σ T Δ₀) := by
    rw [← Nat.sub_add_cancel hτ]; rfl
  have hΔ₀_ge : B / 2 ≤ Δ₀ := by linarith
  have hΔ₀_nn : 0 ≤ Δ₀ := gapSeqPos_nonneg π hσ.le T m₀
  have hprod_ge : (B / 8) * (T : ℝ) ≤ pseudoRegret π (twoArmGaussianScaled σ Δ₀) T := by
    rw [pseudoRegret_twoArmGaussianScaled_of_nonneg π σ T hΔ₀_nn]
    exact (by ring : (B / 8) * (T : ℝ) = (B / 2) * ((T : ℝ) / 4)).le.trans
      (mul_le_mul hΔ₀_ge hg_ge (by positivity) (by positivity))
  exact hreg.not_ge (hprod_ge.trans (le_worstCaseRegret π
    (isSubgaussianInstance_twoArmGaussianScaled hM hσ hΔ₀_nn ((hbefore m₀ hm₀_lt).2.le.trans hBM))
    T))

private lemma gapSeqPos_step_bound {π : BanditAlgorithm 2} (hπ : IsRegularAlgorithm π)
    {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) {T m : ℕ} (hT2 : 2 ≤ T)
    (hmem : ∀ k ≤ 1, twoArmGaussianScaled σ (gapSeqPos π σ T (m + k)) ∈ SubgaussianClass M σ 2)
    (hg_ge : (T : ℝ) / 4 ≤ gScaled π σ T (gapSeqPos π σ T m)) :
    gScaled π σ T (gapSeqPos π σ T m) - gScaled π σ T (gapSeqPos π σ T (m + 1)) ≤
      ((9 * worstCaseRegretVariability π M σ T * √(T : ℝ)) / (cLoc * σ)) *
        (1 / ((m : ℝ) + 1)) := by
  let Δₘ := gapSeqPos π σ T m
  let Δₙ := gapSeqPos π σ T (m + 1)
  let W := worstCaseRegretVariability π M σ T
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hcLoc_pos : 0 < cLoc := by dsimp [cLoc]; positivity
  have hm_nn : 0 ≤ Δₘ := gapSeqPos_nonneg π hσ.le T m
  have hn_nn : 0 ≤ Δₙ := gapSeqPos_nonneg π hσ.le T (m + 1)
  have hm_le_hn : Δₘ ≤ Δₙ := gapSeqPos_mono π hσ.le T (Nat.le_succ m)
  have hsqrt_g : √(T : ℝ) / 2 ≤ √(gScaled π σ T Δₘ) := by
    have h4 : √((T : ℝ) / 4) = √(T : ℝ) / 2 := by
      rw [Real.sqrt_div hT_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [← h4]; exact Real.sqrt_le_sqrt hg_ge
  have hstep_le : σ / √(gScaled π σ T Δₘ) ≤ 8 * Δₘ := by
    have h1 := div_le_div_of_nonneg_left hσ.le (by positivity) hsqrt_g
    have h2 : σ / (√(T : ℝ) / 2) = 8 * gapSeqPos π σ T 0 := by dsimp [gapSeqPos]; ring
    linarith [gapSeqPos_mono π hσ.le T (Nat.zero_le m)]
  have hn_le_9 : Δₙ ≤ 9 * Δₘ := by change Δₘ + σ / √(gScaled π σ T Δₘ) ≤ 9 * Δₘ; linarith
  have hloc := max_allocVariability_twoArmGaussianScaled_ge_local_step π hσ T Δₘ (by linarith)
  have hprod_W : (cLoc / 9) * Δₙ * |gScaled π σ T Δₘ - gScaled π σ T Δₙ| ≤ W := by
    have hmax_le : Δₘ * max (allocVariability π (twoArmGaussianScaled σ Δₘ) T)
          (allocVariability π (twoArmGaussianScaled σ Δₙ) T) ≤
        max (Δₘ * allocVariability π (twoArmGaussianScaled σ Δₘ) T)
          (Δₙ * allocVariability π (twoArmGaussianScaled σ Δₙ) T) := by
      rcases le_total (allocVariability π (twoArmGaussianScaled σ Δₘ) T)
          (allocVariability π (twoArmGaussianScaled σ Δₙ) T) with h | h
      · rw [max_eq_right h]
        exact (mul_le_mul_of_nonneg_right hm_le_hn (allocVariability_nonneg π _ T)).trans
          (le_max_right _ _)
      · rw [max_eq_left h]; exact le_max_left _ _
    have hW_m : Δₘ * allocVariability π (twoArmGaussianScaled σ Δₘ) T ≤ W := by
      rw [← regretVariability_twoArmGaussianScaled_of_nonneg π σ T hm_nn]
      exact le_worstCaseRegretVariability π (by simpa using hmem 0 zero_le_one) T
    have hW_n : Δₙ * allocVariability π (twoArmGaussianScaled σ Δₙ) T ≤ W := by
      rw [← regretVariability_twoArmGaussianScaled_of_nonneg π σ T hn_nn]
      exact le_worstCaseRegretVariability π (hmem 1 le_rfl) T
    have hlhs : (cLoc / 9) * Δₙ * |gScaled π σ T Δₘ - gScaled π σ T Δₙ| ≤
        Δₘ * (cLoc * |gScaled π σ T Δₘ - gScaled π σ T Δₙ|) :=
      (by ring : (cLoc / 9) * Δₙ * |gScaled π σ T Δₘ - gScaled π σ T Δₙ| =
        ((1 / 9 : ℝ) * Δₙ) * (cLoc * |gScaled π σ T Δₘ - gScaled π σ T Δₙ|)).le.trans
        (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hcLoc_pos.le (abs_nonneg _)))
    exact hlhs.trans
      ((mul_le_mul_of_nonneg_left hloc hm_nn).trans (hmax_le.trans (max_le hW_m hW_n)))
  have hn_ge_lb : ((m : ℝ) + 1) * σ / √(T : ℝ) ≤ Δₙ := by
    simpa [Nat.cast_succ] using (mul_div_sqrt_lt_gapSeqPos hπ hσ hT2 (m + 1)).le
  have habs_le : |gScaled π σ T Δₘ - gScaled π σ T Δₙ| ≤ (9 * W) / (cLoc * Δₙ) := by
    rw [le_div_iff₀ (mul_pos hcLoc_pos (lt_of_lt_of_le (by positivity) hn_ge_lb))]; linarith
  have hW_nn : 0 ≤ W := by
    obtain ⟨ν₀, hν₀⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
    exact (regretVariability_nonneg π ν₀ T).trans (le_worstCaseRegretVariability π hν₀ T)
  have hdiv_le : (9 * W) / (cLoc * Δₙ) ≤
      ((9 * W * √(T : ℝ)) / (cLoc * σ)) * (1 / ((m : ℝ) + 1)) := by
    have hden := mul_le_mul_of_nonneg_left hn_ge_lb hcLoc_pos.le
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 9 * W) (by positivity) hden).trans_eq ?_
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hcLoc_pos.ne', hσ.ne', hsqrtT_pos.ne', hm1_ne]
  exact (le_abs_self _).trans (habs_le.trans hdiv_le)

private lemma regretVariability_lower_of_lt_div_eight {π : BanditAlgorithm 2}
    (hπ : IsRegularAlgorithm π) {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) {T : ℕ}
    (hT_scale : (4 * σ / min M σ) ^ 2 ≤ (T : ℝ))
    (hreg : worstCaseRegret π M σ T < (min M σ / 8) * (T : ℝ)) :
    (cLoc * σ / 72) ≤ (Real.log (T : ℝ) / √(T : ℝ)) * worstCaseRegretVariability π M σ T := by
  classical
  let B := min M σ
  have hB : 0 < B := lt_min hM hσ
  have h4_le : (4 : ℝ) ≤ 4 * σ / B := (le_div_iff₀ hB).mpr (by linarith [min_le_right M σ])
  have hT16 : 16 ≤ T := by exact_mod_cast (by nlinarith : (16 : ℝ) ≤ (4 * σ / B) ^ 2).trans hT_scale
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrtT_ge : 4 * σ / B ≤ √(T : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * σ / B)]; exact Real.sqrt_le_sqrt hT_scale
  let P : ℕ → Prop :=
    fun m ↦ gScaled π σ T (gapSeqPos π σ T m) < (T : ℝ) / 4 ∨ B ≤ gapSeqPos π σ T m
  have hex : ∃ m : ℕ, P m := by
    refine ⟨T, Or.inr ?_⟩
    have hsqrt1 : (1 : ℝ) ≤ √(T : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ T))
    calc B ≤ 1 * σ := by linarith [min_le_right M σ]
      _ ≤ √(T : ℝ) * σ := mul_le_mul_of_nonneg_right hsqrt1 hσ.le
      _ = (T : ℝ) * σ / √(T : ℝ) := by rw [mul_div_right_comm, Real.div_sqrt]
      _ ≤ gapSeqPos π σ T T := (mul_div_sqrt_lt_gapSeqPos hπ hσ (by omega) T).le
  let τ : ℕ := Nat.find hex
  have hτ_spec : P τ := Nat.find_spec hex
  have h0_not : ¬ P 0 := by
    dsimp [P]; push Not
    refine ⟨by linarith [gapSeqPos_zero_pull_ge hπ hσ (by omega : 1 ≤ T)], ?_⟩
    have hdiv : σ / √(T : ℝ) ≤ B / 4 := by
      rw [div_le_iff₀ hsqrtT_pos]
      have hmul := mul_le_mul_of_nonneg_left hsqrtT_ge (by positivity : (0 : ℝ) ≤ B / 4)
      have hsimp : (B / 4) * (4 * σ / B) = σ := by field_simp [hB.ne']
      linarith
    have h4 : gapSeqPos π σ T 0 = (σ / √(T : ℝ)) / 4 := by dsimp [gapSeqPos]; ring
    linarith
  have hτ_pos : 1 ≤ τ := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero fun h0 ↦ h0_not (h0 ▸ hτ_spec))
  have hbefore : ∀ m < τ, (T : ℝ) / 4 ≤ gScaled π σ T (gapSeqPos π σ T m) ∧
      gapSeqPos π σ T m < B :=
    fun m hm ↦ by have h := Nat.find_min hex hm; dsimp [P] at h; push Not at h; exact h
  have hτ_lt_B : gapSeqPos π σ T τ < B :=
    gapSeqPos_stop_lt_B hM hσ hB (min_le_left M σ) hT_pos hT_scale hreg hτ_pos hbefore
  have hgτ_lt : gScaled π σ T (gapSeqPos π σ T τ) < (T : ℝ) / 4 :=
    hτ_spec.resolve_right hτ_lt_B.not_ge
  have hτ_lt_sqrt : (τ : ℝ) < √(T : ℝ) := by
    have h1 := (div_lt_iff₀ hsqrtT_pos).mp
      ((mul_div_sqrt_lt_gapSeqPos hπ hσ (by omega) τ).trans (hτ_lt_B.trans_le (min_le_right M σ)))
    exact (mul_lt_mul_iff_left₀ hσ).mp (by linarith)
  let W := worstCaseRegretVariability π M σ T
  have hW_nn : 0 ≤ W := by
    obtain ⟨ν₀, hν₀⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
    exact (regretVariability_nonneg π ν₀ T).trans (le_worstCaseRegretVariability π hν₀ T)
  have hcLoc_pos : 0 < cLoc := by dsimp [cLoc]; positivity
  have htele : (T : ℝ) / 8 ≤ ∑ m ∈ Finset.range τ,
      (gScaled π σ T (gapSeqPos π σ T m) - gScaled π σ T (gapSeqPos π σ T (m + 1))) := by
    rw [sum_range_sub_gapSeqPos]; linarith [gapSeqPos_zero_pull_ge hπ hσ (by omega : 1 ≤ T)]
  have hsum_ub : ∑ m ∈ Finset.range τ,
        (gScaled π σ T (gapSeqPos π σ T m) - gScaled π σ T (gapSeqPos π σ T (m + 1))) ≤
      ((9 * W * √(T : ℝ)) / (cLoc * σ)) * Real.log (T : ℝ) := by
    have hlog_le : Real.log (τ : ℝ) ≤ (1 / 2 : ℝ) * Real.log (T : ℝ) :=
      (Real.log_le_log (Nat.cast_pos.mpr hτ_pos) hτ_lt_sqrt.le).trans_eq
        (by rw [Real.log_sqrt hT_pos.le]; ring)
    calc ∑ m ∈ Finset.range τ,
          (gScaled π σ T (gapSeqPos π σ T m) - gScaled π σ T (gapSeqPos π σ T (m + 1)))
        ≤ ∑ m ∈ Finset.range τ, ((9 * W * √(T : ℝ)) / (cLoc * σ)) * (1 / ((m : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_lt := Finset.mem_range.mp hm
          refine gapSeqPos_step_bound hπ hM hσ (by omega) (fun k hk ↦ ?_) (hbefore m hm_lt).1
          exact isSubgaussianInstance_twoArmGaussianScaled hM hσ
            (gapSeqPos_nonneg π hσ.le T (m + k))
            (((gapSeqPos_mono π hσ.le T (by omega : m + k ≤ τ)).trans_lt hτ_lt_B).le.trans
              (min_le_left M σ))
      _ = ((9 * W * √(T : ℝ)) / (cLoc * σ)) * ∑ m ∈ Finset.range τ, (1 / ((m : ℝ) + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((9 * W * √(T : ℝ)) / (cLoc * σ)) * (1 + Real.log (τ : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log τ hτ_pos) (by positivity)
      _ ≤ ((9 * W * √(T : ℝ)) / (cLoc * σ)) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left
            (by linarith [one_add_half_mul_log_le_log (by omega : 8 ≤ T)]) (by positivity)
  have hmul_T : (cLoc * σ / 72) * (T : ℝ) ≤ (Real.log (T : ℝ) / √(T : ℝ)) * W * (T : ℝ) := by
    have h1 : (cLoc * σ / 72) * (T : ℝ) = (cLoc * σ / 9) * ((T : ℝ) / 8) := by ring
    have h2 : (cLoc * σ / 9) * (((9 * W * √(T : ℝ)) / (cLoc * σ)) * Real.log (T : ℝ)) =
        (Real.log (T : ℝ) / √(T : ℝ)) * W * (T : ℝ) := by
      calc (cLoc * σ / 9) * (((9 * W * √(T : ℝ)) / (cLoc * σ)) * Real.log (T : ℝ))
          = (Real.log (T : ℝ) / √(T : ℝ)) * W * (√(T : ℝ) * √(T : ℝ)) := by
              field_simp [hcLoc_pos.ne', hσ.ne', hsqrtT_pos.ne']
        _ = (Real.log (T : ℝ) / √(T : ℝ)) * W * (T : ℝ) := by rw [Real.mul_self_sqrt hT_pos.le]
    exact h1.le.trans
      ((mul_le_mul_of_nonneg_left (htele.trans hsum_ub) (by positivity)).trans_eq h2)
  exact le_of_mul_le_mul_right hmul_T hT_pos

/-- **Worst-case regret variability lower bound** for
two-armed bandit algorithms over `SubgaussianClass M σ 2`. -/
theorem worstCaseRegretVariability_lower_bound {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) :
    ∃ c₄ > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π →
      IsActiveLearning π M σ → ∀ᶠ T : ℕ in atTop,
        c₄ ≤ (Real.log (T : ℝ) / √(T : ℝ)) * worstCaseRegretVariability π M σ T := by
  let B := min M σ
  have hB : 0 < B := lt_min hM hσ
  refine ⟨cLoc * σ / 72, by dsimp [cLoc]; positivity, fun π hπ hact ↦ ?_⟩
  let T₀ := ⌈(4 * σ / B) ^ 2⌉₊
  filter_upwards [hact.eventually (gt_mem_nhds (by positivity : 0 < B / 8)),
    eventually_ge_atTop (max T₀ 1)] with T hreg hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr ((le_max_right T₀ 1).trans hT)
  have hT_scale : (4 * σ / B) ^ 2 ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left T₀ 1).trans hT))
  exact regretVariability_lower_of_lt_div_eight hπ hM hσ hT_scale ((div_lt_iff₀ hT_pos).mp hreg)

/-- **Worst-case regret variability lower bound** (`\label{prop:regret-variability}`, `ℝ≥0∞`-valued
`liminf` form) for two-armed bandit algorithms. -/
theorem liminf_worstCaseRegretVariability_gt {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) :
    ∃ c₄ > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π →
      IsActiveLearning π M σ →
        ENNReal.ofReal c₄ < liminf (fun T : ℕ ↦
          ENNReal.ofReal ((Real.log (T : ℝ) / √(T : ℝ)) *
            worstCaseRegretVariability π M σ T)) atTop := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := worstCaseRegretVariability_lower_bound hM hσ
  refine ⟨c₀ / 2, half_pos hc₀_pos, fun π hπ hact ↦ ?_⟩
  refine ((ENNReal.ofReal_lt_ofReal_iff hc₀_pos).mpr (half_lt_self hc₀_pos)).trans_le
    (le_liminf_of_le (h := ?_))
  filter_upwards [hc₀ π hπ hact] with T hT
  exact ENNReal.ofReal_le_ofReal hT

/-- **Worst-case regret variability lower bound** over
`BoundedArmSubgaussianClass M σ Kbar` (`0 < M`, `0 < σ`, `2 ≤ Kbar`). -/
theorem policyWorstCaseRegretVariability_lower_bound {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) :
    ∃ c₄ > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol →
      IsActiveLearningPolicy pol M σ Kbar → ∀ᶠ T : ℕ in atTop,
        c₄ ≤ (Real.log (T : ℝ) / √(T : ℝ)) *
          policyWorstCaseRegretVariability pol M σ Kbar T := by
  obtain ⟨c₄, hc₄_pos, hc₄⟩ := worstCaseRegretVariability_lower_bound hM hσ
  have hK2 : ((2 : ℕ) : ℝ) ≤ Kbar := by exact_mod_cast hKbar
  refine ⟨c₄, hc₄_pos, fun pol hpol hact ↦ ?_⟩
  filter_upwards [hc₄ (pol.alg 2) (hpol 2 le_rfl) (hact.at_arms hM hσ le_rfl hK2),
    eventually_ge_atTop 1] with T hT hT1
  have hfac_nn : 0 ≤ Real.log (T : ℝ) / √(T : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hT1)) (Real.sqrt_nonneg _)
  exact hT.trans (mul_le_mul_of_nonneg_left
    (worstCaseRegretVariability_le_policyWorstCaseRegretVariability pol hM hσ le_rfl hK2 T)
    hfac_nn)

/-- **Worst-case regret variability lower bound** (`\label{prop:regret-variability}`, `ℝ≥0∞`-valued
`liminf` form) over `BoundedArmSubgaussianClass M σ Kbar`. -/
theorem liminf_policyWorstCaseRegretVariability_gt {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) :
    ∃ c₄ > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol →
      IsActiveLearningPolicy pol M σ Kbar →
        ENNReal.ofReal c₄ < liminf (fun T : ℕ ↦
          ENNReal.ofReal ((Real.log (T : ℝ) / √(T : ℝ)) *
            policyWorstCaseRegretVariability pol M σ Kbar T)) atTop := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := policyWorstCaseRegretVariability_lower_bound hM hσ hKbar
  refine ⟨c₀ / 2, half_pos hc₀_pos, fun pol hpol hact ↦ ?_⟩
  refine ((ENNReal.ofReal_lt_ofReal_iff hc₀_pos).mpr (half_lt_self hc₀_pos)).trans_le
    (le_liminf_of_le (h := ?_))
  filter_upwards [hc₀ pol hpol hact] with T hT
  exact ENNReal.ofReal_le_ofReal hT

/-- **Two-armed `UCB-f` regret variability `limsup` bound**
under `HasSubgaussianFluidGrowth M 2 f`, with explicit constant `c₅ = 2`. -/
theorem limsup_ucbF_twoArm_regretVariability_lt_of_fluidGrowth {M σ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M 2 f) :
    limsup (fun T : ℕ ↦
      ENNReal.ofReal (worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T /
        (√(T : ℝ) * Real.log (T : ℝ)))) atTop < ENNReal.ofReal (2 : ℝ) := by
  have hev : ∀ᶠ T : ℕ in atTop,
      ENNReal.ofReal (worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T /
        (√(T : ℝ) * Real.log (T : ℝ))) ≤ ENNReal.ofReal √2 := by
    filter_upwards [ucbF_twoArm_worstCaseRegretVariability_le_of_fluidGrowth hM hσ hf,
      eventually_ge_atTop 2] with T hle hT2
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    exact ENNReal.ofReal_le_ofReal
      ((div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hT_pos) hlog_pos)).mpr hle)
  have hsqrt2_lt : √(2 : ℝ) < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  exact (limsup_le_of_le (h := hev)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr hsqrt2_lt)

/-- **Two-armed `UCB-f` regret variability `limsup` bound**
for any `IsAdmissibleExploration f`, with explicit constant `c₅ = 2`. -/
theorem limsup_ucbF_twoArm_regretVariability_lt {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    limsup (fun T : ℕ ↦
      ENNReal.ofReal (worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T /
        (√(T : ℝ) * Real.log (T : ℝ)))) atTop < ENNReal.ofReal (2 : ℝ) :=
  limsup_ucbF_twoArm_regretVariability_lt_of_fluidGrowth hM hσ
    (hf.hasSubgaussianFluidGrowth hM le_rfl)

/-- **Two-armed `UCB-f` regret variability `liminf` bound**
under `HasSubgaussianFluidGrowth M 2 f`, with explicit constant `c₅ = 2`. -/
theorem liminf_ucbF_twoArm_regretVariability_lt_of_fluidGrowth {M σ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M 2 f) :
    liminf (fun T : ℕ ↦
      ENNReal.ofReal (worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T /
        (√(T : ℝ) * Real.log (T : ℝ)))) atTop < ENNReal.ofReal (2 : ℝ) :=
  (liminf_le_limsup).trans_lt (limsup_ucbF_twoArm_regretVariability_lt_of_fluidGrowth hM hσ hf)

/-- **Two-armed `UCB-f` regret variability `liminf` bound**
for any `IsAdmissibleExploration f`, with explicit constant `c₅ = 2`. -/
theorem liminf_ucbF_twoArm_regretVariability_lt {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    liminf (fun T : ℕ ↦
      ENNReal.ofReal (worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T /
        (√(T : ℝ) * Real.log (T : ℝ)))) atTop < ENNReal.ofReal (2 : ℝ) :=
  liminf_ucbF_twoArm_regretVariability_lt_of_fluidGrowth hM hσ
    (hf.hasSubgaussianFluidGrowth hM le_rfl)

/-- Existential-constant form of the two-armed `UCB-f` regret variability upper bound. -/
theorem exists_const_liminf_ucbF_twoArm_regretVariability_lt {M σ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) :
    ∃ c₅ > (0 : ℝ), ∀ (f : ℕ → ℝ), IsAdmissibleExploration f →
      liminf (fun T : ℕ ↦
        ENNReal.ofReal (worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T /
          (√(T : ℝ) * Real.log (T : ℝ)))) atTop < ENNReal.ofReal c₅ :=
  ⟨2, zero_lt_two, fun _ hf ↦ liminf_ucbF_twoArm_regretVariability_lt hM hσ hf⟩

end Papers.arxiv_2602_07472
