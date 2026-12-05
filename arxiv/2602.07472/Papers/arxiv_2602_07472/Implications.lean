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

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bandit Allocational Instability: Implications for Platform Operations

This module formalizes the platform operations mean-risk objective, minimax value lower bound,
and near-optimal tuning of `UCB-f` (`\rho \in [0, 2]`) from Section 5
and Appendix E of:

* Yilun Chen, Jiaqi Lu, *"Bandit Allocational Instability"*, arXiv:2602.07472v1.

All declarations are proved under standard Lean axioms.

## Main declarations

* Platform loss & bounds: `platformLoss`, `worstCasePlatformLoss`,
  `policyWorstCasePlatformLoss`, `platformLossScale`,
  `exists_const_eventually_worstCasePlatformLoss_div_scale_ge`,
  `exists_const_liminf_worstCasePlatformLoss_div_scale_gt`,
  `exists_const_eventually_policyWorstCasePlatformLoss_div_scale_ge`,
  `exists_const_liminf_policyWorstCasePlatformLoss_div_scale_gt`, `platformExplorationExp`,
  `ucbFPolicy_powLogExploration_platformLoss_bounds`,
  `ucbFPolicy_powLogExploration_platformLoss_isBigO`.

## Source correspondence

* `Arxiv_main.tex`, Section 5 and
  Appendix E: `\label{eq:platform-problem}` and
  `\label{cor:platform-value-lower-bound}`.

## Formalization notes

* At `\rho = 2` in `\label{cor:platform-value-lower-bound}`, `f(t) = \sqrt{t} \log t` has
  `\sqrt{t} / f(t) = 1 / \log t` strictly decreasing, yet still satisfies
  `HasSubgaussianFluidGrowth` (`Papers/arxiv_2602_07472/FluidBalance.lean`), yielding the stated
  platform-loss upper bound across all `\rho \in [0, 2]`.
-/

public section

namespace Papers.arxiv_2602_07472

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- Local measurable-space instance on `History K t` for kernel and integral synthesis. -/
local instance instMeasurableSpaceHistoryImpLocal (K t : ℕ) : MeasurableSpace (History K t) :=
  instMeasurableSpaceHistory K t

/-! ### 1. Platform Operations Objective, Lower Bound, and Achievability -/

/-- The platform's mean-risk loss `R_T(\nu) + (S_T(\nu))^\rho` combining expected pseudo-regret
and risk-aversion disutility. -/
noncomputable def platformLoss {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (ρ : ℝ)
    (T : ℕ) : ℝ := pseudoRegret π ν T + (allocVariability π ν T) ^ ρ
theorem platformLoss_def {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (ρ : ℝ)
    (T : ℕ) : platformLoss π ν ρ T = pseudoRegret π ν T + (allocVariability π ν T) ^ ρ := by rfl
theorem platformLoss_nonneg {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K) (ρ : ℝ)
    (T : ℕ) : 0 ≤ platformLoss π ν ρ T :=
  add_nonneg (pseudoRegret_nonneg π ν T) (Real.rpow_nonneg (allocVariability_nonneg π ν T) ρ)
theorem pseudoRegret_le_platformLoss {K : ℕ} (π : BanditAlgorithm K) (ν : BanditInstance K)
    (ρ : ℝ) (T : ℕ) : pseudoRegret π ν T ≤ platformLoss π ν ρ T :=
  le_add_of_nonneg_right (Real.rpow_nonneg (allocVariability_nonneg π ν T) ρ)
theorem allocVariability_rpow_le_platformLoss {K : ℕ} (π : BanditAlgorithm K)
    (ν : BanditInstance K) (ρ : ℝ) (T : ℕ) :
    (allocVariability π ν T) ^ ρ ≤ platformLoss π ν ρ T :=
  le_add_of_nonneg_left (pseudoRegret_nonneg π ν T)

/-- Worst-case platform loss `\sup_{\nu \in \mathfrak{P}_{\mathrm{sg}}(M, \sigma, K)}
(R_T(\nu) + S_T(\nu)^\rho)`. -/
noncomputable def worstCasePlatformLoss {K : ℕ} (π : BanditAlgorithm K) (M σ ρ : ℝ) (T : ℕ) :
    ℝ := sSup ((fun ν ↦ platformLoss π ν ρ T) '' SubgaussianClass M σ K)
theorem worstCasePlatformLoss_def {K : ℕ} (π : BanditAlgorithm K) (M σ ρ : ℝ) (T : ℕ) :
    worstCasePlatformLoss π M σ ρ T =
      sSup ((fun ν ↦ platformLoss π ν ρ T) '' SubgaussianClass M σ K) := by rfl
theorem bddAbove_platformLoss_subgaussianClass {K : ℕ} (π : BanditAlgorithm K) (M σ : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ) :
    BddAbove ((fun ν ↦ platformLoss π ν ρ T) '' SubgaussianClass M σ K) := by
  refine ⟨2 * M * T + (T : ℝ) ^ ρ, ?_⟩; rintro _ ⟨ν, hν, rfl⟩
  exact add_le_add (hν.pseudoRegret_le π T)
    (Real.rpow_le_rpow (allocVariability_nonneg π ν T) (allocVariability_le π ν T) hρ)
theorem le_worstCasePlatformLoss {K : ℕ} (π : BanditAlgorithm K) {M σ ρ : ℝ} (hρ : 0 ≤ ρ)
    {ν : BanditInstance K} (hν : ν ∈ SubgaussianClass M σ K) (T : ℕ) :
    platformLoss π ν ρ T ≤ worstCasePlatformLoss π M σ ρ T :=
  le_csSup (bddAbove_platformLoss_subgaussianClass π M σ hρ T) ⟨ν, hν, rfl⟩
theorem worstCasePlatformLoss_nonneg {K : ℕ} (π : BanditAlgorithm K) {M σ ρ : ℝ} (hK : 2 ≤ K)
    (hM : 0 < M) (hσ : 0 < σ) (hρ : 0 ≤ ρ) (T : ℕ) :
    0 ≤ worstCasePlatformLoss π M σ ρ T :=
  let ⟨ν, hν⟩ := subgaussianClass_nonempty hK hM hσ
  (platformLoss_nonneg π ν ρ T).trans (le_worstCasePlatformLoss π hρ hν T)

private lemma subgaussian_sSup_le {K : ℕ} {M σ B : ℝ} (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ)
    (F : BanditInstance K → ℝ) (hF : ∀ ν ∈ SubgaussianClass M σ K, F ν ≤ B) :
    sSup (F '' SubgaussianClass M σ K) ≤ B := by
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩; exact hF ν hν

theorem worstCaseRegret_le_worstCasePlatformLoss {K : ℕ} (π : BanditAlgorithm K) {M σ ρ : ℝ}
    (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ) (hρ : 0 ≤ ρ) (T : ℕ) :
    worstCaseRegret π M σ T ≤ worstCasePlatformLoss π M σ ρ T :=
  subgaussian_sSup_le hK hM hσ _ fun ν hν ↦
    (pseudoRegret_le_platformLoss π ν ρ T).trans (le_worstCasePlatformLoss π hρ hν T)

private lemma sSup_rpow_le {S : Set ℝ} {ρ L : ℝ} (hSne : S.Nonempty) (hS0 : ∀ x ∈ S, 0 ≤ x)
    (hρ : 0 ≤ ρ) (hL0 : 0 ≤ L) (hSL : ∀ x ∈ S, x ^ ρ ≤ L) : (sSup S) ^ ρ ≤ L := by
  have ⟨x₀, hx₀⟩ := hSne; rcases eq_or_lt_of_le hρ with rfl | hρp
  · simpa using hSL x₀ hx₀
  · have hub : ∀ x ∈ S, x ≤ L ^ (1 / ρ) := fun x hx ↦ by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (hS0 x hx) ρ) (hSL x hx)
        (by positivity : 0 ≤ 1 / ρ)
      rwa [← Real.rpow_mul (hS0 x hx), mul_one_div_cancel hρp.ne', Real.rpow_one] at h
    have hnn : 0 ≤ sSup S := (hS0 x₀ hx₀).trans (le_csSup ⟨L ^ (1 / ρ), hub⟩ hx₀)
    exact (Real.rpow_le_rpow hnn (csSup_le hSne hub) hρ).trans_eq
      (by rw [← Real.rpow_mul hL0, one_div_mul_cancel hρp.ne', Real.rpow_one])

theorem worstCaseVariability_rpow_le_worstCasePlatformLoss {K : ℕ} (π : BanditAlgorithm K)
    {M σ ρ : ℝ} (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ) (hρ : 0 ≤ ρ) (T : ℕ) :
    (worstCaseVariability π M σ T) ^ ρ ≤ worstCasePlatformLoss π M σ ρ T := by
  rw [worstCaseVariability_def]
  refine sSup_rpow_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_ hρ
    (worstCasePlatformLoss_nonneg π hK hM hσ hρ T) ?_
  · rintro _ ⟨ν, _, rfl⟩; exact allocVariability_nonneg π ν T
  · rintro _ ⟨ν, hν, rfl⟩
    exact (allocVariability_rpow_le_platformLoss π ν ρ T).trans
      (le_worstCasePlatformLoss π hρ hν T)

theorem worstCasePlatformLoss_le_add {K : ℕ} (π : BanditAlgorithm K) {M σ ρ : ℝ}
    (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ) (hρ : 0 ≤ ρ) (T : ℕ) :
    worstCasePlatformLoss π M σ ρ T ≤
      worstCaseRegret π M σ T + (worstCaseVariability π M σ T) ^ ρ :=
  subgaussian_sSup_le hK hM hσ _ fun ν hν ↦ add_le_add (le_worstCaseRegret π hν T)
    (Real.rpow_le_rpow (allocVariability_nonneg π ν T) (le_worstCaseVariability π hν T) hρ)

/-- Worst-case platform loss of a `BanditPolicy` over `BoundedArmSubgaussianClass M σ Kbar`. -/
noncomputable def policyWorstCasePlatformLoss (pol : BanditPolicy) (M σ Kbar ρ : ℝ) (T : ℕ) :
    ℝ :=
  sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
    ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = platformLoss (pol.alg K) ν ρ T}
theorem policyWorstCasePlatformLoss_def (pol : BanditPolicy) (M σ Kbar ρ : ℝ) (T : ℕ) :
    policyWorstCasePlatformLoss pol M σ Kbar ρ T =
      sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
        ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = platformLoss (pol.alg K) ν ρ T} := by
  rfl
theorem policyWorstCasePlatformLoss_eq_sSup_image (pol : BanditPolicy) (M σ Kbar ρ : ℝ) (T : ℕ) :
    policyWorstCasePlatformLoss pol M σ Kbar ρ T =
      sSup ((fun p : Σ K : ℕ, BanditInstance K ↦ if hK : p.1 ≠ 0 then
          let _ : NeZero p.1 := ⟨hK⟩; platformLoss (pol.alg p.1) p.2 ρ T else 0) ''
        BoundedArmSubgaussianClass M σ Kbar) := by
  rw [policyWorstCasePlatformLoss_def]; congr 1; ext r; constructor
  · rintro ⟨K, _, ν, hp, rfl⟩; exact ⟨⟨K, ν⟩, hp, by simp [NeZero.ne K]⟩
  · rintro ⟨⟨K, ν⟩, hp, rfl⟩; have h2 : 2 ≤ K := hp.2.2.two_le_arms
    exact ⟨K, ⟨by omega⟩, ν, hp, by simp [show K ≠ 0 by omega]⟩
theorem bddAbove_platformLoss_boundedArmSubgaussianClass (pol : BanditPolicy) (M σ Kbar : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (T : ℕ) :
    BddAbove {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
      ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = platformLoss (pol.alg K) ν ρ T} := by
  refine ⟨2 * M * T + (T : ℝ) ^ ρ, ?_⟩; rintro _ ⟨K, _, ν, ⟨_, _, hν⟩, rfl⟩
  exact add_le_add (hν.pseudoRegret_le _ T)
    (Real.rpow_le_rpow (allocVariability_nonneg _ ν T) (allocVariability_le _ ν T) hρ)
theorem le_policyWorstCasePlatformLoss (pol : BanditPolicy) {M σ Kbar ρ : ℝ} (hρ : 0 ≤ ρ)
    {K : ℕ} [hK0 : NeZero K] {ν : BanditInstance K}
    (hp : ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar) (T : ℕ) :
    platformLoss (pol.alg K) ν ρ T ≤ policyWorstCasePlatformLoss pol M σ Kbar ρ T :=
  le_csSup (bddAbove_platformLoss_boundedArmSubgaussianClass pol M σ Kbar hρ T)
    ⟨K, hK0, ν, hp, rfl⟩
theorem worstCasePlatformLoss_le_policyWorstCasePlatformLoss (pol : BanditPolicy)
    {M σ Kbar ρ : ℝ} (hρ : 0 ≤ ρ) {K : ℕ} [NeZero K] (hM : 0 < M) (hσ : 0 < σ)
    (hK : 2 ≤ K) (hKbar : (K : ℝ) ≤ Kbar) (T : ℕ) :
    worstCasePlatformLoss (pol.alg K) M σ ρ T ≤ policyWorstCasePlatformLoss pol M σ Kbar ρ T :=
  subgaussian_sSup_le hK hM hσ _ fun ν hν ↦
    le_policyWorstCasePlatformLoss pol hρ
      ⟨(Nat.cast_pos.mpr (by omega : 0 < K)).trans_le hKbar, hKbar, hν⟩ T

private lemma boundedArmSet_platform_nonempty {α : Type*} {M σ Kbar : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (F : (K : ℕ) → [NeZero K] → BanditInstance K → α) :
    {r : α | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
      ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = F K ν}.Nonempty :=
  let ⟨ν, hν⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
  ⟨F 2 ν, 2, inferInstance, ν, ⟨by linarith, by exact_mod_cast hKbar, hν⟩, rfl⟩

private lemma boundedArm_sSup_le {M σ Kbar B : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar)
    (F : (K : ℕ) → [NeZero K] → BanditInstance K → ℝ)
    (hF : ∀ (K : ℕ) [NeZero K] (ν : BanditInstance K),
      ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar → F K ν ≤ B) :
    sSup {r : ℝ | ∃ (K : ℕ) (_ : NeZero K) (ν : BanditInstance K),
      ⟨K, ν⟩ ∈ BoundedArmSubgaussianClass M σ Kbar ∧ r = F K ν} ≤ B := by
  refine csSup_le (boundedArmSet_platform_nonempty hM hσ hKbar F) ?_
  rintro _ ⟨K, _, ν, hp, rfl⟩; exact hF K ν hp

theorem policyWorstCasePlatformLoss_le_of_forall_arms (pol : BanditPolicy)
    {M σ Kbar ρ B : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hρ : 0 ≤ ρ) (T : ℕ)
    (hB : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc 2 ⌊Kbar⌋₊ →
      worstCasePlatformLoss (pol.alg K) M σ ρ T ≤ B) :
    policyWorstCasePlatformLoss pol M σ Kbar ρ T ≤ B :=
  boundedArm_sSup_le hM hσ hKbar _ fun K _ _ ⟨_, hKle, hν⟩ ↦
    (le_worstCasePlatformLoss (pol.alg K) hρ hν T).trans
      (hB K (Finset.mem_Icc.mpr ⟨hν.two_le_arms, Nat.le_floor hKle⟩))
theorem policyWorstCasePlatformLoss_nonneg (pol : BanditPolicy) {M σ Kbar ρ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hρ : 0 ≤ ρ) (T : ℕ) :
    0 ≤ policyWorstCasePlatformLoss pol M σ Kbar ρ T :=
  let ⟨ν, hν⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
  (platformLoss_nonneg (pol.alg 2) ν ρ T).trans
    (le_policyWorstCasePlatformLoss pol hρ ⟨by linarith, by exact_mod_cast hKbar, hν⟩ T)
theorem policyWorstCaseRegret_le_policyWorstCasePlatformLoss (pol : BanditPolicy)
    {M σ Kbar ρ : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hρ : 0 ≤ ρ) (T : ℕ) :
    policyWorstCaseRegret pol M σ Kbar T ≤ policyWorstCasePlatformLoss pol M σ Kbar ρ T :=
  boundedArm_sSup_le hM hσ hKbar _ fun K _ ν hp ↦
    (pseudoRegret_le_platformLoss (pol.alg K) ν ρ T).trans
      (le_policyWorstCasePlatformLoss pol hρ hp T)
theorem policyWorstCaseVariability_rpow_le_policyWorstCasePlatformLoss (pol : BanditPolicy)
    {M σ Kbar ρ : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hρ : 0 ≤ ρ) (T : ℕ) :
    (policyWorstCaseVariability pol M σ Kbar T) ^ ρ ≤
      policyWorstCasePlatformLoss pol M σ Kbar ρ T := by
  rw [policyWorstCaseVariability_def]
  refine sSup_rpow_le
    (boundedArmSet_platform_nonempty hM hσ hKbar fun K _ ν ↦ allocVariability (pol.alg K) ν T)
    ?_ hρ (policyWorstCasePlatformLoss_nonneg pol hM hσ hKbar hρ T) ?_
  · rintro _ ⟨K, _, ν, _, rfl⟩; exact allocVariability_nonneg (pol.alg K) ν T
  · rintro _ ⟨K, _, ν, hp, rfl⟩
    exact (allocVariability_rpow_le_platformLoss (pol.alg K) ν ρ T).trans
      (le_policyWorstCasePlatformLoss pol hρ hp T)
theorem policyWorstCasePlatformLoss_le_add (pol : BanditPolicy) {M σ Kbar ρ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hρ : 0 ≤ ρ) (T : ℕ) :
    policyWorstCasePlatformLoss pol M σ Kbar ρ T ≤
      policyWorstCaseRegret pol M σ Kbar T + (policyWorstCaseVariability pol M σ Kbar T) ^ ρ :=
  boundedArm_sSup_le hM hσ hKbar _ fun _ _ ν hp ↦ add_le_add (le_policyWorstCaseRegret pol hp T)
    (Real.rpow_le_rpow (allocVariability_nonneg _ ν T)
      (le_policyWorstCaseVariability pol hp T) hρ)

/-- The minimax platform-loss scaling `\sqrt{T} \vee (T^{3\rho / (2 + 2\rho)} \wedge T)`. -/
noncomputable def platformLossScale (ρ : ℝ) (T : ℕ) : ℝ :=
  max (√(T : ℝ)) (min ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ))) (T : ℝ))
theorem platformLossScale_def (ρ : ℝ) (T : ℕ) :
    platformLossScale ρ T =
      max (√(T : ℝ)) (min ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ))) (T : ℝ)) := by rfl
theorem platformLossScale_pos (ρ : ℝ) {T : ℕ} (hT : 1 ≤ T) : 0 < platformLossScale ρ T :=
  (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).trans_le (le_max_left _ _)
private lemma rpow_platformExp_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ) ^ (3 * ρ / (2 + 2 * ρ)) ≤ (T : ℝ) := by
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hT)
    (by rw [div_le_one (by linarith)]; linarith : 3 * ρ / (2 + 2 * ρ) ≤ 1)
theorem platformLossScale_eq_sqrt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) {T : ℕ} (hT : 1 ≤ T) :
    platformLossScale ρ T = √(T : ℝ) := by
  have hpow : (T : ℝ) ^ (3 * ρ / (2 + 2 * ρ)) ≤ √(T : ℝ) := by
    rw [Real.sqrt_eq_rpow]; refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hT) ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [platformLossScale_def, max_eq_left ((min_le_left _ _).trans hpow)]
theorem platformLossScale_eq_max_of_le_two {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) {T : ℕ}
    (hT : 1 ≤ T) :
    platformLossScale ρ T = max (√(T : ℝ)) ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ))) := by
  rw [platformLossScale_def, min_eq_left (rpow_platformExp_le hρ0 hρ2 hT)]
theorem platformLossScale_eq_rpow {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 2) {T : ℕ} (hT : 1 ≤ T) :
    platformLossScale ρ T = (T : ℝ) ^ (3 * ρ / (2 + 2 * ρ)) := by
  have hlo : √(T : ℝ) ≤ (T : ℝ) ^ (3 * ρ / (2 + 2 * ρ)) := by
    rw [Real.sqrt_eq_rpow]; refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hT) ?_
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  rw [platformLossScale_eq_max_of_le_two (by linarith) hρ2 hT, max_eq_right hlo]
theorem platformLossScale_eq_self {ρ : ℝ} (hρ : 2 ≤ ρ) {T : ℕ} (hT : 1 ≤ T) :
    platformLossScale ρ T = (T : ℝ) := by
  have hsqrt : √(T : ℝ) ≤ (T : ℝ) := (le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hT))).trans_eq (Real.mul_self_sqrt (by positivity))
  have hpow : (T : ℝ) ≤ (T : ℝ) ^ (3 * ρ / (2 + 2 * ρ)) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hT)
      (by rw [one_le_div (by linarith)]; linarith : 1 ≤ 3 * ρ / (2 + 2 * ρ))
  rw [platformLossScale_def, min_eq_right hpow, max_eq_right hsqrt]

private lemma platformLoss_lower_core {c_mm c_lin C : ℝ} (hc_lin : 0 < c_lin)
    (hC : 0 < C) {ρ R_T S_T L_T : ℝ} (hρ : 0 ≤ ρ) (hS_nn : 0 ≤ S_T) (hRL : R_T ≤ L_T)
    (hSL : S_T ^ ρ ≤ L_T) {T : ℕ} (hT1 : 1 ≤ T) (h_mm : c_mm * √(T : ℝ) ≤ R_T)
    (h_dich : c_lin * (T : ℝ) ≤ R_T ∨ C * (T : ℝ) ^ ((3 : ℝ) / 2) ≤ R_T * S_T) :
    min c_mm (min c_lin (min C 1)) * platformLossScale ρ T ≤ L_T := by
  set c' := min C (1 : ℝ); set c₀ := min c_mm (min c_lin c')
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  rcases le_or_gt ρ (1 / 2) with hρ_lo | hρ_mid_hi
  · rw [platformLossScale_eq_sqrt hρ hρ_lo hT1]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.sqrt_nonneg _)).trans (h_mm.trans hRL)
  · suffices hkey : ∀ (q r : ℝ), 0 < q → 0 ≤ r → q ≤ (T : ℝ) → platformLossScale ρ T = q →
        (T : ℝ) ^ ((3 : ℝ) / 2) = q * r → q ≤ r ^ ρ → c₀ * platformLossScale ρ T ≤ L_T by
      rcases le_or_gt ρ 2 with hρ_hi | hρ_gt
      · refine hkey ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ))) ((T : ℝ) ^ (3 / (2 + 2 * ρ)))
          (Real.rpow_pos_of_pos hT_pos _) (by positivity)
          (rpow_platformExp_le hρ hρ_hi hT1) (platformLossScale_eq_rpow hρ_mid_hi.le hρ_hi hT1)
          (by rw [← Real.rpow_add hT_pos]; congr 1
              have : 2 + 2 * ρ ≠ 0 := by linarith
              field_simp; ring)
          (by rw [← Real.rpow_mul hT_pos.le]; exact le_of_eq (by congr 1; ring))
      · refine hkey (T : ℝ) (√(T : ℝ)) hT_pos (Real.sqrt_nonneg _) le_rfl
          (platformLossScale_eq_self hρ_gt.le hT1)
          (by rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hT_pos,
              Real.rpow_one, Real.sqrt_eq_rpow])
          (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
                (Nat.one_le_cast.mpr hT1) (by linarith : (1 : ℝ) ≤ 1 / 2 * ρ))
    intro q r hq_pos hr_nn hq_T hscale hmul hqr; rw [hscale]
    rcases h_dich with hlin | hprod
    · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        hq_pos.le).trans ((mul_le_mul_of_nonneg_left hq_T hc_lin.le).trans (hlin.trans hRL))
    · rcases le_or_gt (c' * q) R_T with hR_ge | hR_lt
      · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          hq_pos.le).trans (hR_ge.trans hRL)
      · have h1 : c' * (q * r) ≤ c' * (q * S_T) := by
          rw [← hmul]
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
            ((hprod.trans (mul_le_mul_of_nonneg_right hR_lt.le hS_nn)).trans_eq (by ring))
        have hr_le := le_of_mul_le_mul_left
          (le_of_mul_le_mul_left h1 (lt_min hC zero_lt_one)) hq_pos
        exact (mul_le_mul_of_nonneg_right (((min_le_right _ _).trans (min_le_right _ _)).trans
          (min_le_right _ _)) hq_pos.le).trans ((one_mul q).le.trans
            ((hqr.trans (Real.rpow_le_rpow hr_nn hr_le hρ)).trans hSL))

private lemma liminf_ofReal_gt_of_eventually_ge {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf : ∀ᶠ T : ℕ in atTop, c ≤ f T) :
    ENNReal.ofReal (c / 2) < liminf (fun T : ℕ ↦ ENNReal.ofReal (f T)) atTop :=
  ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc)).trans_le
    (le_liminf_of_le (h := hf.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h))

/-- **Platform operations value lower bound for two-armed algorithms** (eventual real form):
there exists `c₆ > 0` independent of `π` and `ρ` such
that every regular `π : BanditAlgorithm 2` incurs `worstCasePlatformLoss` at least
`c₆ * platformLossScale ρ T` eventually. -/
theorem exists_const_eventually_worstCasePlatformLoss_div_scale_ge {M σ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) :
    ∃ c₆ > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π → ∀ {ρ : ℝ}, 0 ≤ ρ →
      ∀ᶠ T : ℕ in atTop, c₆ ≤ worstCasePlatformLoss π M σ ρ T / platformLossScale ρ T := by
  obtain ⟨c_mm, hc_mm, h_mm⟩ := exists_const_sqrt_le_worstCaseRegret hM hσ
  obtain ⟨c_lin, hc_lin, C, hC, T₀, h_dich⟩ :=
    worstCaseRegret_ge_or_worstCaseRegret_mul_worstCaseVariability_ge hM hσ
  refine ⟨min c_mm (min c_lin (min C 1)), lt_min hc_mm (lt_min hc_lin (lt_min hC zero_lt_one)),
    fun π hπ {ρ} hρ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  rw [le_div_iff₀ (platformLossScale_pos ρ hT1)]
  exact platformLoss_lower_core hc_lin hC hρ (worstCaseVariability_nonneg π le_rfl hM hσ T)
    (worstCaseRegret_le_worstCasePlatformLoss π le_rfl hM hσ hρ T)
    (worstCaseVariability_rpow_le_worstCasePlatformLoss π le_rfl hM hσ hρ T)
    hT1 (h_mm π hπ T hT1) (h_dich π hπ T ((le_max_left _ _).trans hT))

/-- **Platform operations value lower bound for two-armed algorithms** (`ℝ≥0∞`-valued `liminf`
form). -/
theorem exists_const_liminf_worstCasePlatformLoss_div_scale_gt {M σ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) :
    ∃ c₆ > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π → ∀ {ρ : ℝ}, 0 ≤ ρ →
      ENNReal.ofReal c₆ < liminf (fun T : ℕ ↦
        ENNReal.ofReal (worstCasePlatformLoss π M σ ρ T / platformLossScale ρ T)) atTop := by
  obtain ⟨c₀, hc₀, h⟩ := exists_const_eventually_worstCasePlatformLoss_div_scale_ge hM hσ
  exact ⟨c₀ / 2, half_pos hc₀,
    fun π hπ {ρ} hρ ↦ liminf_ofReal_gt_of_eventually_ge hc₀ (h π hπ hρ)⟩

/-- **Platform operations value lower bound over
`\mathfrak{P}_{\mathrm{sg}}(M, \sigma, \bar{K})`** (eventual real form): there exists `c₆ > 0`
independent of `pol` and `ρ` such
that every regular policy incurs `policyWorstCasePlatformLoss` at least
`c₆ * platformLossScale ρ T` eventually. -/
theorem exists_const_eventually_policyWorstCasePlatformLoss_div_scale_ge {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) :
    ∃ c₆ > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol → ∀ {ρ : ℝ}, 0 ≤ ρ →
      ∀ᶠ T : ℕ in atTop,
        c₆ ≤ policyWorstCasePlatformLoss pol M σ Kbar ρ T / platformLossScale ρ T := by
  obtain ⟨c_mm, hc_mm, h_mm⟩ := exists_const_sqrt_le_policyWorstCaseRegret hM hσ hKbar
  obtain ⟨c_lin, hc_lin, C, hC, T₀, h_dich⟩ :=
    policyWorstCaseRegret_ge_or_mul_policyWorstCaseVariability_ge hM hσ hKbar
  refine ⟨min c_mm (min c_lin (min C 1)), lt_min hc_mm (lt_min hc_lin (lt_min hC zero_lt_one)),
    fun pol hpol {ρ} hρ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  rw [le_div_iff₀ (platformLossScale_pos ρ hT1)]
  exact platformLoss_lower_core hc_lin hC hρ (policyWorstCaseVariability_nonneg pol hM hσ hKbar T)
    (policyWorstCaseRegret_le_policyWorstCasePlatformLoss pol hM hσ hKbar hρ T)
    (policyWorstCaseVariability_rpow_le_policyWorstCasePlatformLoss pol hM hσ hKbar hρ T)
    hT1 (h_mm pol hpol T hT1) (h_dich pol hpol T ((le_max_left _ _).trans hT))

/-- **Platform operations value lower bound over
`\mathfrak{P}_{\mathrm{sg}}(M, \sigma, \bar{K})`** (`ℝ≥0∞`-valued `liminf` form). -/
theorem exists_const_liminf_policyWorstCasePlatformLoss_div_scale_gt {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) :
    ∃ c₆ > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol → ∀ {ρ : ℝ}, 0 ≤ ρ →
      ENNReal.ofReal c₆ < liminf (fun T : ℕ ↦
        ENNReal.ofReal (policyWorstCasePlatformLoss pol M σ Kbar ρ T / platformLossScale ρ T))
        atTop := by
  obtain ⟨c₀, hc₀, h⟩ :=
    exists_const_eventually_policyWorstCasePlatformLoss_div_scale_ge hM hσ hKbar
  exact ⟨c₀ / 2, half_pos hc₀,
    fun pol hpol {ρ} hρ ↦ liminf_ofReal_gt_of_eventually_ge hc₀ (h pol hpol hρ)⟩

/-- The `UCB-f` exploration exponent `\gamma(\rho) = \max((2\rho - 1)/(2 + 2\rho), 0)`
achieving near-optimal platform loss for `\rho \in [0, 2]`. -/
noncomputable def platformExplorationExp (ρ : ℝ) : ℝ := max ((2 * ρ - 1) / (2 + 2 * ρ)) 0
theorem platformExplorationExp_def (ρ : ℝ) :
    platformExplorationExp ρ = max ((2 * ρ - 1) / (2 + 2 * ρ)) 0 := by rfl
theorem platformExplorationExp_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 2) :
    platformExplorationExp ρ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [platformExplorationExp_def]; refine ⟨le_max_right _ _, max_le ?_ (by norm_num)⟩
  rw [div_le_div_iff₀ (by linarith [hρ.1]) (by norm_num)]; linarith [hρ.2]

/-- **Platform operations near-optimality of tuned `UCB-f` for `\rho \in [0, 2]`**: with `f(t) =
t^{\gamma(\rho)} \log t`, the
worst-case platform loss satisfies matching `\tilde{\Theta}(\sqrt{T} \vee T^{3\rho/(2+2\rho)})`
two-sided polylogarithmic bounds. -/
theorem ucbFPolicy_powLogExploration_platformLoss_bounds {M σ Kbar ρ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hρ : ρ ∈ Set.Icc (0 : ℝ) 2) :
    let pol := ucbFPolicy (powLogExploration (platformExplorationExp ρ))
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      c₁ * max (√(T : ℝ)) ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ))) ≤
        policyWorstCasePlatformLoss pol M σ Kbar ρ T ∧
      policyWorstCasePlatformLoss pol M σ Kbar ρ T ≤
        c₂ * max (√(T : ℝ)) ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ))) * Real.log (T : ℝ) := by
  intro pol; set γ := platformExplorationExp ρ
  obtain ⟨c₁, hc₁, hlb⟩ :=
    exists_const_eventually_policyWorstCasePlatformLoss_div_scale_ge hM hσ hKbar
  obtain ⟨C_R, hCR, C_S, hCS, hRS⟩ :=
    ucbFPolicy_powLogExploration_bounds hM hσ hKbar (platformExplorationExp_mem_Icc hρ)
  refine ⟨c₁, hc₁, C_R + C_S ^ ρ, add_pos hCR (Real.rpow_pos_of_pos hCS ρ), ?_⟩
  filter_upwards [hlb pol (isRegularPolicy_ucbFPolicy _) hρ.1, hRS,
    eventually_ge_atTop (max 3 ⌈Real.exp 1⌉₊)] with T hlbT ⟨hR, hS⟩ hT3
  have hT1 : 1 ≤ T := by have := (le_max_left 3 ⌈Real.exp 1⌉₊).trans hT3; omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hlog1 : 1 ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈Real.exp 1⌉₊).trans hT3))
  set Ms := max (√(T : ℝ)) ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ)))
  refine ⟨?_, ?_⟩
  · have h1 := (le_div_iff₀ (platformLossScale_pos ρ hT1)).mp hlbT
    rwa [platformLossScale_eq_max_of_le_two hρ.1 hρ.2 hT1] at h1
  · have hT_pows : (T : ℝ) ^ ((1 / 2 : ℝ) + γ) ≤ Ms ∧ ((T : ℝ) ^ (1 - γ)) ^ ρ ≤ Ms := by
      rw [← Real.rpow_mul hT_pos.le]; rcases le_or_gt ρ (1 / 2) with hρ_lo | hρ_hi
      · have hγ0 : γ = 0 := (platformExplorationExp_def ρ).trans
          (max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hρ.1])))
        rw [hγ0, add_zero, sub_zero, one_mul, ← Real.sqrt_eq_rpow]
        exact ⟨le_max_left _ _, ((by rw [Real.sqrt_eq_rpow]; exact
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hT1) hρ_lo) :
          (T : ℝ) ^ ρ ≤ √(T : ℝ)).trans (le_max_left _ _)⟩
      · have hγ_eq : γ = (2 * ρ - 1) / (2 + 2 * ρ) := (platformExplorationExp_def ρ).trans
          (max_eq_left (div_nonneg (by linarith) (by linarith [hρ.1])))
        have hden : 2 + 2 * ρ ≠ 0 := by linarith [hρ.1]
        rw [show (1 / 2 : ℝ) + γ = 3 * ρ / (2 + 2 * ρ) by rw [hγ_eq, add_div' _ _ _ hden]; ring,
          show (1 - γ) * ρ = 3 * ρ / (2 + 2 * ρ) by rw [hγ_eq, one_sub_div hden]; ring]
        exact ⟨le_max_right _ _, le_max_right _ _⟩
    have hS_pow : (policyWorstCaseVariability pol M σ Kbar T) ^ ρ ≤
        C_S ^ ρ * Ms * Real.log (T : ℝ) := by
      have h1 := (Real.rpow_le_rpow (policyWorstCaseVariability_nonneg pol hM hσ hKbar T) hS
        hρ.1).trans_eq (Real.mul_rpow hCS.le (Real.rpow_nonneg hT_pos.le _))
      exact (h1.trans (mul_le_mul_of_nonneg_left hT_pows.2
        (Real.rpow_nonneg hCS.le _))).trans (le_mul_of_one_le_right (mul_nonneg
          (Real.rpow_nonneg hCS.le _) ((Real.sqrt_nonneg _).trans (le_max_left _ _))) hlog1)
    have hR' := hR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hT_pows.1 hCR.le) (by linarith))
    exact (policyWorstCasePlatformLoss_le_add pol hM hσ hKbar hρ.1 T).trans
      ((add_le_add hR' hS_pow).trans_eq (by ring))

/-- Asymptotic `=O[atTop]` platform-loss upper bound for tuned `UCB-f` when `\rho \in [0, 2]`. -/
theorem ucbFPolicy_powLogExploration_platformLoss_isBigO {M σ Kbar ρ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hρ : ρ ∈ Set.Icc (0 : ℝ) 2) :
    (fun T : ℕ ↦
      policyWorstCasePlatformLoss (ucbFPolicy (powLogExploration (platformExplorationExp ρ)))
        M σ Kbar ρ T) =O[atTop]
      fun T : ℕ ↦ max (√(T : ℝ)) ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ))) * Real.log (T : ℝ) := by
  obtain ⟨_, _, c₂, _, hev⟩ := ucbFPolicy_powLogExploration_platformLoss_bounds hM hσ hKbar hρ
  refine IsBigO.of_bound c₂ ?_; filter_upwards [hev, eventually_ge_atTop 2] with T ⟨_, hup⟩ hT2
  have hL := policyWorstCasePlatformLoss_nonneg
    (ucbFPolicy (powLogExploration (platformExplorationExp ρ))) hM hσ hKbar hρ.1 T
  have hM0 : 0 ≤ max (√(T : ℝ)) ((T : ℝ) ^ (3 * ρ / (2 + 2 * ρ))) * Real.log (T : ℝ) :=
    mul_nonneg ((Real.sqrt_nonneg _).trans (le_max_left _ _))
      (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL, abs_of_nonneg hM0]
  simpa [mul_assoc] using hup

end Papers.arxiv_2602_07472
