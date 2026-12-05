module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Andam, Hossein Hashemi Doulabi,
   "Operating room planning with pooling downstream beds among specialties: A stochastic
   programming approach", arXiv:2602.15269, https://arxiv.org/abs/2602.15269v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15269.SampleAverage
public import Papers.arxiv_2602_15269.SpecializedAlgorithm

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Statement Discrepancy Counterexamples and Sharp Repairs

Formalization of compiling counterexamples on genuine hospital carriers and sharp repairs for the
two typographical formula discrepancies in Arian Andam and Hossein Hashemi Doulabi, *Operating room
planning with pooling downstream beds among specialties: A stochastic programming approach*
(`arXiv:2602.15269v1`, Sections 4.1 and 4.2), proved under standard Lean axioms.

## Main declarations

- **Section 4.1 unsquared variance formulas (Eqs. (23) and (25), lines 593–594 and 612–613)**:
  `literalUnsquaredVarianceLB`, `literalUnsquaredVarianceUB`,
  `literalUnsquaredVarianceLB_eq_zero`, `literalUnsquaredVarianceUB_eq_zero`,
  `errata_unsquared_saa_variance_counterexample`.
- **Section 4.2 unfloored shared-bed capacity in specialized algorithm (lines 660–669 and 677)**:
  `ORPlanningProblem.literalUnflooredSharedBeds`,
  `ORPlanningProblem.literalUnflooredSurgeBeds`,
  `ORPlanningProblem.literalUnflooredSecondStageSol`,
  `errata_unfloored_specialized_algorithm_counterexample`.

## Source correspondence

- **Section 4.1 (`Operating_room_planning_with_pooling_downstream_beds_among_specialties.tex`,
  lines 593–594 and 612–613, Eqs. (23) and (25))**: `literalUnsquaredVarianceLB`,
  `literalUnsquaredVarianceUB`, `literalUnsquaredVarianceLB_eq_zero`,
  `literalUnsquaredVarianceUB_eq_zero`, `errata_unsquared_saa_variance_counterexample`.
- **Section 4.2 (lines 660–669, 677, and 691)**: `literalUnflooredSharedBeds`,
  `literalUnflooredSurgeBeds`, `literalUnflooredSecondStageSol`,
  `errata_unfloored_specialized_algorithm_counterexample`.

## Formalization Notes

Documents and certifies the two typographical formula discrepancies recorded in
`README.md#formalization-notes`.
-/

public section

open Finset ProbabilityTheory

namespace Papers.arxiv_2602_15269

/-! ### 1. Section 4.1 Equations (23) and (25): Unsquared centered deviations in SAA variances -/

section UnsquaredVariance

/-- Literal transcription of Equation (23) (`\sigma_{LB}^2`, lines 593–594):
`((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ m ∈ range M, (fLB m - saaMeanLB M fLB)` without squaring the
centered deviations. -/
noncomputable def literalUnsquaredVarianceLB (M : ℕ) (fLB : ℕ → ℝ) : ℝ :=
  ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ m ∈ range M, (fLB m - saaMeanLB M fLB)

lemma literalUnsquaredVarianceLB_def (M : ℕ) (fLB : ℕ → ℝ) :
    literalUnsquaredVarianceLB M fLB =
      ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ m ∈ range M, (fLB m - saaMeanLB M fLB) := by rfl

@[simp, grind =] lemma literalUnsquaredVarianceLB_apply (M : ℕ) (fLB : ℕ → ℝ) :
    literalUnsquaredVarianceLB M fLB =
      ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ m ∈ range M, (fLB m - saaMeanLB M fLB) := by rfl

/-- Literal transcription of Equation (25) (`\sigma_{UB}^2`, lines 612–613):
`((P_cnt : ℝ) * ((P_cnt : ℝ) - 1))⁻¹ * ∑ p ∈ range P_cnt, (fUB p - saaMeanUB P_cnt fUB)` without
squaring the centered deviations. -/
noncomputable def literalUnsquaredVarianceUB (P_cnt : ℕ) (fUB : ℕ → ℝ) : ℝ :=
  ((P_cnt : ℝ) * ((P_cnt : ℝ) - 1))⁻¹ * ∑ p ∈ range P_cnt, (fUB p - saaMeanUB P_cnt fUB)

lemma literalUnsquaredVarianceUB_def (P_cnt : ℕ) (fUB : ℕ → ℝ) :
    literalUnsquaredVarianceUB P_cnt fUB =
      ((P_cnt : ℝ) * ((P_cnt : ℝ) - 1))⁻¹ * ∑ p ∈ range P_cnt, (fUB p - saaMeanUB P_cnt fUB) := by
  rfl

@[simp, grind =] lemma literalUnsquaredVarianceUB_apply (P_cnt : ℕ) (fUB : ℕ → ℝ) :
    literalUnsquaredVarianceUB P_cnt fUB =
      ((P_cnt : ℝ) * ((P_cnt : ℝ) - 1))⁻¹ * ∑ p ∈ range P_cnt, (fUB p - saaMeanUB P_cnt fUB) := by
  rfl

/-- For every `M : ℕ` and every sequence `fLB : ℕ → ℝ`, the literal unsquared formula of Eq. (23)
vanishes identically (`literalUnsquaredVarianceLB M fLB = 0`). -/
theorem literalUnsquaredVarianceLB_eq_zero (M : ℕ) (fLB : ℕ → ℝ) :
    literalUnsquaredVarianceLB M fLB = 0 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp [literalUnsquaredVarianceLB_apply]
  · rw [literalUnsquaredVarianceLB_apply, saaMeanLB_def,
      ProbabilityTheory.sum_sub_mcSampleMean_eq_zero (Nat.one_le_iff_ne_zero.mpr hM0), mul_zero]

/-- For every `P_cnt : ℕ` and every sequence `fUB : ℕ → ℝ`, the literal unsquared formula of
Eq. (25) vanishes identically (`literalUnsquaredVarianceUB P_cnt fUB = 0`). -/
theorem literalUnsquaredVarianceUB_eq_zero (P_cnt : ℕ) (fUB : ℕ → ℝ) :
    literalUnsquaredVarianceUB P_cnt fUB = 0 := by
  rcases eq_or_ne P_cnt 0 with rfl | hP0
  · simp [literalUnsquaredVarianceUB_apply]
  · rw [literalUnsquaredVarianceUB_apply, saaMeanUB_def,
      ProbabilityTheory.sum_sub_mcSampleMean_eq_zero (Nat.one_le_iff_ne_zero.mpr hP0), mul_zero]

/-- Counterexample and repair witness for Equations (23) and (25) at `M = P_cnt = 2` with distinct
positive replication objective values `f 0 = 100` and `f 1 = 102`: the literal unsquared formulas
both evaluate to `0`, whereas the repaired squared sample-mean variance estimators
`saaVarianceLB 2 f` and `saaVarianceUB 2 f` both equal `1 > 0`. -/
theorem errata_unsquared_saa_variance_counterexample :
    let f : ℕ → ℝ := fun m ↦ if m = 0 then 100 else 102
    2 ≤ (2 : ℕ) ∧ f 0 ≠ f 1 ∧
      literalUnsquaredVarianceLB 2 f = 0 ∧
      literalUnsquaredVarianceUB 2 f = 0 ∧
      saaVarianceLB 2 f = 1 ∧
      saaVarianceUB 2 f = 1 ∧
      literalUnsquaredVarianceLB 2 f ≠ saaVarianceLB 2 f ∧
      literalUnsquaredVarianceUB 2 f ≠ saaVarianceUB 2 f := by
  intro f
  have hmeanLB : saaMeanLB 2 f = 101 := by
    rw [saaMeanLB_apply, sum_range_succ, sum_range_one]
    norm_num [f]
  have hmeanUB : saaMeanUB 2 f = 101 := by
    rw [saaMeanUB_apply, sum_range_succ, sum_range_one]
    norm_num [f]
  have hvarLB : saaVarianceLB 2 f = 1 := by
    rw [saaVarianceLB_apply, sum_range_succ, sum_range_one, hmeanLB]
    norm_num [f]
  have hvarUB : saaVarianceUB 2 f = 1 := by
    rw [saaVarianceUB_apply, sum_range_succ, sum_range_one, hmeanUB]
    norm_num [f]
  refine ⟨le_rfl, by norm_num [f], literalUnsquaredVarianceLB_eq_zero 2 f,
    literalUnsquaredVarianceUB_eq_zero 2 f, hvarLB, hvarUB, ?_, ?_⟩
  · rw [literalUnsquaredVarianceLB_eq_zero 2 f, hvarLB]; norm_num
  · rw [literalUnsquaredVarianceUB_eq_zero 2 f, hvarUB]; norm_num

end UnsquaredVariance

/-! ### 2. Section 4.2 (lines 660–669): Unfloored shared-bed capacity in specialized algorithm -/

section UnflooredSpecializedAlgo

namespace ORPlanningProblem

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Literal transcription of the Section 4.2 shared-bed display formula (lines 660–669) using the
unfloored product `P.sharedFrac h * (P.totalBeds h : ℝ)` in place of `P.sharedPoolBudget h`. -/
noncomputable def literalUnflooredSharedBeds {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) : ℝ :=
  Optimization.greedyPool (fun s' ↦ P.netBedShortage d1 ξ s' h d)
    (P.sharedFrac h * (P.totalBeds h : ℝ)) (σ h d) s

lemma literalUnflooredSharedBeds_def {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.literalUnflooredSharedBeds d1 ξ σ s h d =
      Optimization.greedyPool (fun s' ↦ P.netBedShortage d1 ξ s' h d)
        (P.sharedFrac h * (P.totalBeds h : ℝ)) (σ h d) s := by rfl

@[simp, grind =] lemma literalUnflooredSharedBeds_apply {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.literalUnflooredSharedBeds d1 ξ σ s h d =
      Optimization.greedyPool (fun s' ↦ P.netBedShortage d1 ξ s' h d)
        (P.sharedFrac h * (P.totalBeds h : ℝ)) (σ h d) s := by rfl

/-- Residual surge capacity induced by `literalUnflooredSharedBeds` via Section 4.2 line 684. -/
noncomputable def literalUnflooredSurgeBeds {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) : ℝ :=
  Optimization.greedySurge (fun s' ↦ P.netBedShortage d1 ξ s' h d)
    (P.sharedFrac h * (P.totalBeds h : ℝ)) (σ h d) s

lemma literalUnflooredSurgeBeds_def {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.literalUnflooredSurgeBeds d1 ξ σ s h d =
      Optimization.greedySurge (fun s' ↦ P.netBedShortage d1 ξ s' h d)
        (P.sharedFrac h * (P.totalBeds h : ℝ)) (σ h d) s := by rfl

@[simp, grind =] lemma literalUnflooredSurgeBeds_apply {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.literalUnflooredSurgeBeds d1 ξ σ s h d =
      Optimization.greedySurge (fun s' ↦ P.netBedShortage d1 ξ s' h d)
        (P.sharedFrac h * (P.totalBeds h : ℝ)) (σ h d) s := by rfl

/-- Second-stage candidate solution produced by the literal unfloored Section 4.2 formula. -/
noncomputable def literalUnflooredSecondStageSol {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) : SecondStageDecision 𝒮 𝒟 ℛ H :=
  { overtime := P.specializedOvertime d1 ξ
    sharedBeds := fun s h d ↦ P.literalUnflooredSharedBeds d1 ξ σ s h d
    surgeBeds := fun s h d ↦ P.literalUnflooredSurgeBeds d1 ξ σ s h d }

lemma literalUnflooredSecondStageSol_def {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) :
    P.literalUnflooredSecondStageSol d1 ξ σ =
      { overtime := P.specializedOvertime d1 ξ
        sharedBeds := fun s h d ↦ P.literalUnflooredSharedBeds d1 ξ σ s h d
        surgeBeds := fun s h d ↦ P.literalUnflooredSurgeBeds d1 ξ σ s h d } := by rfl

@[simp, grind =] lemma literalUnflooredSecondStageSol_sharedBeds {n : ℕ}
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (P.literalUnflooredSecondStageSol d1 ξ σ).sharedBeds s h d =
      P.literalUnflooredSharedBeds d1 ξ σ s h d := by rfl

@[simp, grind =] lemma literalUnflooredSecondStageSol_surgeBeds {n : ℕ}
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (P.literalUnflooredSecondStageSol d1 ξ σ).surgeBeds s h d =
      P.literalUnflooredSurgeBeds d1 ξ σ s h d := by rfl

end ORPlanningProblem

export ORPlanningProblem (literalUnflooredSharedBeds literalUnflooredSharedBeds_def
  literalUnflooredSharedBeds_apply literalUnflooredSurgeBeds literalUnflooredSurgeBeds_def
  literalUnflooredSurgeBeds_apply literalUnflooredSecondStageSol literalUnflooredSecondStageSol_def
  literalUnflooredSecondStageSol_sharedBeds literalUnflooredSecondStageSol_surgeBeds)

private noncomputable def errataHospital : ORPlanningProblem (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 :=
  { mandatory := {0, 1}
    allowedDays := fun _ ↦ {0}
    allowedRooms := fun i ↦ {i}
    totalBeds := ![35, 65]
    sharedFrac := ![1 / 2, 1 / 2]
    dailyWaitCost := ![1000, 1000]
    earliestDay := ![0, 0]
    dayIndex := fun _ ↦ 0
    specialtyOf := fun i ↦ i
    postponeCost := ![15000, 15000]
    orOpenCost := 4437
    minRooms := ![1, 1]
    maxRooms := ![1, 1]
    surgeBedCost := ![109.58, 62.94]
    overtimeCost := 12.37
    regularTime := 480
    maxOvertime := 180 }

private def errataD1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 :=
  { x := fun i r _ ↦ if i = r then 1 else 0
    xPostpone := fun _ ↦ 0
    y := fun _ _ ↦ 1
    z := fun s r _ ↦ if s = r then 1 else 0
    u := ![![9, 16], ![9, 17]] }

private def errataScenario : Scenario (Fin 2) (Fin 2) (Fin 1) 2 :=
  { surgeryDur := ![150, 135]
    los := ![![2, 3], ![2, 3]]
    existingBeds := fun _ h _ ↦ if h = 0 then 18 else 0 }

private def errataOrder : Fin 2 → Fin 1 → Fin 2 ≃ Fin 2 := fun _ _ ↦ Equiv.refl (Fin 2)

/-- Genuine-carrier hospital counterexample for the unfloored Section 4.2 formula using the
paper's exact benchmark capacities (`M_1 = 35` ICU beds, `M_2 = 65` ward beds, Midlevel-Sharing
`\alpha_h^{shared} = 1 / 2`, OR regular time `480`, max overtime `180`, and Section 5.1 / Appendix 1
costs):
1. `(errataHospital, errataD1, errataScenario)` satisfies canonical first-stage feasibility,
   `WorstCaseDurationCut`, and nonnegative scenario integrality, with ICU net shortages `(10, 10)`.
2. Evaluating the literal unfloored Section 4.2 formula (`\alpha_1^{shared} M_1 = 17.5`) assigns
   `q = (10, 7.5)` and `v = (0, 2.5)` in ICU (`h = 0`), violating both Constraint (15)
   (`17.5 ≤ ⌊17.5⌋ = 17` is false, hence `¬ IsSecondStageFeasible`) and the Section 4.2 line 691
   integrality claim (`7.5 ∉ ℤ`, `2.5 ∉ ℤ`).
3. Evaluating the repaired floored algorithm `specializedSecondStageSol` (`⌊17.5⌋ = 17`) yields a
   feasible, globally optimal, integral second-stage solution achieving `recourseValue`. -/
theorem errata_unfloored_specialized_algorithm_counterexample :
    ∃ (P : ORPlanningProblem (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2)
      (d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2)
      (ξ : Scenario (Fin 2) (Fin 2) (Fin 1) 2)
      (σ : Fin 2 → Fin 1 → Fin 2 ≃ Fin 2),
      ξ.IsNonnegIntegralScenario ∧
      P.IsFirstStageFeasible d1 ∧
      P.IsCanonicalFirstStage d1 ∧
      (∀ r d, P.orDuration d1 ξ r d ≤ P.regularTime + P.maxOvertime) ∧
      (¬ P.IsSecondStageFeasible d1 ξ (P.literalUnflooredSecondStageSol d1 ξ σ)) ∧
      (¬ ∃ z : ℤ, (P.literalUnflooredSecondStageSol d1 ξ σ).sharedBeds 1 0 0 = z) ∧
      (¬ ∃ z : ℤ, (P.literalUnflooredSecondStageSol d1 ξ σ).surgeBeds 1 0 0 = z) ∧
      P.IsSecondStageFeasible d1 ξ (P.specializedSecondStageSol d1 ξ σ) ∧
      P.recourseValue d1 ξ = P.secondStageObj (P.specializedSecondStageSol d1 ξ σ) ∧
      ∀ s h d,
        (∃ k : ℕ, (P.specializedSecondStageSol d1 ξ σ).sharedBeds s h d = k) ∧
        (∃ k : ℕ, (P.specializedSecondStageSol d1 ξ σ).surgeBeds s h d = k) := by
  have hscen : errataScenario.IsNonnegIntegralScenario := by
    rw [isNonnegIntegralScenario_iff]
    intro s h d
    by_cases hh : h = 0
    · exact ⟨18, by simp [errataScenario, hh]⟩
    · exact ⟨0, by simp [errataScenario, hh]⟩
  have hceil : ∀ h : Fin 2,
      ⌈(1 - errataHospital.sharedFrac h) * (errataHospital.totalBeds h : ℝ)⌉ =
        if h = 0 then 18 else 33 := fun h ↦ by
    fin_cases h <;> rw [Int.ceil_eq_iff] <;> simp [errataHospital] <;> norm_num
  have hf1 : errataHospital.IsFirstStageFeasible errataD1 := by
    rw [isFirstStageFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _; fin_cases i <;> (simp only [errataHospital, errataD1]; decide)
    · intro i hi; exfalso
      have hmem : i ∈ errataHospital.mandatory := by fin_cases i <;> decide
      exact (mem_optional_iff errataHospital i).mp hi hmem
    · intro r d; fin_cases r <;> fin_cases d <;> simp [errataD1]
    · intro i r hr d hd; fin_cases i <;> fin_cases r <;> fin_cases d <;>
        simp [errataHospital, errataD1] at hr hd ⊢
    · intro s; fin_cases s <;> (simp only [errataHospital, errataD1]; decide)
    · intro h; rw [hceil h]; fin_cases h <;> simp [errataD1] <;> norm_num
    · intro i r _ _; fin_cases i <;> fin_cases r <;> simp [errataD1]
    · intro i _; simp [errataD1]
    · intro r d; simp [errataD1]
    · intro s r _; fin_cases s <;> fin_cases r <;> simp [errataD1]
  have hcan : errataHospital.IsCanonicalFirstStage errataD1 := by
    rw [isCanonicalFirstStage_iff]
    refine ⟨fun i r d hnot ↦ ?_, fun _ _ ↦ rfl⟩
    fin_cases i <;> fin_cases r <;> fin_cases d <;>
      simp [errataHospital, errataD1] at hnot ⊢
  have hor : ∀ r d, errataHospital.orDuration errataD1 errataScenario r d ≤
      errataHospital.regularTime + errataHospital.maxOvertime := fun r d ↦ by
    fin_cases r <;> fin_cases d <;>
      simp [orDuration_apply, errataHospital, errataD1, errataScenario] <;> norm_num
  have hspec : ∀ s : Fin 2, errataHospital.specialtySurgeries s = {s} := fun s ↦ by
    ext i; fin_cases s <;> fin_cases i <;> simp [errataHospital]
  have hshort : (fun s : Fin 2 ↦ errataHospital.netBedShortage errataD1 errataScenario s 0 0) =
      ![10, 10] := by
    ext s
    rw [netBedShortage_apply, patientDemand_apply, newPatientDemand_apply, hspec s]
    fin_cases s <;>
      simp [Finset.filter_singleton, isOccupying_iff, cumLos_def, errataHospital, errataD1,
        errataScenario] <;>
      norm_num
  have hq0_raw : Optimization.greedyPool ![10, 10] ((1 / 2 : ℝ) * (35 : ℕ))
      (Equiv.refl (Fin 2)) 0 = 10 := by
    have h := Optimization.greedyPool_apply_eq_ite ![10, 10] ((1 / 2 : ℝ) * (35 : ℕ))
      (Equiv.refl (Fin 2)) 0
    simp only [Equiv.refl_apply, Optimization.excessDemand_apply] at h
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j < 0) = ∅ := by decide
    rw [hfilt, Finset.sum_empty] at h
    rw [h]; norm_num
  have hq1_raw : Optimization.greedyPool ![10, 10] ((1 / 2 : ℝ) * (35 : ℕ))
      (Equiv.refl (Fin 2)) 1 = 7.5 := by
    have h := Optimization.greedyPool_apply_eq_ite ![10, 10] ((1 / 2 : ℝ) * (35 : ℕ))
      (Equiv.refl (Fin 2)) 1
    simp only [Equiv.refl_apply, Optimization.excessDemand_apply] at h
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, hq0_raw] at h
    rw [h]; norm_num
  have hv1_raw : Optimization.greedySurge ![10, 10] ((1 / 2 : ℝ) * (35 : ℕ))
      (Equiv.refl (Fin 2)) 1 = 2.5 := by
    rw [Optimization.greedySurge_apply, hq1_raw]; norm_num
  have hq1_noint : ¬ ∃ z : ℤ,
      Optimization.greedyPool ![10, 10] ((1 / 2 : ℝ) * (35 : ℕ)) (Equiv.refl (Fin 2)) 1 = z := by
    rw [hq1_raw]
    rintro ⟨z, hz⟩
    have h1 : (7 : ℤ) < z := by exact_mod_cast (by linarith : (7 : ℝ) < z)
    have h2 : z < (8 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < 8)
    omega
  have hv1_noint : ¬ ∃ z : ℤ,
      Optimization.greedySurge ![10, 10] ((1 / 2 : ℝ) * (35 : ℕ))
        (Equiv.refl (Fin 2)) 1 = z := by
    rw [hv1_raw]
    rintro ⟨z, hz⟩
    have h1 : (2 : ℤ) < z := by exact_mod_cast (by linarith : (2 : ℝ) < z)
    have h2 : z < (3 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < 3)
    omega
  have hQraw : errataHospital.sharedFrac 0 * (errataHospital.totalBeds 0 : ℝ) =
      (1 / 2 : ℝ) * (35 : ℕ) := by simp [errataHospital]
  have hfloor0 : ⌊errataHospital.sharedFrac 0 * (errataHospital.totalBeds 0 : ℝ)⌋ = 17 := by
    rw [Int.floor_eq_iff]; simp [errataHospital]; norm_num
  have hraw_q0 :
      (errataHospital.literalUnflooredSecondStageSol errataD1 errataScenario
        errataOrder).sharedBeds 0 0 0 = 10 := by
    simp only [literalUnflooredSecondStageSol_sharedBeds, literalUnflooredSharedBeds_apply,
      errataOrder, hshort, hQraw]
    exact hq0_raw
  have hraw_q1 :
      (errataHospital.literalUnflooredSecondStageSol errataD1 errataScenario
        errataOrder).sharedBeds 1 0 0 = 7.5 := by
    simp only [literalUnflooredSecondStageSol_sharedBeds, literalUnflooredSharedBeds_apply,
      errataOrder, hshort, hQraw]
    exact hq1_raw
  have hraw_noint_q : ¬ ∃ z : ℤ,
      (errataHospital.literalUnflooredSecondStageSol errataD1 errataScenario
        errataOrder).sharedBeds 1 0 0 = z := by
    simpa only [literalUnflooredSecondStageSol_sharedBeds, literalUnflooredSharedBeds_apply,
      errataOrder, hshort, hQraw] using hq1_noint
  have hraw_noint_v : ¬ ∃ z : ℤ,
      (errataHospital.literalUnflooredSecondStageSol errataD1 errataScenario
        errataOrder).surgeBeds 1 0 0 = z := by
    simpa only [literalUnflooredSecondStageSol_surgeBeds, literalUnflooredSurgeBeds_apply,
      errataOrder, hshort, hQraw] using hv1_noint
  have hinfeas : ¬ errataHospital.IsSecondStageFeasible errataD1 errataScenario
      (errataHospital.literalUnflooredSecondStageSol errataD1 errataScenario errataOrder) := by
    intro hfeas
    have h15 := ((isSecondStageFeasible_iff _ _ _ _).mp hfeas).2.1 0 0
    rw [Fin.sum_univ_two, hraw_q0, hraw_q1, hfloor0] at h15
    norm_num at h15
  have hbed : ∀ h, 0 ≤ errataHospital.surgeBedCost h := fun h ↦ by
    fin_cases h <;> norm_num [errataHospital]
  have hshared : ∀ h, 0 ≤ errataHospital.sharedFrac h := fun h ↦ by
    fin_cases h <;> norm_num [errataHospital]
  have hot : 0 ≤ errataHospital.overtimeCost := by norm_num [errataHospital]
  have hotMax : 0 ≤ errataHospital.maxOvertime := by norm_num [errataHospital]
  refine ⟨errataHospital, errataD1, errataScenario, errataOrder, hscen, hf1, hcan, hor, hinfeas,
    hraw_noint_q, hraw_noint_v,
    errataHospital.isSecondStageFeasible_specializedSecondStageSol errataOrder hotMax hshared hor,
    errataHospital.recourseValue_eq_specializedSecondStageSol errataOrder hbed hot hotMax hshared
      hor, fun s h d ↦ ⟨?_, ?_⟩⟩
  · rw [specializedSecondStageSol_sharedBeds]
    exact errataHospital.specializedSharedBeds_exists_natCast errataD1 hscen.isIntegralScenario
      errataOrder s h hshared d
  · rw [specializedSecondStageSol_surgeBeds]
    exact errataHospital.specializedSurgeBeds_exists_natCast errataD1 hscen.isIntegralScenario
      errataOrder s h hshared d

end UnflooredSpecializedAlgo

end Papers.arxiv_2602_15269
