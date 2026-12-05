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

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Probability.MonteCarlo.SampleAverageConvergence
public import Papers.arxiv_2602_15269.SpecializedAlgorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Average Approximation, Estimators, and Expected Value Problem

Formalization of the Sample Average Approximation (SAA) framework (Section 4.1, Equations
(20)–(26)), empirical lower/upper bound estimators, relative standard deviation (Section 5.3),
asymptotic SAA convergence (Kleywegt et al. 2002), and the Expected Value Problem (EVP) and
Value of Stochastic Solution (VSS, Section 5.4) for Arian Andam and Hossein Hashemi Doulabi,
*Operating room planning with pooling downstream beds among specialties: A stochastic programming
approach* (`arXiv:2602.15269v1`), proved under standard Lean axioms.

## Main declarations

- **Second-stage-feasible first-stage domains (Eqs. (1)–(21) & Section 5.4)**:
  `ORPlanningProblem.saaFeasibleFirstStageFinset`,
  `ORPlanningProblem.trueFeasibleFirstStageFinset`,
  `ORPlanningProblem.evpFeasibleFirstStageFinset`,
  `ORPlanningProblem.cutFeasibleFirstStageFinset_subset_saaFeasibleFirstStageFinset`,
  `ORPlanningProblem.cutFeasibleFirstStageFinset_subset_trueFeasibleFirstStageFinset`,
  `ORPlanningProblem.cutFeasibleFirstStageFinset_subset_evpFeasibleFirstStageFinset`.
- **SAA formulation (Section 4.1, Eq. (21))**: `ORPlanningProblem.saaTotalCost`,
  `ORPlanningProblem.saaTotalCost_eq_firstStage_add_avg_recourse`,
  `ORPlanningProblem.saaTotalCost_nonneg`, `ORPlanningProblem.saaOptimalValOn`,
  `ORPlanningProblem.saaOptimalVal`, `ORPlanningProblem.saaOptimalVal_nonneg`.
- **SAA bound estimators (Section 4.1, Eqs. (22)–(26) & Section 5.3)**: `saaMeanLB`,
  `saaVarianceLB`, `saaVarianceLB_nonneg`, `saaMeanUB`, `saaVarianceUB`, `saaVarianceUB_nonneg`,
  `saaBestUB`, `saaBestUB_le`, `saaGap`, `saaGap_nonneg`, `saaRSD`, `saaRSD_nonneg`.
- **EVP and VSS (Section 5.4)**: `meanScenario`, `ORPlanningProblem.eevCost`,
  `ORPlanningProblem.trueOptimalValOn`, `ORPlanningProblem.trueOptimalVal`,
  `ORPlanningProblem.trueOptimalVal_nonneg`, `ORPlanningProblem.evpOptimalVal`,
  `ORPlanningProblem.evpOptimalVal_nonneg`, `ORPlanningProblem.orVSS`,
  `ORPlanningProblem.orVSSPercent`, `ORPlanningProblem.trueOptimalVal_le_eevCost`,
  `ORPlanningProblem.orVSS_nonneg`, `ORPlanningProblem.orVSSPercent_nonneg`.
- **Unbiasedness, bias, and SAA convergence (Section 4.1)**:
  `ORPlanningProblem.expectedTotalCost_eq_integral_totalScenarioCost`,
  `ORPlanningProblem.integrable_saaOptimalVal`, `ORPlanningProblem.integral_saaMeanLB_eq`,
  `ORPlanningProblem.integral_saaVarianceLB_eq`,
  `ORPlanningProblem.integral_saaOptimalVal_le_trueOptimalVal`,
  `ORPlanningProblem.eventually_saaFeasibleFirstStageFinset_eq_true_ae_infinitePi`,
  `ORPlanningProblem.tendsto_saaOptimalVal_ae_infinitePi`,
  `ORPlanningProblem.eventually_saaOptimalArgmin_subset_ae_infinitePi`,
  `ORPlanningProblem.tendsto_measureReal_saaOptimalVal_sub_gt_zero`.

## Source correspondence

- **Section 4.1 (`Operating_room_planning_with_pooling_downstream_beds_among_specialties.tex`,
  lines 532–644)**: Eq. (21) (`saaFeasibleFirstStageFinset`, `saaTotalCost`,
  `saaTotalCost_eq_firstStage_add_avg_recourse`, `saaOptimalVal`), Kleywegt et al. (2002)
  convergence (`tendsto_saaOptimalVal_ae_infinitePi`,
  `eventually_saaOptimalArgmin_subset_ae_infinitePi`,
  `tendsto_measureReal_saaOptimalVal_sub_gt_zero`), Eqs. (22)–(26) (`saaMeanLB`, `saaVarianceLB`,
  `saaMeanUB`, `saaVarianceUB`, `saaBestUB`, `saaGap`), worst-case cut inclusion
  (`cutFeasibleFirstStageFinset_subset_saaFeasibleFirstStageFinset`), and
  `integral_saaMeanLB_eq`, `integral_saaVarianceLB_eq`, `integral_saaOptimalVal_le_trueOptimalVal`.
- **Section 5.3 (line 835)**: `saaRSD`, `saaRSD_nonneg`.
- **Section 5.4 (line 878)**: `meanScenario`, `evpFeasibleFirstStageFinset`,
  `trueFeasibleFirstStageFinset`, `trueOptimalVal`, `evpOptimalVal`, `eevCost`, `orVSS`,
  `orVSSPercent`, `trueOptimalVal_le_eevCost`, `orVSS_nonneg`, `orVSSPercent_nonneg`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2602_15269/Errata.lean`: Equations (23)
and (25) (lines 593–594 and 612–613) omit the exponent `2` on the centered deviations
`(f_N^m - \overline{LB})` and `(f_p(x_N^m) - \overline{UB})`, causing the literal sums to
vanish identically. Here `saaVarianceLB` and `saaVarianceUB` formalize the squared estimators via
`ProbabilityTheory.mcSampleMeanVariance`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2602_15269

/-! ### Feasible first-stage domains with second-stage recourse and SAA formulation -/

section SAAProblem

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
  (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

namespace ORPlanningProblem

/-- Canonical feasible first-stage decisions admitting feasible second-stage recourse (14)–(19)
for every scenario `ξSamp n` in sample `ξSamp` (Model (21)). -/
noncomputable def saaFeasibleFirstStageFinset {ι : Type*} (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) :
    Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :=
  let _ := Classical.propDecidable
  P.feasibleFirstStageFinset.filter fun d1 ↦ ∀ n : ι, ∃ d2, P.IsSecondStageFeasible d1 (ξSamp n) d2

lemma saaFeasibleFirstStageFinset_def {ι : Type*} (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) :
    P.saaFeasibleFirstStageFinset ξSamp =
      let _ := Classical.propDecidable
      P.feasibleFirstStageFinset.filter fun d1 ↦
        ∀ n : ι, ∃ d2, P.IsSecondStageFeasible d1 (ξSamp n) d2 := by rfl

@[simp, grind =] theorem mem_saaFeasibleFirstStageFinset_iff {ι : Type*}
    (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    d1 ∈ P.saaFeasibleFirstStageFinset ξSamp ↔
      d1 ∈ P.feasibleFirstStageFinset ∧ ∀ n : ι, ∃ d2, P.IsSecondStageFeasible d1 (ξSamp n) d2 := by
  classical
  rw [saaFeasibleFirstStageFinset_def, Finset.mem_filter]

/-- Every member of `P.saaFeasibleFirstStageFinset ξSamp` belongs to `P.feasibleFirstStageFinset`.
-/
theorem mem_feasibleFirstStageFinset_of_mem_saa {ι : Type*} {ξSamp : ι → Scenario ℐ 𝒮 𝒟 H}
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} (hd1 : d1 ∈ P.saaFeasibleFirstStageFinset ξSamp) :
    d1 ∈ P.feasibleFirstStageFinset :=
  ((P.mem_saaFeasibleFirstStageFinset_iff ξSamp d1).mp hd1).1

/-- Under nonnegative `maxOvertime` and `sharedFrac`, every decision satisfying the Section 4.1
worst-case OR duration cut is SAA-feasible for any sample bounded by `tMax`. -/
theorem cutFeasibleFirstStageFinset_subset_saaFeasibleFirstStageFinset {ι : Type*} {tMax : ℐ → ℝ}
    {ξSamp : ι → Scenario ℐ 𝒮 𝒟 H} (hotMax : 0 ≤ P.maxOvertime)
    (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hdur : ∀ n : ι, ∀ i : ℐ, (ξSamp n).surgeryDur i ≤ tMax i) :
    P.cutFeasibleFirstStageFinset tMax ⊆ P.saaFeasibleFirstStageFinset ξSamp := by
  intro d1 hd1
  rw [mem_cutFeasibleFirstStageFinset_iff] at hd1
  rw [mem_saaFeasibleFirstStageFinset_iff]
  refine ⟨(mem_feasibleFirstStageFinset_iff P d1).mpr ⟨hd1.1, hd1.2.1⟩, fun n ↦ ?_⟩
  exact P.isSecondStageFeasible_of_worstCaseDurationCut hotMax hshared hd1.2.2 (hdur n)

/-- Canonical feasible first-stage decisions admitting `μ`-almost everywhere feasible second-stage
recourse (14)–(19) under scenario random variable `ξRV`. -/
noncomputable def trueFeasibleFirstStageFinset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :=
  let _ := Classical.propDecidable
  P.feasibleFirstStageFinset.filter fun d1 ↦ ∀ᵐ ω ∂μ, ∃ d2, P.IsSecondStageFeasible d1 (ξRV ω) d2

lemma trueFeasibleFirstStageFinset_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) :
    P.trueFeasibleFirstStageFinset μ ξRV =
      let _ := Classical.propDecidable
      P.feasibleFirstStageFinset.filter fun d1 ↦
        ∀ᵐ ω ∂μ, ∃ d2, P.IsSecondStageFeasible d1 (ξRV ω) d2 := by rfl

@[simp, grind =] theorem mem_trueFeasibleFirstStageFinset_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV ↔
      d1 ∈ P.feasibleFirstStageFinset ∧
        ∀ᵐ ω ∂μ, ∃ d2, P.IsSecondStageFeasible d1 (ξRV ω) d2 := by
  classical
  rw [trueFeasibleFirstStageFinset_def, Finset.mem_filter]

/-- Every member of `P.trueFeasibleFirstStageFinset μ ξRV` belongs to `P.feasibleFirstStageFinset`.
-/
theorem mem_feasibleFirstStageFinset_of_mem_true {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξRV : Ω → Scenario ℐ 𝒮 𝒟 H} {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    (hd1 : d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV) :
    d1 ∈ P.feasibleFirstStageFinset :=
  ((P.mem_trueFeasibleFirstStageFinset_iff μ ξRV d1).mp hd1).1

/-- Under nonnegative `maxOvertime` and `sharedFrac`, every decision satisfying the Section 4.1
worst-case OR duration cut has a.e. feasible second-stage recourse when `ξRV` has `surgeryDur`
bounded `μ`-a.e. by `tMax`. -/
theorem cutFeasibleFirstStageFinset_subset_trueFeasibleFirstStageFinset {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {ξRV : Ω → Scenario ℐ 𝒮 𝒟 H} {tMax : ℐ → ℝ}
    (hotMax : 0 ≤ P.maxOvertime) (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hdur : ∀ᵐ ω ∂μ, ∀ i : ℐ, (ξRV ω).surgeryDur i ≤ tMax i) :
    P.cutFeasibleFirstStageFinset tMax ⊆ P.trueFeasibleFirstStageFinset μ ξRV := by
  intro d1 hd1
  rw [mem_cutFeasibleFirstStageFinset_iff] at hd1
  rw [mem_trueFeasibleFirstStageFinset_iff]
  refine ⟨(mem_feasibleFirstStageFinset_iff P d1).mpr ⟨hd1.1, hd1.2.1⟩, ?_⟩
  filter_upwards [hdur] with ω hω
  exact P.isSecondStageFeasible_of_worstCaseDurationCut hotMax hshared hd1.2.2 hω

/-- Canonical feasible first-stage decisions admitting feasible second-stage recourse (14)–(19)
at deterministic scenario `ξMean` (for the Expected Value Problem). -/
noncomputable def evpFeasibleFirstStageFinset (ξMean : Scenario ℐ 𝒮 𝒟 H) :
    Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :=
  let _ := Classical.propDecidable
  P.feasibleFirstStageFinset.filter fun d1 ↦ ∃ d2, P.IsSecondStageFeasible d1 ξMean d2

lemma evpFeasibleFirstStageFinset_def (ξMean : Scenario ℐ 𝒮 𝒟 H) :
    P.evpFeasibleFirstStageFinset ξMean =
      let _ := Classical.propDecidable
      P.feasibleFirstStageFinset.filter fun d1 ↦ ∃ d2, P.IsSecondStageFeasible d1 ξMean d2 := by
  rfl

@[simp, grind =] theorem mem_evpFeasibleFirstStageFinset_iff (ξMean : Scenario ℐ 𝒮 𝒟 H)
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    d1 ∈ P.evpFeasibleFirstStageFinset ξMean ↔
      d1 ∈ P.feasibleFirstStageFinset ∧ ∃ d2, P.IsSecondStageFeasible d1 ξMean d2 := by
  classical
  rw [evpFeasibleFirstStageFinset_def, Finset.mem_filter]

/-- Every member of `P.evpFeasibleFirstStageFinset ξMean` belongs to `P.feasibleFirstStageFinset`.
-/
theorem mem_feasibleFirstStageFinset_of_mem_evp {ξMean : Scenario ℐ 𝒮 𝒟 H}
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} (hd1 : d1 ∈ P.evpFeasibleFirstStageFinset ξMean) :
    d1 ∈ P.feasibleFirstStageFinset :=
  ((P.mem_evpFeasibleFirstStageFinset_iff ξMean d1).mp hd1).1

/-- Under nonnegative `maxOvertime` and `sharedFrac`, every decision satisfying
`WorstCaseDurationCut tMax` is EVP-feasible for any `ξMean` bounded by `tMax`. -/
theorem cutFeasibleFirstStageFinset_subset_evpFeasibleFirstStageFinset {tMax : ℐ → ℝ}
    {ξMean : Scenario ℐ 𝒮 𝒟 H} (hotMax : 0 ≤ P.maxOvertime) (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hdur : ∀ i : ℐ, ξMean.surgeryDur i ≤ tMax i) :
    P.cutFeasibleFirstStageFinset tMax ⊆ P.evpFeasibleFirstStageFinset ξMean := by
  intro d1 hd1
  rw [mem_cutFeasibleFirstStageFinset_iff] at hd1
  rw [mem_evpFeasibleFirstStageFinset_iff]
  exact ⟨(mem_feasibleFirstStageFinset_iff P d1).mpr ⟨hd1.1, hd1.2.1⟩,
    P.isSecondStageFeasible_of_worstCaseDurationCut hotMax hshared hd1.2.2 hdur⟩

/-- Empirical SAA total cost (Eq. (21)) for `d1` across finite scenario sample `ξSamp`. -/
noncomputable def saaTotalCost {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H)
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : ℝ :=
  ProbabilityTheory.saaIndexedObjective P.totalScenarioCost ξSamp d1

lemma saaTotalCost_def {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H)
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.saaTotalCost ξSamp d1 =
      ProbabilityTheory.saaIndexedObjective P.totalScenarioCost ξSamp d1 := by rfl

@[simp, grind =] lemma saaTotalCost_apply {ι : Type*} [Fintype ι]
    (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.saaTotalCost ξSamp d1 =
      (Fintype.card ι : ℝ)⁻¹ * ∑ n : ι, P.totalScenarioCost d1 (ξSamp n) := by
  rw [saaTotalCost_def, ProbabilityTheory.saaIndexedObjective_apply]

/-- Decomposition of `saaTotalCost` into first-stage cost plus average recourse (Eq. (21)). -/
theorem saaTotalCost_eq_firstStage_add_avg_recourse {ι : Type*} [Fintype ι] [Nonempty ι]
    (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.saaTotalCost ξSamp d1 =
      P.firstStageCost d1 + (Fintype.card ι : ℝ)⁻¹ * ∑ n : ι, P.recourseValue d1 (ξSamp n) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [saaTotalCost_apply]
  simp only [totalScenarioCost_apply, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

omit [Fintype 𝒮] in
private lemma firstStageCost_nonneg (hwait : ∀ i, ∀ d ∈ P.allowedDays i, 0 ≤ P.waitingCost i d)
    (hpost : ∀ i, 0 ≤ P.postponeCost i) (horOpen : 0 ≤ P.orOpenCost)
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : 0 ≤ P.firstStageCost d1 := by
  rw [firstStageCost_apply]
  exact add_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun d hd ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hwait i d hd) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpost i) (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg horOpen (Nat.cast_nonneg _))

/-- Under nonnegative cost parameters and sample-wise second-stage feasibility, `saaTotalCost` is
nonnegative. -/
theorem saaTotalCost_nonneg {ι : Type*} [Fintype ι] {ξSamp : ι → Scenario ℐ 𝒮 𝒟 H}
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    (hwait : ∀ i, ∀ d ∈ P.allowedDays i, 0 ≤ P.waitingCost i d)
    (hpost : ∀ i, 0 ≤ P.postponeCost i) (horOpen : 0 ≤ P.orOpenCost)
    (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost)
    (hfeas : ∀ n : ι, ∃ d2, P.IsSecondStageFeasible d1 (ξSamp n) d2) :
    0 ≤ P.saaTotalCost ξSamp d1 := by
  rw [saaTotalCost_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ ↦ ?_)
  rw [totalScenarioCost_apply]
  exact add_nonneg (P.firstStageCost_nonneg hwait hpost horOpen d1)
    (P.recourseValue_nonneg d1 (ξSamp n) hbed hot (hfeas n))

/-- SAA optimal value over an explicit nonempty finite subset `D` of first-stage decisions (e.g.,
`P.cutFeasibleFirstStageFinset tMax` in Section 4.1). -/
noncomputable def saaOptimalValOn (D : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H))
    (hD : D.Nonempty) {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) : ℝ :=
  ProbabilityTheory.saaOptimalValue D hD P.totalScenarioCost ξSamp

lemma saaOptimalValOn_def (D : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H)) (hD : D.Nonempty)
    {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) :
    P.saaOptimalValOn D hD ξSamp =
      ProbabilityTheory.saaOptimalValue D hD P.totalScenarioCost ξSamp := by rfl

@[simp, grind =] lemma saaOptimalValOn_apply (D : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H))
    (hD : D.Nonempty) {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) :
    P.saaOptimalValOn D hD ξSamp = D.inf' hD (fun d1 ↦ P.saaTotalCost ξSamp d1) := by
  rw [saaOptimalValOn_def, ProbabilityTheory.saaOptimalValue_def]; rfl

/-- Optimal value of the SAA problem (Model (21)) over `P.saaFeasibleFirstStageFinset ξSamp`,
enforcing both first-stage Constraints (2)–(12) and sample-wise second-stage feasibility (14)–(19).
-/
noncomputable def saaOptimalVal {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H)
    (hNe : (P.saaFeasibleFirstStageFinset ξSamp).Nonempty) : ℝ :=
  P.saaOptimalValOn (P.saaFeasibleFirstStageFinset ξSamp) hNe ξSamp

lemma saaOptimalVal_def {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H)
    (hNe : (P.saaFeasibleFirstStageFinset ξSamp).Nonempty) :
    P.saaOptimalVal ξSamp hNe =
      P.saaOptimalValOn (P.saaFeasibleFirstStageFinset ξSamp) hNe ξSamp := by rfl

@[simp, grind =] lemma saaOptimalVal_apply {ι : Type*} [Fintype ι]
    (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H) (hNe : (P.saaFeasibleFirstStageFinset ξSamp).Nonempty) :
    P.saaOptimalVal ξSamp hNe =
      (P.saaFeasibleFirstStageFinset ξSamp).inf' hNe (fun d1 ↦ P.saaTotalCost ξSamp d1) := by
  rw [saaOptimalVal_def, saaOptimalValOn_apply]

/-- Nonnegativity of `P.saaOptimalVal ξSamp hNe` under nonnegative unit costs. -/
theorem saaOptimalVal_nonneg {ι : Type*} [Fintype ι] {ξSamp : ι → Scenario ℐ 𝒮 𝒟 H}
    (hNe : (P.saaFeasibleFirstStageFinset ξSamp).Nonempty)
    (hwait : ∀ i, ∀ d ∈ P.allowedDays i, 0 ≤ P.waitingCost i d)
    (hpost : ∀ i, 0 ≤ P.postponeCost i) (horOpen : 0 ≤ P.orOpenCost)
    (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost) :
    0 ≤ P.saaOptimalVal ξSamp hNe := by
  rw [saaOptimalVal_apply, Finset.le_inf'_iff]
  intro d1 hd1
  exact P.saaTotalCost_nonneg hwait hpost horOpen hbed hot
    ((P.mem_saaFeasibleFirstStageFinset_iff ξSamp d1).mp hd1).2

end ORPlanningProblem

end SAAProblem

section EmpiricalBounds

/-- SAA lower-bound sample mean `\overline{LB}` over `M` replications (Eq. (22)). -/
noncomputable def saaMeanLB (M : ℕ) (fLB : ℕ → ℝ) : ℝ := ProbabilityTheory.mcSampleMean M fLB

lemma saaMeanLB_def (M : ℕ) (fLB : ℕ → ℝ) :
    saaMeanLB M fLB = ProbabilityTheory.mcSampleMean M fLB := by rfl

@[simp, grind =] lemma saaMeanLB_apply (M : ℕ) (fLB : ℕ → ℝ) :
    saaMeanLB M fLB = (M : ℝ)⁻¹ * ∑ m ∈ range M, fLB m :=
  saaMeanLB_def M fLB ▸ ProbabilityTheory.mcSampleMean_apply M fLB

/-- Repaired SAA lower-bound sample-mean variance `\sigma_{LB}^2` (Eq. (23), squared). -/
noncomputable def saaVarianceLB (M : ℕ) (fLB : ℕ → ℝ) : ℝ :=
  ProbabilityTheory.mcSampleMeanVariance M fLB

lemma saaVarianceLB_def (M : ℕ) (fLB : ℕ → ℝ) :
    saaVarianceLB M fLB = ProbabilityTheory.mcSampleMeanVariance M fLB := by rfl

@[simp, grind =] lemma saaVarianceLB_apply (M : ℕ) (fLB : ℕ → ℝ) :
    saaVarianceLB M fLB =
      ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ m ∈ range M, (fLB m - saaMeanLB M fLB) ^ 2 := by
  rw [saaVarianceLB_def, ProbabilityTheory.mcSampleMeanVariance_apply, saaMeanLB_def]

/-- Nonnegativity of `saaVarianceLB`. -/
theorem saaVarianceLB_nonneg (M : ℕ) (fLB : ℕ → ℝ) : 0 ≤ saaVarianceLB M fLB :=
  saaVarianceLB_def M fLB ▸ ProbabilityTheory.mcSampleMeanVariance_nonneg M fLB

/-- SAA upper-bound sample mean `\overline{UB}` over `P_cnt` scenarios (Eq. (24)). -/
noncomputable def saaMeanUB (P_cnt : ℕ) (fUB : ℕ → ℝ) : ℝ :=
  ProbabilityTheory.mcSampleMean P_cnt fUB

lemma saaMeanUB_def (P_cnt : ℕ) (fUB : ℕ → ℝ) :
    saaMeanUB P_cnt fUB = ProbabilityTheory.mcSampleMean P_cnt fUB := by rfl

@[simp, grind =] lemma saaMeanUB_apply (P_cnt : ℕ) (fUB : ℕ → ℝ) :
    saaMeanUB P_cnt fUB = (P_cnt : ℝ)⁻¹ * ∑ p ∈ range P_cnt, fUB p :=
  saaMeanUB_def P_cnt fUB ▸ ProbabilityTheory.mcSampleMean_apply P_cnt fUB

/-- Repaired SAA upper-bound sample-mean variance `\sigma_{UB}^2` (Eq. (25), squared). -/
noncomputable def saaVarianceUB (P_cnt : ℕ) (fUB : ℕ → ℝ) : ℝ :=
  ProbabilityTheory.mcSampleMeanVariance P_cnt fUB

lemma saaVarianceUB_def (P_cnt : ℕ) (fUB : ℕ → ℝ) :
    saaVarianceUB P_cnt fUB = ProbabilityTheory.mcSampleMeanVariance P_cnt fUB := by rfl

@[simp, grind =] lemma saaVarianceUB_apply (P_cnt : ℕ) (fUB : ℕ → ℝ) :
    saaVarianceUB P_cnt fUB =
      ((P_cnt : ℝ) * ((P_cnt : ℝ) - 1))⁻¹ *
        ∑ p ∈ range P_cnt, (fUB p - saaMeanUB P_cnt fUB) ^ 2 := by
  rw [saaVarianceUB_def, ProbabilityTheory.mcSampleMeanVariance_apply, saaMeanUB_def]

/-- Nonnegativity of `saaVarianceUB`. -/
theorem saaVarianceUB_nonneg (P_cnt : ℕ) (fUB : ℕ → ℝ) : 0 ≤ saaVarianceUB P_cnt fUB :=
  saaVarianceUB_def P_cnt fUB ▸ ProbabilityTheory.mcSampleMeanVariance_nonneg P_cnt fUB

/-- Best SAA upper bound `\overline{UB}_{Best}` across `M > 0` replications (Section 4.1). -/
noncomputable def saaBestUB {M : ℕ} (hM : 0 < M) (ub : ℕ → ℝ) : ℝ :=
  (range M).inf' (nonempty_range_iff.mpr hM.ne') ub

lemma saaBestUB_def {M : ℕ} (hM : 0 < M) (ub : ℕ → ℝ) :
    saaBestUB hM ub = (range M).inf' (nonempty_range_iff.mpr hM.ne') ub := by rfl

@[simp, grind =] lemma saaBestUB_apply {M : ℕ} (hM : 0 < M) (ub : ℕ → ℝ) :
    saaBestUB hM ub = (range M).inf' (nonempty_range_iff.mpr hM.ne') ub := by rfl

/-- `saaBestUB` is at most every replication upper bound `ub m` for `m < M`. -/
theorem saaBestUB_le {M : ℕ} (hM : 0 < M) (ub : ℕ → ℝ) {m : ℕ} (hm : m < M) :
    saaBestUB hM ub ≤ ub m := inf'_le ub (mem_range.mpr hm)

/-- Percentage SAA optimality gap `100 * (ub - lb) / lb` (Eq. (26)). -/
noncomputable def saaGap (ub lb : ℝ) : ℝ := 100 * (ub - lb) / lb

lemma saaGap_def (ub lb : ℝ) : saaGap ub lb = 100 * (ub - lb) / lb := by rfl

@[simp, grind =] lemma saaGap_apply (ub lb : ℝ) : saaGap ub lb = 100 * (ub - lb) / lb := by rfl

/-- When `0 < lb ≤ ub`, `saaGap ub lb` is nonnegative. -/
theorem saaGap_nonneg {ub lb : ℝ} (hlb : 0 < lb) (hle : lb ≤ ub) : 0 ≤ saaGap ub lb := by
  rw [saaGap_apply]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) hlb.le

/-- Relative standard deviation `sd / lb` (Section 5.3, line 835). -/
noncomputable def saaRSD (sd lb : ℝ) : ℝ := sd / lb

lemma saaRSD_def (sd lb : ℝ) : saaRSD sd lb = sd / lb := by rfl

@[simp, grind =] lemma saaRSD_apply (sd lb : ℝ) : saaRSD sd lb = sd / lb := by rfl

/-- When `0 ≤ sd` and `0 < lb`, `saaRSD sd lb` is nonnegative. -/
theorem saaRSD_nonneg {sd lb : ℝ} (hsd : 0 ≤ sd) (hlb : 0 < lb) : 0 ≤ saaRSD sd lb := by
  rw [saaRSD_apply]
  exact div_nonneg hsd hlb.le

end EmpiricalBounds

/-! ### Expected Value Problem (EVP) and Value of Stochastic Solution (VSS, Section 5.4) -/

section EVPandVSS

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ}

/-- Deterministic expected scenario obtained by coordinatewise Bochner integration (Section 5.4). -/
noncomputable def meanScenario {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) : Scenario ℐ 𝒮 𝒟 H where
  surgeryDur i := ∫ ω, (ξRV ω).surgeryDur i ∂μ
  los i h := ∫ ω, (ξRV ω).los i h ∂μ
  existingBeds s h d := ∫ ω, (ξRV ω).existingBeds s h d ∂μ

lemma meanScenario_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) :
    meanScenario μ ξRV =
      { surgeryDur := fun i ↦ ∫ ω, (ξRV ω).surgeryDur i ∂μ
        los := fun i h ↦ ∫ ω, (ξRV ω).los i h ∂μ
        existingBeds := fun s h d ↦ ∫ ω, (ξRV ω).existingBeds s h d ∂μ } := by rfl

@[simp, grind =] lemma meanScenario_surgeryDur {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) (i : ℐ) :
    (meanScenario μ ξRV).surgeryDur i = ∫ ω, (ξRV ω).surgeryDur i ∂μ := by rfl

@[simp, grind =] lemma meanScenario_los {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) (i : ℐ) (h : Fin H) :
    (meanScenario μ ξRV).los i h = ∫ ω, (ξRV ω).los i h ∂μ := by rfl

@[simp, grind =] lemma meanScenario_existingBeds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (meanScenario μ ξRV).existingBeds s h d = ∫ ω, (ξRV ω).existingBeds s h d ∂μ := by rfl

namespace ORPlanningProblem

variable [Fintype ℐ] [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Expected cost `UB_{EVP}` of evaluating an EVP solution `dEVP` on stochastic scenarios. -/
noncomputable def eevCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : ℝ :=
  P.expectedTotalCost μ ξRV dEVP

lemma eevCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.eevCost μ ξRV dEVP = P.expectedTotalCost μ ξRV dEVP := by rfl

@[simp, grind =] lemma eevCost_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.eevCost μ ξRV dEVP = P.expectedTotalCost μ ξRV dEVP := by rfl

/-- True optimal value over an explicit nonempty finite subset `D` of first-stage decisions. -/
noncomputable def trueOptimalValOn (D : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H)) (hD : D.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) : ℝ :=
  D.inf' hD (P.expectedTotalCost μ ξRV)

lemma trueOptimalValOn_def (D : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H)) (hD : D.Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) :
    P.trueOptimalValOn D hD μ ξRV = D.inf' hD (P.expectedTotalCost μ ξRV) := by rfl

@[simp, grind =] lemma trueOptimalValOn_apply (D : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H))
    (hD : D.Nonempty) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) :
    P.trueOptimalValOn D hD μ ξRV = D.inf' hD (P.expectedTotalCost μ ξRV) := by rfl

section TrueStochasticOptimal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)

/-- True optimal value of the two-stage stochastic program over `P.trueFeasibleFirstStageFinset μ
ξRV`, excluding first-stage decisions whose second-stage LP is infeasible on positive-measure
events. -/
noncomputable def trueOptimalVal (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty) : ℝ :=
  P.trueOptimalValOn (P.trueFeasibleFirstStageFinset μ ξRV) hNe μ ξRV

lemma trueOptimalVal_def (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty) :
    P.trueOptimalVal μ ξRV hNe =
      P.trueOptimalValOn (P.trueFeasibleFirstStageFinset μ ξRV) hNe μ ξRV := by rfl

@[simp, grind =] lemma trueOptimalVal_apply
    (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty) :
    P.trueOptimalVal μ ξRV hNe =
      (P.trueFeasibleFirstStageFinset μ ξRV).inf' hNe (P.expectedTotalCost μ ξRV) := by rfl

/-- Nonnegativity of `trueOptimalVal` under nonnegative unit costs. -/
theorem trueOptimalVal_nonneg (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hwait : ∀ i, ∀ d ∈ P.allowedDays i, 0 ≤ P.waitingCost i d)
    (hpost : ∀ i, 0 ≤ P.postponeCost i) (horOpen : 0 ≤ P.orOpenCost)
    (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost) :
    0 ≤ P.trueOptimalVal μ ξRV hNe := by
  rw [trueOptimalVal_apply, Finset.le_inf'_iff]
  intro d1 hd1
  rw [expectedTotalCost_apply, expectedSecondStageCost_apply]
  refine add_nonneg (P.firstStageCost_nonneg hwait hpost horOpen d1) ?_
  have hae : ∀ᵐ ω ∂μ, 0 ≤ P.recourseValue d1 (ξRV ω) := by
    filter_upwards [((P.mem_trueFeasibleFirstStageFinset_iff μ ξRV d1).mp hd1).2] with ω hω
    exact P.recourseValue_nonneg d1 (ξRV ω) hbed hot hω
  exact integral_nonneg_of_ae hae

/-- Value of Stochastic Solution `VSS = EEV - RP` for a candidate EVP solution `dEVP`. -/
noncomputable def orVSS (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : ℝ :=
  P.eevCost μ ξRV dEVP - P.trueOptimalVal μ ξRV hNe

lemma orVSS_def (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.orVSS μ ξRV hNe dEVP = P.eevCost μ ξRV dEVP - P.trueOptimalVal μ ξRV hNe := by rfl

@[simp, grind =] lemma orVSS_apply (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.orVSS μ ξRV hNe dEVP = P.eevCost μ ξRV dEVP - P.trueOptimalVal μ ξRV hNe := by rfl

/-- Percentage Value of Stochastic Solution `100 * (UB_{EVP} - UB) / UB_{EVP}` (Section 5.4),
expressed via `Optimization.relativeOptimalityGap`. -/
noncomputable def orVSSPercent (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : ℝ :=
  100 * Optimization.relativeOptimalityGap (P.eevCost μ ξRV dEVP) (P.trueOptimalVal μ ξRV hNe)

lemma orVSSPercent_def (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.orVSSPercent μ ξRV hNe dEVP =
      100 * Optimization.relativeOptimalityGap (P.eevCost μ ξRV dEVP)
        (P.trueOptimalVal μ ξRV hNe) := by rfl

@[simp, grind =] lemma orVSSPercent_apply (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.orVSSPercent μ ξRV hNe dEVP =
      100 * P.orVSS μ ξRV hNe dEVP / P.eevCost μ ξRV dEVP := by
  rw [orVSSPercent_def, Optimization.relativeOptimalityGap_apply, orVSS_apply, mul_div_assoc]

/-- Any decision `dEVP ∈ P.trueFeasibleFirstStageFinset μ ξRV` has expected cost at least
`trueOptimalVal`. -/
theorem trueOptimalVal_le_eevCost (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    {dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} (hd : dEVP ∈ P.trueFeasibleFirstStageFinset μ ξRV) :
    P.trueOptimalVal μ ξRV hNe ≤ P.eevCost μ ξRV dEVP :=
  inf'_le (P.expectedTotalCost μ ξRV) hd

/-- Nonnegativity of `orVSS` for any stochastic-feasible EVP decision `dEVP`. -/
theorem orVSS_nonneg (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    {dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} (hd : dEVP ∈ P.trueFeasibleFirstStageFinset μ ξRV) :
    0 ≤ P.orVSS μ ξRV hNe dEVP := by
  rw [orVSS_apply, sub_nonneg]
  exact P.trueOptimalVal_le_eevCost μ ξRV hNe hd

/-- Nonnegativity of `orVSSPercent` for any stochastic-feasible EVP decision `dEVP` with positive
`eevCost`. -/
theorem orVSSPercent_nonneg (hNe : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    {dEVP : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} (hd : dEVP ∈ P.trueFeasibleFirstStageFinset μ ξRV)
    (hpos : 0 < P.eevCost μ ξRV dEVP) :
    0 ≤ P.orVSSPercent μ ξRV hNe dEVP := by
  rw [orVSSPercent_def]
  exact mul_nonneg (by norm_num)
    (Optimization.relativeOptimalityGap_nonneg hpos (P.trueOptimalVal_le_eevCost μ ξRV hNe hd))

end TrueStochasticOptimal

/-- Optimal objective value of the Expected Value Problem (EVP) at `meanScenario μ ξRV`, restricted
to first-stage decisions admitting second-stage feasibility at the expected scenario. -/
noncomputable def evpOptimalVal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe : (P.evpFeasibleFirstStageFinset (meanScenario μ ξRV)).Nonempty) : ℝ :=
  (P.evpFeasibleFirstStageFinset (meanScenario μ ξRV)).inf' hNe
    (fun d1 ↦ P.totalScenarioCost d1 (meanScenario μ ξRV))

lemma evpOptimalVal_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe : (P.evpFeasibleFirstStageFinset (meanScenario μ ξRV)).Nonempty) :
    P.evpOptimalVal μ ξRV hNe = (P.evpFeasibleFirstStageFinset (meanScenario μ ξRV)).inf' hNe
      (fun d1 ↦ P.totalScenarioCost d1 (meanScenario μ ξRV)) := by rfl

@[simp, grind =] lemma evpOptimalVal_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe : (P.evpFeasibleFirstStageFinset (meanScenario μ ξRV)).Nonempty) :
    P.evpOptimalVal μ ξRV hNe = (P.evpFeasibleFirstStageFinset (meanScenario μ ξRV)).inf' hNe
      (fun d1 ↦ P.totalScenarioCost d1 (meanScenario μ ξRV)) := by rfl

/-- Nonnegativity of `evpOptimalVal` under nonnegative unit costs. -/
theorem evpOptimalVal_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe : (P.evpFeasibleFirstStageFinset (meanScenario μ ξRV)).Nonempty)
    (hwait : ∀ i, ∀ d ∈ P.allowedDays i, 0 ≤ P.waitingCost i d)
    (hpost : ∀ i, 0 ≤ P.postponeCost i) (horOpen : 0 ≤ P.orOpenCost)
    (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost) :
    0 ≤ P.evpOptimalVal μ ξRV hNe := by
  rw [evpOptimalVal_apply, Finset.le_inf'_iff]
  intro d1 hd1
  rw [totalScenarioCost_apply]
  exact add_nonneg (P.firstStageCost_nonneg hwait hpost horOpen d1)
    (P.recourseValue_nonneg d1 (meanScenario μ ξRV) hbed hot
      ((P.mem_evpFeasibleFirstStageFinset_iff (meanScenario μ ξRV) d1).mp hd1).2)

end ORPlanningProblem

end EVPandVSS

/-! ### Statistical unbiasedness, Mak–Morton–Wood bias, and SAA convergence -/

section SAATheorems

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
  (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

namespace ORPlanningProblem

/-- On a probability space, when recourse is `μ`-integrable, `P.expectedTotalCost μ ξRV d1`
equals `∫ ω, P.totalScenarioCost d1 (ξRV ω) ∂μ`. -/
theorem expectedTotalCost_eq_integral_totalScenarioCost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (hint : Integrable (fun ω ↦ P.recourseValue d1 (ξRV ω)) μ) :
    P.expectedTotalCost μ ξRV d1 = ∫ ω, P.totalScenarioCost d1 (ξRV ω) ∂μ := by
  rw [show (fun ω ↦ P.totalScenarioCost d1 (ξRV ω)) = fun ω ↦ P.firstStageCost d1 +
      P.recourseValue d1 (ξRV ω) from funext fun ω ↦ P.totalScenarioCost_apply d1 (ξRV ω),
    expectedTotalCost_apply, expectedSecondStageCost_apply, integral_add (integrable_const _) hint,
    integral_const, probReal_univ, one_smul]

private lemma integrable_tot_of_rec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (hint : Integrable (fun ω ↦ P.recourseValue d1 (ξRV ω)) μ) :
    Integrable (fun ω ↦ P.totalScenarioCost d1 (ξRV ω)) μ :=
  (show (fun ω ↦ P.totalScenarioCost d1 (ξRV ω)) = fun ω ↦ P.firstStageCost d1 +
      P.recourseValue d1 (ξRV ω) from funext fun ω ↦ P.totalScenarioCost_apply d1 (ξRV ω)) ▸
    (integrable_const _).add hint

private lemma trueOptimalValOn_eq_inf_int [MeasurableSpace (Scenario ℐ 𝒮 𝒟 H)]
    (Q : Measure (Scenario ℐ 𝒮 𝒟 H)) [IsProbabilityMeasure Q]
    {D : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H)} (hD : D.Nonempty)
    (hint : ∀ d1 ∈ D, Integrable (fun ξ ↦ P.recourseValue d1 ξ) Q) :
    D.inf' hD (fun d1 ↦ ∫ ξ, P.totalScenarioCost d1 ξ ∂Q) =
      P.trueOptimalValOn D hD Q id :=
  trueOptimalValOn_def P D hD Q id ▸ inf'_congr hD rfl fun d1 hd1 ↦
    (P.expectedTotalCost_eq_integral_totalScenarioCost Q id d1 (hint d1 hd1)).symm

/-- Integrability of the second-stage-filtered `P.saaOptimalVal` over a finite measure space when
second-stage feasibility events are measurable and `recourseValue` is integrable on the feasible
locus of each `d1 ∈ P.feasibleFirstStageFinset`. -/
theorem integrable_saaOptimalVal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] (ξSamp : ι → Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe : ∀ ω, (P.saaFeasibleFirstStageFinset (fun i ↦ ξSamp i ω)).Nonempty)
    (hmeas : ∀ d1 ∈ P.feasibleFirstStageFinset,
      MeasurableSet {ω | ∀ i : ι, ∃ d2, P.IsSecondStageFeasible d1 (ξSamp i ω) d2})
    (hint : ∀ d1 ∈ P.feasibleFirstStageFinset, ∀ i : ι,
      IntegrableOn (fun ω ↦ P.recourseValue d1 (ξSamp i ω))
        {ω | ∃ d2, P.IsSecondStageFeasible d1 (ξSamp i ω) d2} μ) :
    Integrable (fun ω ↦ P.saaOptimalVal (fun i ↦ ξSamp i ω) (hNe ω)) μ := by
  classical
  let powNe := P.feasibleFirstStageFinset.powerset.filter Finset.Nonempty
  let E : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H) → Set Ω :=
    fun T ↦ {ω | P.saaFeasibleFirstStageFinset (fun i ↦ ξSamp i ω) = T}
  have hE_meas : ∀ T ∈ powNe, MeasurableSet (E T) := by
    intro T hT
    have hT_sub : T ⊆ P.feasibleFirstStageFinset :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    let S : FirstStageDecision ℐ 𝒮 𝒟 ℛ H → Set Ω :=
      fun d1 ↦ {ω | ∀ i : ι, ∃ d2, P.IsSecondStageFeasible d1 (ξSamp i ω) d2}
    have hE_eq : E T =
        (⋂ d1 ∈ T, S d1) ∩ (⋂ d1 ∈ P.feasibleFirstStageFinset \ T, (S d1)ᶜ) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Finset.mem_sdiff, S]
      constructor
      · intro hEq
        refine ⟨fun d1 hd1 ↦ ((P.mem_saaFeasibleFirstStageFinset_iff _ d1).mp
            (hEq ▸ hd1)).2, fun d1 ⟨hd1F, hd1T⟩ hS ↦ hd1T (hEq ▸
            (P.mem_saaFeasibleFirstStageFinset_iff _ d1).mpr ⟨hd1F, hS⟩)⟩
      · rintro ⟨hIn, hOut⟩
        ext d1
        rw [P.mem_saaFeasibleFirstStageFinset_iff]
        constructor
        · rintro ⟨hd1F, hd1S⟩
          by_contra hd1T
          exact hOut d1 ⟨hd1F, hd1T⟩ hd1S
        · intro hd1T
          exact ⟨hT_sub hd1T, hIn d1 hd1T⟩
    rw [hE_eq]
    refine MeasurableSet.inter
      (MeasurableSet.biInter T.countable_toSet fun d1 hd1 ↦ hmeas d1 (hT_sub hd1))
      (MeasurableSet.biInter (P.feasibleFirstStageFinset \ T).countable_toSet fun d1 hd1 ↦
        (hmeas d1 (Finset.mem_sdiff.mp hd1).1).compl)
  have hcover : (⋃ T ∈ powNe, E T) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion₂.mpr ⟨_, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hNe ω⟩
    intro d1 hd1
    exact P.mem_feasibleFirstStageFinset_of_mem_saa hd1
  rw [← integrableOn_univ, ← hcover, integrableOn_finset_iUnion]
  intro T hT
  have hT_sub : T ⊆ P.feasibleFirstStageFinset :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hT_ne : T.Nonempty := (Finset.mem_filter.mp hT).2
  have hIntT : Integrable (fun ω ↦ P.saaOptimalValOn T hT_ne (fun i ↦ ξSamp i ω))
      (μ.restrict (E T)) := by
    simp only [saaOptimalValOn_def]
    refine ProbabilityTheory.integrable_saaOptimalValue hT_ne fun d1 hd1 i ↦ ?_
    refine P.integrable_tot_of_rec (μ.restrict (E T)) _ d1 ?_
    have hsub : E T ⊆ {ω | ∃ d2, P.IsSecondStageFeasible d1 (ξSamp i ω) d2} := fun ω hω ↦ by
      have hm : d1 ∈ P.saaFeasibleFirstStageFinset (fun i ↦ ξSamp i ω) := hω ▸ hd1
      exact ((P.mem_saaFeasibleFirstStageFinset_iff _ d1).mp hm).2 i
    exact (hint d1 (hT_sub hd1) i).mono_set hsub
  refine hIntT.congr ?_
  filter_upwards [ae_restrict_mem (hE_meas T hT)] with ω hω
  simp only [saaOptimalVal_apply, saaOptimalValOn_apply]
  exact inf'_congr hT_ne (Eq.symm hω) fun _ _ ↦ rfl

/-- Unbiasedness of `saaMeanLB` over `M ≥ 1` replications. -/
theorem integral_saaMeanLB_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {ι : Type*} [Fintype ι]
    (ξSamp : ℕ → ι → Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe : ∀ m ω, (P.saaFeasibleFirstStageFinset (fun i ↦ ξSamp m i ω)).Nonempty)
    {vLB : ℝ}
    (hint : ∀ m < M, Integrable (fun ω ↦ P.saaOptimalVal (fun i ↦ ξSamp m i ω) (hNe m ω)) μ)
    (hm : ∀ m < M, ∫ ω, P.saaOptimalVal (fun i ↦ ξSamp m i ω) (hNe m ω) ∂μ = vLB) :
    ∫ ω, saaMeanLB M (fun m ↦ P.saaOptimalVal (fun i ↦ ξSamp m i ω) (hNe m ω)) ∂μ = vLB := by
  simp only [saaMeanLB_def]
  exact ProbabilityTheory.integral_mcSampleMean_eq hM hint hm

/-- Unbiasedness of `saaVarianceLB` (`V / M`) under `M ≥ 2` homoscedastic pairwise uncorrelated
replications in `L²(μ)`. -/
theorem integral_saaVarianceLB_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ} (hM : 2 ≤ M) {ι : Type*} [Fintype ι]
    (ξSamp : ℕ → ι → Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe : ∀ m ω, (P.saaFeasibleFirstStageFinset (fun i ↦ ξSamp m i ω)).Nonempty)
    {vLB V : ℝ}
    (hL2 : ∀ m < M, MemLp (fun ω ↦ P.saaOptimalVal (fun i ↦ ξSamp m i ω) (hNe m ω)) 2 μ)
    (hm : ∀ m < M, ∫ ω, P.saaOptimalVal (fun i ↦ ξSamp m i ω) (hNe m ω) ∂μ = vLB)
    (hvar : ∀ m < M, variance (fun ω ↦ P.saaOptimalVal (fun i ↦ ξSamp m i ω) (hNe m ω)) μ = V)
    (hcov : ∀ i < M, ∀ j < M, i ≠ j →
      cov[fun ω ↦ P.saaOptimalVal (fun m ↦ ξSamp i m ω) (hNe i ω),
        fun ω ↦ P.saaOptimalVal (fun m ↦ ξSamp j m ω) (hNe j ω); μ] = 0) :
    ∫ ω, saaVarianceLB M (fun m ↦ P.saaOptimalVal (fun i ↦ ξSamp m i ω) (hNe m ω)) ∂μ =
      V / (M : ℝ) := by
  simp only [saaVarianceLB_def]
  exact ProbabilityTheory.integral_mcSampleMeanVariance_eq hM hL2 hm hvar hcov

/-- Mak–Morton–Wood downward optimality bias for `P.saaOptimalVal`. -/
theorem integral_saaOptimalVal_le_trueOptimalVal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    (ξ : ι → Ω → Scenario ℐ 𝒮 𝒟 H) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNeSamp : ∀ ω, (P.saaFeasibleFirstStageFinset (fun i ↦ ξ i ω)).Nonempty)
    (hNeTrue : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hfeas : ∀ d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV,
      ∀ᵐ ω ∂μ, ∀ i : ι, ∃ d2, P.IsSecondStageFeasible d1 (ξ i ω) d2)
    (hintLB : Integrable (fun ω ↦ P.saaOptimalVal (fun i ↦ ξ i ω) (hNeSamp ω)) μ)
    (hint : ∀ d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV, ∀ i : ι,
      Integrable (fun ω ↦ P.recourseValue d1 (ξ i ω)) μ)
    (hmean : ∀ d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV, ∀ i : ι,
      ∫ ω, P.recourseValue d1 (ξ i ω) ∂μ = ∫ ω, P.recourseValue d1 (ξRV ω) ∂μ) :
    ∫ ω, P.saaOptimalVal (fun i ↦ ξ i ω) (hNeSamp ω) ∂μ ≤
      P.trueOptimalVal μ ξRV hNeTrue := by
  rw [trueOptimalVal_apply, Finset.le_inf'_iff]
  intro d1 hd1
  have hintTot : ∀ i : ι, Integrable (fun ω ↦ P.totalScenarioCost d1 (ξ i ω)) μ :=
    fun i ↦ P.integrable_tot_of_rec μ _ d1 (hint d1 hd1 i)
  have hle_ae : ∀ᵐ ω ∂μ, P.saaOptimalVal (fun i ↦ ξ i ω) (hNeSamp ω) ≤
      P.saaTotalCost (fun i ↦ ξ i ω) d1 := by
    filter_upwards [hfeas d1 hd1] with ω hω
    rw [saaOptimalVal_apply]
    refine Finset.inf'_le (fun d ↦ P.saaTotalCost (fun i ↦ ξ i ω) d) ?_
    exact (P.mem_saaFeasibleFirstStageFinset_iff _ d1).mpr
      ⟨P.mem_feasibleFirstStageFinset_of_mem_true hd1, hω⟩
  have hintSAA : Integrable (fun ω ↦ P.saaTotalCost (fun i ↦ ξ i ω) d1) μ := by
    simpa only [saaTotalCost_def] using ProbabilityTheory.integrable_saaIndexedObjective hintTot
  refine (integral_mono_ae hintLB hintSAA hle_ae).trans_eq ?_
  rw [show (fun ω ↦ P.saaTotalCost (fun i ↦ ξ i ω) d1) =
      fun ω ↦ ProbabilityTheory.saaIndexedObjective P.totalScenarioCost (fun i ↦ ξ i ω) d1
      from rfl]
  refine ProbabilityTheory.integral_saaIndexedObjective_eq hintTot fun i ↦ ?_
  rw [← P.expectedTotalCost_eq_integral_totalScenarioCost μ (ξ i) d1 (hint d1 hd1 i),
    expectedTotalCost_apply, expectedTotalCost_apply, expectedSecondStageCost_apply,
    expectedSecondStageCost_apply, hmean d1 hd1 i]

/-- Under `Q^{⊗ ℕ}` and measurability of per-decision second-stage feasibility sets, the
sample-filtered feasible finset `P.saaFeasibleFirstStageFinset` stabilizes `Q^{⊗ ℕ}`-a.e. to
`P.trueFeasibleFirstStageFinset Q id`. -/
theorem eventually_saaFeasibleFirstStageFinset_eq_true_ae_infinitePi
    [MeasurableSpace (Scenario ℐ 𝒮 𝒟 H)] (Q : Measure (Scenario ℐ 𝒮 𝒟 H)) [IsProbabilityMeasure Q]
    (hmeas : ∀ d1 ∈ P.feasibleFirstStageFinset,
      MeasurableSet {ξ : Scenario ℐ 𝒮 𝒟 H | ∃ d2, P.IsSecondStageFeasible d1 ξ d2}) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      (∀ d1 ∈ P.trueFeasibleFirstStageFinset Q id, ∀ n : ℕ,
        ∃ d2, P.IsSecondStageFeasible d1 (ξ n) d2) ∧
      ∀ᶠ N in atTop, P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i) =
        P.trueFeasibleFirstStageFinset Q id := by
  classical
  let Pprod := Measure.infinitePi fun _ : ℕ ↦ Q
  let S : FirstStageDecision ℐ 𝒮 𝒟 ℛ H → Set (Scenario ℐ 𝒮 𝒟 H) :=
    fun d1 ↦ {ξ | ∃ d2, P.IsSecondStageFeasible d1 ξ d2}
  have hae_d1 : ∀ d1 ∈ P.feasibleFirstStageFinset,
      ∀ᵐ ξ ∂Pprod, (d1 ∈ P.trueFeasibleFirstStageFinset Q id → ∀ n : ℕ, ξ n ∈ S d1) ∧
        (d1 ∉ P.trueFeasibleFirstStageFinset Q id → ∀ᶠ N in atTop, ∃ i : Fin N, ξ i ∉ S d1) := by
    intro d1 hd1F
    by_cases hd1T : d1 ∈ P.trueFeasibleFirstStageFinset Q id
    · have haeQ : ∀ᵐ y ∂Q, y ∈ S d1 :=
        ((P.mem_trueFeasibleFirstStageFinset_iff Q id d1).mp hd1T).2
      have haeN : ∀ n : ℕ, ∀ᵐ ξ ∂Pprod, ξ n ∈ S d1 := fun n ↦ by
        have hmap : Measure.map (fun ξ : ℕ → Scenario ℐ 𝒮 𝒟 H ↦ ξ n) Pprod = Q :=
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q) n
        have haeMap : ∀ᵐ y ∂(Measure.map (fun ξ : ℕ → Scenario ℐ 𝒮 𝒟 H ↦ ξ n) Pprod), y ∈ S d1 :=
          hmap ▸ haeQ
        exact ae_of_ae_map (measurable_pi_apply n).aemeasurable haeMap
      filter_upwards [ae_all_iff.mpr haeN] with ξ hξ
      exact ⟨fun _ ↦ hξ, fun hnot ↦ (hnot hd1T).elim⟩
    · have hnot_ae : ¬ ∀ᵐ y ∂Q, y ∈ S d1 := fun hae ↦
        hd1T ((P.mem_trueFeasibleFirstStageFinset_iff Q id d1).mpr ⟨hd1F, hae⟩)
      have hpos : 0 < Q (S d1)ᶜ := by
        rw [ae_iff] at hnot_ae
        exact pos_iff_ne_zero.mpr hnot_ae
      have hlt_one : Q (S d1) < 1 := by
        have hsum : Q (S d1) + Q (S d1)ᶜ = 1 := by
          rw [measure_add_measure_compl (hmeas d1 hd1F), measure_univ]
        have hne_top : Q (S d1) ≠ ⊤ := measure_ne_top Q _
        have hne_top_c : Q (S d1)ᶜ ≠ ⊤ := measure_ne_top Q _
        rw [← ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top, ENNReal.toReal_one]
        have hsumR : (Q (S d1)).toReal + (Q (S d1)ᶜ).toReal = 1 := by
          rw [← ENNReal.toReal_add hne_top hne_top_c, hsum, ENNReal.toReal_one]
        have hposR : 0 < (Q (S d1)ᶜ).toReal := ENNReal.toReal_pos hpos.ne' hne_top_c
        linarith
      let A : ℕ → Set (ℕ → Scenario ℐ 𝒮 𝒟 H) :=
        fun N ↦ (Finset.range N : Set ℕ).pi fun _ ↦ S d1
      have hA_meas : ∀ N, Pprod (A N) = (Q (S d1)) ^ N := fun N ↦ by
        simp only [A, Pprod]
        rw [Measure.infinitePi_pi (fun _ : ℕ ↦ Q) (fun _ _ ↦ hmeas d1 hd1F),
          Finset.prod_const, Finset.card_range]
      have hsumm : ∑' N : ℕ, Pprod (A N) ≠ ⊤ := by
        simp_rw [hA_meas, ENNReal.tsum_geometric]
        exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hlt_one).ne'
      filter_upwards [MeasureTheory.ae_eventually_notMem hsumm] with ξ hξ
      refine ⟨fun hIn ↦ (hd1T hIn).elim, fun _ ↦ ?_⟩
      filter_upwards [hξ] with N hN
      by_contra hall
      push Not at hall
      refine hN fun i hi ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range] at hi
      exact hall ⟨i, hi⟩
  filter_upwards [(Filter.eventually_all_finset P.feasibleFirstStageFinset).mpr hae_d1] with ξ hξ
  refine ⟨fun d1 hd1T n ↦ (hξ d1 (P.mem_feasibleFirstStageFinset_of_mem_true hd1T)).1 hd1T n, ?_⟩
  have hev_out : ∀ d1 ∈ P.feasibleFirstStageFinset \ P.trueFeasibleFirstStageFinset Q id,
      ∀ᶠ N in atTop, ∃ i : Fin N, ξ i ∉ S d1 := fun d1 hd1 ↦ by
    rw [Finset.mem_sdiff] at hd1
    exact (hξ d1 hd1.1).2 hd1.2
  filter_upwards [(Filter.eventually_all_finset _).mpr hev_out] with N hN
  ext d1
  rw [P.mem_saaFeasibleFirstStageFinset_iff]
  constructor
  · rintro ⟨hd1F, hd1S⟩
    by_contra hd1T
    obtain ⟨i, hi⟩ := hN d1 (Finset.mem_sdiff.mpr ⟨hd1F, hd1T⟩)
    exact hi (hd1S i)
  · intro hd1T
    exact ⟨P.mem_feasibleFirstStageFinset_of_mem_true hd1T,
      fun i ↦ (hξ d1 (P.mem_feasibleFirstStageFinset_of_mem_true hd1T)).1 hd1T i.1⟩

/-- Almost-sure convergence of `saaOptimalVal` to `trueOptimalVal` under `Q^{⊗ ℕ}` (Kleywegt et
al. 2002, Section 4.1 line 570), with second-stage feasibility stabilization. -/
theorem tendsto_saaOptimalVal_ae_infinitePi [MeasurableSpace (Scenario ℐ 𝒮 𝒟 H)]
    (Q : Measure (Scenario ℐ 𝒮 𝒟 H)) [IsProbabilityMeasure Q]
    (hNe : (P.trueFeasibleFirstStageFinset Q id).Nonempty)
    (hmeas : ∀ d1 ∈ P.feasibleFirstStageFinset,
      MeasurableSet {ξ : Scenario ℐ 𝒮 𝒟 H | ∃ d2, P.IsSecondStageFeasible d1 ξ d2})
    (hint : ∀ d1 ∈ P.trueFeasibleFirstStageFinset Q id,
      Integrable (fun ξ ↦ P.recourseValue d1 ξ) Q) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      (∀ N : ℕ, (P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i)).Nonempty) ∧
        ∀ (hNeN : ∀ N : ℕ, (P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i)).Nonempty),
          Tendsto (fun N : ℕ ↦ P.saaOptimalVal (fun i : Fin N ↦ ξ i) (hNeN N))
            atTop (𝓝 (P.trueOptimalVal Q id hNe)) := by
  have hlim := P.trueOptimalValOn_eq_inf_int Q hNe hint
  have hconv := ProbabilityTheory.tendsto_saaOptimalValue_ae_infinitePi Q
    (P.trueFeasibleFirstStageFinset Q id) hNe P.totalScenarioCost
    fun d1 hd1 ↦ P.integrable_tot_of_rec Q id d1 (hint d1 hd1)
  filter_upwards [P.eventually_saaFeasibleFirstStageFinset_eq_true_ae_infinitePi Q hmeas, hconv]
    with ξ ⟨hIn, hEq⟩ hT
  refine ⟨fun N ↦ ⟨hNe.choose, (P.mem_saaFeasibleFirstStageFinset_iff _ hNe.choose).mpr
    ⟨P.mem_feasibleFirstStageFinset_of_mem_true hNe.choose_spec,
      fun i ↦ hIn hNe.choose hNe.choose_spec i.1⟩⟩, fun hNeN ↦ ?_⟩
  rw [trueOptimalVal_def, ← hlim]
  refine hT.congr' ?_
  filter_upwards [hEq] with N hEqN
  simp only [saaOptimalVal_apply, ProbabilityTheory.saaOptimalValue_def]
  exact inf'_congr hNe hEqN.symm fun _ _ ↦ rfl

/-- Almost-sure eventual argmin inclusion for `saaTotalCost` under `Q^{⊗ ℕ}` (Kleywegt et al.
2002). -/
theorem eventually_saaOptimalArgmin_subset_ae_infinitePi [MeasurableSpace (Scenario ℐ 𝒮 𝒟 H)]
    (Q : Measure (Scenario ℐ 𝒮 𝒟 H)) [IsProbabilityMeasure Q]
    (hNe : (P.trueFeasibleFirstStageFinset Q id).Nonempty)
    (hmeas : ∀ d1 ∈ P.feasibleFirstStageFinset,
      MeasurableSet {ξ : Scenario ℐ 𝒮 𝒟 H | ∃ d2, P.IsSecondStageFeasible d1 ξ d2})
    (hint : ∀ d1 ∈ P.trueFeasibleFirstStageFinset Q id,
      Integrable (fun ξ ↦ P.recourseValue d1 ξ) Q) :
    ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      ∀ (hNeN : ∀ N : ℕ, (P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i)).Nonempty),
        ∀ᶠ N in atTop, ∀ d1 ∈ P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i),
          P.saaTotalCost (fun i : Fin N ↦ ξ i) d1 =
            P.saaOptimalVal (fun i : Fin N ↦ ξ i) (hNeN N) →
            P.expectedTotalCost Q id d1 = P.trueOptimalVal Q id hNe := by
  have hlim := P.trueOptimalValOn_eq_inf_int Q hNe hint
  have harg := ProbabilityTheory.eventually_saaOptimalArgmin_subset_ae_infinitePi Q
    (P.trueFeasibleFirstStageFinset Q id) hNe P.totalScenarioCost
    fun d1 hd1 ↦ P.integrable_tot_of_rec Q id d1 (hint d1 hd1)
  filter_upwards [P.eventually_saaFeasibleFirstStageFinset_eq_true_ae_infinitePi Q hmeas, harg]
    with ξ ⟨_, hEq⟩ hN hNeN
  filter_upwards [hEq, hN] with N hEqN hNSub d1 hd1 hopt
  have hd1T : d1 ∈ P.trueFeasibleFirstStageFinset Q id := hEqN ▸ hd1
  have hoptT : ProbabilityTheory.saaIndexedObjective P.totalScenarioCost
      (fun i : Fin N ↦ ξ i) d1 =
      ProbabilityTheory.saaOptimalValue (P.trueFeasibleFirstStageFinset Q id) hNe
        P.totalScenarioCost (fun i : Fin N ↦ ξ i) := by
    rw [← saaTotalCost_def]
    refine hopt.trans ?_
    rw [saaOptimalVal_apply, ProbabilityTheory.saaOptimalValue_def]
    exact inf'_congr (hNeN N) hEqN fun _ _ ↦ rfl
  have heq := hNSub d1 hd1T hoptT
  have hcost := P.expectedTotalCost_eq_integral_totalScenarioCost Q id d1 (hint d1 hd1T)
  dsimp only [id] at hcost
  rw [trueOptimalVal_def, ← hlim, hcost]
  exact heq

/-- Convergence in probability of `saaOptimalVal` to `trueOptimalVal` under pairwise independent
`L²(μ)` observations with uniformly bounded variance and convergence in probability of the
sample-feasible finset `saaFeasibleFirstStageFinset` to `trueFeasibleFirstStageFinset`. -/
theorem tendsto_measureReal_saaOptimalVal_sub_gt_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Scenario ℐ 𝒮 𝒟 H}
    {ξRV : Ω → Scenario ℐ 𝒮 𝒟 H} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hNeSamp : ∀ N : ℕ, ∀ ω, (P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i ω)).Nonempty)
    (hNeTrue : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hstab : Tendsto (fun N : ℕ ↦ μ.real {ω |
      P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i ω) ≠
        P.trueFeasibleFirstStageFinset μ ξRV}) atTop (𝓝 0))
    (hL2 : ∀ d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV, ∀ i : ℕ,
      MemLp (fun ω ↦ P.recourseValue d1 (ξ i ω)) 2 μ)
    (hindep : ∀ d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV, Pairwise fun i j : ℕ ↦
      (fun ω ↦ P.recourseValue d1 (ξ i ω)) ⟂ᵢ[μ] (fun ω ↦ P.recourseValue d1 (ξ j ω)))
    (hmean : ∀ d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV, ∀ i : ℕ,
      ∫ ω, P.recourseValue d1 (ξ i ω) ∂μ = ∫ ω, P.recourseValue d1 (ξRV ω) ∂μ)
    (hvar : ∀ d1 ∈ P.trueFeasibleFirstStageFinset μ ξRV, ∀ i : ℕ,
      variance (fun ω ↦ P.recourseValue d1 (ξ i ω)) μ ≤ σSq)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ μ.real {ω |
      ε < |P.saaOptimalVal (fun i : Fin N ↦ ξ i ω) (hNeSamp N ω) -
        P.trueOptimalVal μ ξRV hNeTrue|}) atTop (𝓝 0) := by
  have hTot : ∀ d1 i, (fun ω ↦ P.totalScenarioCost d1 (ξ i ω)) = fun ω ↦ P.firstStageCost d1 +
      P.recourseValue d1 (ξ i ω) := fun d1 i ↦ funext fun ω ↦ P.totalScenarioCost_apply d1 (ξ i ω)
  have hfixed : Tendsto (fun N : ℕ ↦ μ.real {ω |
      ε < |ProbabilityTheory.saaOptimalValue (P.trueFeasibleFirstStageFinset μ ξRV) hNeTrue
        P.totalScenarioCost (fun i : Fin N ↦ ξ i ω) - P.trueOptimalVal μ ξRV hNeTrue|})
      atTop (𝓝 0) := by
    refine ProbabilityTheory.tendsto_measureReal_saaOptimalValue_sub_gt_zero hNeTrue hσ
      (fun d1 hd1 i ↦ by rw [hTot d1 i]; exact (memLp_const _).add (hL2 d1 hd1 i))
      (fun d1 hd1 i j hij ↦ by
        simp_rw [hTot d1]
        exact (hindep d1 hd1 hij).comp (measurable_const.add measurable_id)
          (measurable_const.add measurable_id))
      (fun d1 hd1 i ↦ by
        rw [← P.expectedTotalCost_eq_integral_totalScenarioCost μ (ξ i) d1
          ((hL2 d1 hd1 i).integrable one_le_two), expectedTotalCost_apply, expectedTotalCost_apply,
          expectedSecondStageCost_apply, expectedSecondStageCost_apply, hmean d1 hd1 i])
      (fun d1 hd1 i ↦ by
        rw [hTot d1 i, variance_const_add (hL2 d1 hd1 i).aestronglyMeasurable _]
        exact hvar d1 hd1 i) hε
  have hzero : Tendsto (fun N : ℕ ↦ μ.real {ω |
      P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i ω) ≠
        P.trueFeasibleFirstStageFinset μ ξRV} +
      μ.real {ω | ε < |ProbabilityTheory.saaOptimalValue (P.trueFeasibleFirstStageFinset μ ξRV)
        hNeTrue P.totalScenarioCost (fun i : Fin N ↦ ξ i ω) - P.trueOptimalVal μ ξRV hNeTrue|})
      atTop (𝓝 (0 + 0)) := hstab.add hfixed
  rw [add_zero] at hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.Eventually.of_forall fun N ↦ ?_)
  have hsub : {ω | ε < |P.saaOptimalVal (fun i : Fin N ↦ ξ i ω) (hNeSamp N ω) -
        P.trueOptimalVal μ ξRV hNeTrue|} ⊆
      {ω | P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i ω) ≠
        P.trueFeasibleFirstStageFinset μ ξRV} ∪
      {ω | ε < |ProbabilityTheory.saaOptimalValue (P.trueFeasibleFirstStageFinset μ ξRV) hNeTrue
        P.totalScenarioCost (fun i : Fin N ↦ ξ i ω) - P.trueOptimalVal μ ξRV hNeTrue|} := by
    intro ω hω
    by_cases hEq : P.saaFeasibleFirstStageFinset (fun i : Fin N ↦ ξ i ω) =
        P.trueFeasibleFirstStageFinset μ ξRV
    · refine Or.inr ?_
      have heqVal : P.saaOptimalVal (fun i : Fin N ↦ ξ i ω) (hNeSamp N ω) =
          ProbabilityTheory.saaOptimalValue (P.trueFeasibleFirstStageFinset μ ξRV) hNeTrue
            P.totalScenarioCost (fun i : Fin N ↦ ξ i ω) := by
        rw [saaOptimalVal_apply, ProbabilityTheory.saaOptimalValue_def]
        exact inf'_congr (hNeSamp N ω) hEq fun _ _ ↦ rfl
      simpa only [Set.mem_ofPred_eq, ← heqVal] using hω
    · exact Or.inl hEq
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end ORPlanningProblem

end SAATheorems

export ORPlanningProblem (saaFeasibleFirstStageFinset saaFeasibleFirstStageFinset_def
  mem_saaFeasibleFirstStageFinset_iff mem_feasibleFirstStageFinset_of_mem_saa
  cutFeasibleFirstStageFinset_subset_saaFeasibleFirstStageFinset
  trueFeasibleFirstStageFinset trueFeasibleFirstStageFinset_def
  mem_trueFeasibleFirstStageFinset_iff mem_feasibleFirstStageFinset_of_mem_true
  cutFeasibleFirstStageFinset_subset_trueFeasibleFirstStageFinset
  evpFeasibleFirstStageFinset evpFeasibleFirstStageFinset_def
  mem_evpFeasibleFirstStageFinset_iff mem_feasibleFirstStageFinset_of_mem_evp
  cutFeasibleFirstStageFinset_subset_evpFeasibleFirstStageFinset
  saaTotalCost saaTotalCost_def saaTotalCost_apply
  saaTotalCost_eq_firstStage_add_avg_recourse saaTotalCost_nonneg
  saaOptimalValOn saaOptimalValOn_def saaOptimalValOn_apply
  saaOptimalVal saaOptimalVal_def saaOptimalVal_apply saaOptimalVal_nonneg
  trueOptimalValOn trueOptimalValOn_def trueOptimalValOn_apply
  trueOptimalVal trueOptimalVal_def trueOptimalVal_apply trueOptimalVal_nonneg
  evpOptimalVal evpOptimalVal_def evpOptimalVal_apply evpOptimalVal_nonneg
  eevCost eevCost_def eevCost_apply orVSS orVSS_def orVSS_apply orVSSPercent
  orVSSPercent_def orVSSPercent_apply trueOptimalVal_le_eevCost orVSS_nonneg orVSSPercent_nonneg
  expectedTotalCost_eq_integral_totalScenarioCost integrable_saaOptimalVal
  integral_saaMeanLB_eq integral_saaVarianceLB_eq integral_saaOptimalVal_le_trueOptimalVal
  eventually_saaFeasibleFirstStageFinset_eq_true_ae_infinitePi
  tendsto_saaOptimalVal_ae_infinitePi eventually_saaOptimalArgmin_subset_ae_infinitePi
  tendsto_measureReal_saaOptimalVal_sub_gt_zero)

end Papers.arxiv_2602_15269
