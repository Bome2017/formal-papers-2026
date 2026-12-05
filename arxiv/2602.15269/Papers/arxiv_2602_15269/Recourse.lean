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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2602_15269.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Second-Stage Recourse Model and Expected Two-Stage Objective

Formalization of the second-stage recourse linear programming model (Section 3.2, Equations
(13)–(19)), expected second-stage and total costs (Equation (1)), and two-stage positive and
negative feasibility witnesses for Arian Andam and Hossein Hashemi Doulabi, *Operating room
planning with pooling downstream beds among specialties: A stochastic programming approach*
(`arXiv:2602.15269v1`), proved under standard Lean axioms.

## Main declarations

- **Occupancy & demand (Section 3.2, Eq. (14))**: `ORPlanningProblem.isOccupying`,
  `ORPlanningProblem.not_isOccupying_of_los_le_zero`, `ORPlanningProblem.newPatientDemand`,
  `ORPlanningProblem.patientDemand`, `ORPlanningProblem.orDuration`.
- **Second-stage LP & recourse (Section 3.2, Eqs. (13)–(19))**:
  `ORPlanningProblem.IsSecondStageFeasible`, `ORPlanningProblem.secondStageObj`,
  `ORPlanningProblem.secondStageObj_nonneg`, `ORPlanningProblem.bddBelow_secondStageObj`,
  `ORPlanningProblem.recourseValue`, `ORPlanningProblem.recourseValue_nonneg`,
  `ORPlanningProblem.recourseValue_le`, `ORPlanningProblem.le_recourseValue`,
  `ORPlanningProblem.recourseValue_eq_of_isMin`, `ORPlanningProblem.totalScenarioCost`,
  `ORPlanningProblem.expectedSecondStageCost`, `ORPlanningProblem.expectedTotalCost`.
- **Witnesses**: `exists_firstAndSecondStage_feasible`,
  `exists_firstStage_infeasible_minRooms`, `exists_secondStage_infeasible_overtime`.

## Source correspondence

- **Section 3.2 (`Operating_room_planning_with_pooling_downstream_beds_among_specialties.tex`,
  lines 496–525)**: `isOccupying`, `not_isOccupying_of_los_le_zero` (line 522),
  `newPatientDemand`, `patientDemand`, `orDuration`, Eq. (13) (`secondStageObj`, `recourseValue`,
  `totalScenarioCost`, `expectedSecondStageCost`, `expectedTotalCost`), Eqs. (14)–(19)
  (`IsSecondStageFeasible`).

## Formalization Notes

None.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2602_15269

namespace ORPlanningProblem

/-! ### Second-stage demand, OR duration, feasibility (Eqs. (14)–(19)), and recourse -/

section Occupying

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)

/-- Occupancy predicate matching Constraint (14): patient `i` operated on day `d'` occupies
downstream unit `h` on day `d` under scenario `ξ` iff
`d' + cumLos ξ i h.1 ≤ d < d' + cumLos ξ i (h.1 + 1)`. -/
def isOccupying (i : ℐ) (d' : 𝒟) (h : Fin H) (d : 𝒟) : Prop :=
  P.dayIndex d' + ξ.cumLos i h.1 ≤ P.dayIndex d ∧
    P.dayIndex d < P.dayIndex d' + ξ.cumLos i (h.1 + 1)

lemma isOccupying_def (i : ℐ) (d' : 𝒟) (h : Fin H) (d : 𝒟) :
    P.isOccupying ξ i d' h d = (P.dayIndex d' + ξ.cumLos i h.1 ≤ P.dayIndex d ∧
      P.dayIndex d < P.dayIndex d' + ξ.cumLos i (h.1 + 1)) := by rfl

@[simp, grind =] lemma isOccupying_iff (i : ℐ) (d' : 𝒟) (h : Fin H) (d : 𝒟) :
    P.isOccupying ξ i d' h d ↔ P.dayIndex d' + ξ.cumLos i h.1 ≤ P.dayIndex d ∧
      P.dayIndex d < P.dayIndex d' + ξ.cumLos i (h.1 + 1) := by rfl

/-- A patient with nonpositive length of stay `ξ.los i h ≤ 0` in unit `h` never occupies `h`
(matching Section 3.2, line 522). -/
theorem not_isOccupying_of_los_le_zero {i : ℐ} {h : Fin H}
    (hlos : ξ.los i h ≤ 0) (d' d : 𝒟) : ¬ P.isOccupying ξ i d' h d := by
  rw [isOccupying_iff, cumLos_val_succ]; rintro ⟨hlo, hhi⟩; linarith

end Occupying

section SecondStageDemand

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)
  (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)

/-- Number of newly operated patients of specialty `s` occupying unit `h` on day `d`. -/
noncomputable def newPatientDemand (s : 𝒮) (h : Fin H) (d : 𝒟) : ℕ :=
  let _ := Classical.propDecidable; ∑ i ∈ P.specialtySurgeries s, ∑ r ∈ P.allowedRooms i,
    ∑ d' ∈ P.allowedDays i, if P.isOccupying ξ i d' h d then d1.x i r d' else 0

lemma newPatientDemand_def (s : 𝒮) (h : Fin H) (d : 𝒟) : P.newPatientDemand d1 ξ s h d =
    let _ := Classical.propDecidable; ∑ i ∈ P.specialtySurgeries s, ∑ r ∈ P.allowedRooms i,
      ∑ d' ∈ P.allowedDays i, if P.isOccupying ξ i d' h d then d1.x i r d' else 0 := by rfl

@[simp, grind =] lemma newPatientDemand_apply (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.newPatientDemand d1 ξ s h d = let _ := Classical.propDecidable
      ∑ i ∈ P.specialtySurgeries s, ∑ r ∈ P.allowedRooms i, ∑ d' ∈ P.allowedDays i,
        if P.isOccupying ξ i d' h d then d1.x i r d' else 0 := by rfl

/-- Total bed demand (existing plus newly operated patients) of specialty `s` in unit `h` on
day `d`. -/
noncomputable def patientDemand (s : 𝒮) (h : Fin H) (d : 𝒟) : ℝ :=
  ξ.existingBeds s h d + (P.newPatientDemand d1 ξ s h d : ℝ)

lemma patientDemand_def (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.patientDemand d1 ξ s h d = ξ.existingBeds s h d + (P.newPatientDemand d1 ξ s h d : ℝ) := by
  rfl

@[simp, grind =] lemma patientDemand_apply (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.patientDemand d1 ξ s h d = ξ.existingBeds s h d + (P.newPatientDemand d1 ξ s h d : ℝ) := by
  rfl

/-- Total surgical duration allocated to operating room `r` on day `d` in scenario `ξ`. -/
noncomputable def orDuration (r : ℛ) (d : 𝒟) : ℝ := let _ := Classical.propDecidable
  ∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then ξ.surgeryDur i * (d1.x i r d : ℝ)
    else 0

lemma orDuration_def (r : ℛ) (d : 𝒟) : P.orDuration d1 ξ r d = let _ := Classical.propDecidable
  ∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then ξ.surgeryDur i * (d1.x i r d : ℝ)
    else 0 := by rfl

@[simp, grind =] lemma orDuration_apply (r : ℛ) (d : 𝒟) : P.orDuration d1 ξ r d =
    let _ := Classical.propDecidable; ∑ i : ℐ, if d ∈ P.allowedDays i ∧
      r ∈ P.allowedRooms i then ξ.surgeryDur i * (d1.x i r d : ℝ) else 0 := by rfl

/-- Canonicalization leaves `newPatientDemand` unchanged. -/
theorem newPatientDemand_canonicalize (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.newPatientDemand (FirstStageDecision.canonicalize P d1) ξ s h d =
      P.newPatientDemand d1 ξ s h d := by
  classical
  simp only [newPatientDemand_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r hr ↦
    Finset.sum_congr rfl fun d' hd' ↦ by simp [hr, hd']

/-- Canonicalization leaves `patientDemand` unchanged. -/
theorem patientDemand_canonicalize (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.patientDemand (FirstStageDecision.canonicalize P d1) ξ s h d =
      P.patientDemand d1 ξ s h d := by
  rw [patientDemand_apply, patientDemand_apply, newPatientDemand_canonicalize]

/-- Canonicalization leaves `orDuration` unchanged. -/
theorem orDuration_canonicalize (r : ℛ) (d : 𝒟) :
    P.orDuration (FirstStageDecision.canonicalize P d1) ξ r d = P.orDuration d1 ξ r d := by
  classical
  simp only [orDuration_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hmem <;> [simp [hmem.2, hmem.1]; rfl]

end SecondStageDemand

section SecondStageFeasible

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] [Fintype 𝒮] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)
  (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H) (d2 : SecondStageDecision 𝒮 𝒟 ℛ H)

/-- Feasibility of a second-stage decision `d2` given first-stage decision `d1` and scenario `ξ`,
encoding Constraints (14)–(19). -/
def IsSecondStageFeasible : Prop :=
  (∀ s h d, P.patientDemand d1 ξ s h d ≤
    (d1.u s h : ℝ) + d2.sharedBeds s h d + d2.surgeBeds s h d) ∧
  (∀ h d, (∑ s : 𝒮, d2.sharedBeds s h d) ≤ (⌊P.sharedFrac h * (P.totalBeds h : ℝ)⌋ : ℝ)) ∧
  (∀ r d, P.orDuration d1 ξ r d ≤ P.regularTime + d2.overtime r d) ∧
  (∀ r d, 0 ≤ d2.overtime r d ∧ d2.overtime r d ≤ P.maxOvertime) ∧
  (∀ s h d, 0 ≤ d2.sharedBeds s h d) ∧
  (∀ s h d, 0 ≤ d2.surgeBeds s h d)

lemma isSecondStageFeasible_def : P.IsSecondStageFeasible d1 ξ d2 =
    ((∀ s h d, P.patientDemand d1 ξ s h d ≤
      (d1.u s h : ℝ) + d2.sharedBeds s h d + d2.surgeBeds s h d) ∧
    (∀ h d, (∑ s : 𝒮, d2.sharedBeds s h d) ≤ (⌊P.sharedFrac h * (P.totalBeds h : ℝ)⌋ : ℝ)) ∧
    (∀ r d, P.orDuration d1 ξ r d ≤ P.regularTime + d2.overtime r d) ∧
    (∀ r d, 0 ≤ d2.overtime r d ∧ d2.overtime r d ≤ P.maxOvertime) ∧
    (∀ s h d, 0 ≤ d2.sharedBeds s h d) ∧
    (∀ s h d, 0 ≤ d2.surgeBeds s h d)) := by rfl

@[simp, grind =] lemma isSecondStageFeasible_iff : P.IsSecondStageFeasible d1 ξ d2 ↔
    ((∀ s h d, P.patientDemand d1 ξ s h d ≤
      (d1.u s h : ℝ) + d2.sharedBeds s h d + d2.surgeBeds s h d) ∧
    (∀ h d, (∑ s : 𝒮, d2.sharedBeds s h d) ≤ (⌊P.sharedFrac h * (P.totalBeds h : ℝ)⌋ : ℝ)) ∧
    (∀ r d, P.orDuration d1 ξ r d ≤ P.regularTime + d2.overtime r d) ∧
    (∀ r d, 0 ≤ d2.overtime r d ∧ d2.overtime r d ≤ P.maxOvertime) ∧
    (∀ s h d, 0 ≤ d2.sharedBeds s h d) ∧
    (∀ s h d, 0 ≤ d2.surgeBeds s h d)) := by rfl

/-- Canonicalization leaves second-stage feasibility unchanged. -/
theorem isSecondStageFeasible_canonicalize :
    P.IsSecondStageFeasible (FirstStageDecision.canonicalize P d1) ξ d2 ↔
      P.IsSecondStageFeasible d1 ξ d2 := by
  simp only [isSecondStageFeasible_iff, patientDemand_canonicalize, orDuration_canonicalize,
    FirstStageDecision.canonicalize_u]

end SecondStageFeasible

section SecondStageObj

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
  (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H) (d2 : SecondStageDecision 𝒮 𝒟 ℛ H)

/-- Second-stage objective cost (Eq. (13)): total surge capacity and OR overtime costs. -/
def secondStageObj : ℝ :=
  (∑ s : 𝒮, ∑ h : Fin H, ∑ d : 𝒟, P.surgeBedCost h * d2.surgeBeds s h d) +
  ∑ d : 𝒟, ∑ r : ℛ, P.overtimeCost * d2.overtime r d

lemma secondStageObj_def : P.secondStageObj d2 =
    (∑ s : 𝒮, ∑ h : Fin H, ∑ d : 𝒟, P.surgeBedCost h * d2.surgeBeds s h d) +
    ∑ d : 𝒟, ∑ r : ℛ, P.overtimeCost * d2.overtime r d := by rfl

@[simp, grind =] lemma secondStageObj_apply : P.secondStageObj d2 =
    (∑ s : 𝒮, ∑ h : Fin H, ∑ d : 𝒟, P.surgeBedCost h * d2.surgeBeds s h d) +
    ∑ d : 𝒟, ∑ r : ℛ, P.overtimeCost * d2.overtime r d := by rfl

end SecondStageObj

section Recourse

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
  (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- When surge bed costs and overtime cost are nonnegative, every second-stage feasible decision
has nonnegative objective value. -/
theorem secondStageObj_nonneg {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H}
    {d2 : SecondStageDecision 𝒮 𝒟 ℛ H} (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) (hd2 : P.IsSecondStageFeasible d1 ξ d2) :
    0 ≤ P.secondStageObj d2 := by
  rcases (isSecondStageFeasible_iff P d1 ξ d2).mp hd2 with ⟨_, _, _, h17, _, h19⟩
  rw [secondStageObj_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun h _ ↦
      Finset.sum_nonneg fun d _ ↦ mul_nonneg (hbed h) (h19 s h d))
    (Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg hot (h17 r d).1)

section RecoursePointwise

variable (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)

/-- Under nonnegative surge bed and overtime costs, feasible second-stage objective values are
bounded below by `0`. -/
theorem bddBelow_secondStageObj (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost) :
    BddBelow ((fun d2 ↦ P.secondStageObj d2) '' {d2 | P.IsSecondStageFeasible d1 ξ d2}) :=
  ⟨0, by rintro y ⟨d2, hd2, rfl⟩; exact P.secondStageObj_nonneg hbed hot hd2⟩

/-- Optimal second-stage recourse value `Q(x, x', y, z, u, \omega)` defined as the infimum of
`P.secondStageObj d2` over all feasible second-stage decisions `d2`. -/
noncomputable def recourseValue : ℝ :=
  sInf ((fun d2 ↦ P.secondStageObj d2) '' {d2 | P.IsSecondStageFeasible d1 ξ d2})

lemma recourseValue_def : P.recourseValue d1 ξ =
    sInf ((fun d2 ↦ P.secondStageObj d2) '' {d2 | P.IsSecondStageFeasible d1 ξ d2}) := by rfl

@[simp, grind =] lemma recourseValue_apply : P.recourseValue d1 ξ =
    sInf ((fun d2 ↦ P.secondStageObj d2) '' {d2 | P.IsSecondStageFeasible d1 ξ d2}) := by rfl

/-- When surge bed costs and overtime cost are nonnegative and second-stage feasibility is
inhabited, the recourse value is nonnegative. -/
theorem recourseValue_nonneg (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost)
    (hne : ∃ d2, P.IsSecondStageFeasible d1 ξ d2) :
    0 ≤ P.recourseValue d1 ξ := by
  obtain ⟨d2₀, hd2₀⟩ := hne
  rw [recourseValue_apply]
  exact le_csInf ⟨P.secondStageObj d2₀, d2₀, hd2₀, rfl⟩
    (by rintro y ⟨d2, hd2, rfl⟩; exact P.secondStageObj_nonneg hbed hot hd2)

/-- Canonicalization leaves the recourse value unchanged. -/
theorem recourseValue_canonicalize :
    P.recourseValue (FirstStageDecision.canonicalize P d1) ξ = P.recourseValue d1 ξ := by
  simp only [recourseValue_apply, isSecondStageFeasible_canonicalize]

/-- Total cost for a fixed first-stage decision `d1` under realized scenario `ξ`. -/
noncomputable def totalScenarioCost : ℝ := P.firstStageCost d1 + P.recourseValue d1 ξ

lemma totalScenarioCost_def :
    P.totalScenarioCost d1 ξ = P.firstStageCost d1 + P.recourseValue d1 ξ := by rfl

@[simp, grind =] lemma totalScenarioCost_apply :
    P.totalScenarioCost d1 ξ = P.firstStageCost d1 + P.recourseValue d1 ξ := by rfl

/-- Canonicalization leaves total scenario cost unchanged. -/
theorem totalScenarioCost_canonicalize :
    P.totalScenarioCost (FirstStageDecision.canonicalize P d1) ξ = P.totalScenarioCost d1 ξ := by
  rw [totalScenarioCost_apply, totalScenarioCost_apply, firstStageCost_canonicalize,
    recourseValue_canonicalize]

end RecoursePointwise

/-- Upper bound on the recourse value from any feasible second-stage decision `d2`, under
nonnegative surge bed and overtime costs. -/
theorem recourseValue_le {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H}
    {d2 : SecondStageDecision 𝒮 𝒟 ℛ H} (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) (hd2 : P.IsSecondStageFeasible d1 ξ d2) :
    P.recourseValue d1 ξ ≤ P.secondStageObj d2 := by
  rw [recourseValue_apply]
  exact csInf_le (P.bddBelow_secondStageObj d1 ξ hbed hot) ⟨d2, hd2, rfl⟩

/-- Lower bound on the recourse value from a uniform lower bound across all feasible second-stage
decisions, assuming second-stage feasibility is inhabited. -/
theorem le_recourseValue {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H} {c : ℝ}
    (hne : ∃ d2, P.IsSecondStageFeasible d1 ξ d2)
    (hle : ∀ d2, P.IsSecondStageFeasible d1 ξ d2 → c ≤ P.secondStageObj d2) :
    c ≤ P.recourseValue d1 ξ := by
  obtain ⟨d2₀, hd2₀⟩ := hne
  rw [recourseValue_apply]
  exact le_csInf ⟨P.secondStageObj d2₀, d2₀, hd2₀, rfl⟩
    (by rintro y ⟨d2, hd2, rfl⟩; exact hle d2 hd2)

/-- If `d2` is feasible and minimizes `P.secondStageObj` over all feasible second-stage decisions,
then `P.recourseValue d1 ξ = P.secondStageObj d2`. -/
theorem recourseValue_eq_of_isMin {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H}
    {d2 : SecondStageDecision 𝒮 𝒟 ℛ H} (hd2 : P.IsSecondStageFeasible d1 ξ d2)
    (hmin : ∀ d2', P.IsSecondStageFeasible d1 ξ d2' → P.secondStageObj d2 ≤ P.secondStageObj d2') :
    P.recourseValue d1 ξ = P.secondStageObj d2 := by
  refine le_antisymm ?_ (P.le_recourseValue ⟨d2, hd2⟩ hmin)
  rw [recourseValue_apply]
  exact csInf_le ⟨P.secondStageObj d2, by rintro _ ⟨d2', hd2', rfl⟩; exact hmin d2' hd2'⟩
    ⟨d2, hd2, rfl⟩

section ExpectedCost

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
  (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)

/-- Expected second-stage recourse cost `Q(x, x', y, z, u) = E_{\omega}[Q(..., \xi(\omega))]`
with respect to a measure `μ` on scenario space `Ω`. -/
noncomputable def expectedSecondStageCost : ℝ := ∫ ω, P.recourseValue d1 (ξRV ω) ∂μ

lemma expectedSecondStageCost_def :
    P.expectedSecondStageCost μ ξRV d1 = ∫ ω, P.recourseValue d1 (ξRV ω) ∂μ := by rfl

@[simp, grind =] lemma expectedSecondStageCost_apply :
    P.expectedSecondStageCost μ ξRV d1 = ∫ ω, P.recourseValue d1 (ξRV ω) ∂μ := by rfl

/-- Canonicalization leaves expected second-stage cost unchanged. -/
theorem expectedSecondStageCost_canonicalize : P.expectedSecondStageCost μ ξRV
    (FirstStageDecision.canonicalize P d1) = P.expectedSecondStageCost μ ξRV d1 := by
  simp only [expectedSecondStageCost_apply, recourseValue_canonicalize]

/-- Full two-stage objective (Eq. (1)): first-stage cost plus expected second-stage recourse
cost. -/
noncomputable def expectedTotalCost : ℝ := P.firstStageCost d1 + P.expectedSecondStageCost μ ξRV d1

lemma expectedTotalCost_def :
    P.expectedTotalCost μ ξRV d1 = P.firstStageCost d1 + P.expectedSecondStageCost μ ξRV d1 := by
  rfl

@[simp, grind =] lemma expectedTotalCost_apply :
    P.expectedTotalCost μ ξRV d1 = P.firstStageCost d1 + P.expectedSecondStageCost μ ξRV d1 := by
  rfl

/-- Canonicalization leaves expected total cost unchanged. -/
theorem expectedTotalCost_canonicalize : P.expectedTotalCost μ ξRV
    (FirstStageDecision.canonicalize P d1) = P.expectedTotalCost μ ξRV d1 := by
  rw [expectedTotalCost_apply, expectedTotalCost_apply, firstStageCost_canonicalize,
    expectedSecondStageCost_canonicalize]

end ExpectedCost

end Recourse

end ORPlanningProblem

export ORPlanningProblem (isOccupying isOccupying_def isOccupying_iff
  not_isOccupying_of_los_le_zero newPatientDemand newPatientDemand_def newPatientDemand_apply
  newPatientDemand_canonicalize patientDemand patientDemand_def patientDemand_apply
  patientDemand_canonicalize orDuration orDuration_def orDuration_apply orDuration_canonicalize
  IsSecondStageFeasible isSecondStageFeasible_def isSecondStageFeasible_iff
  isSecondStageFeasible_canonicalize secondStageObj secondStageObj_def secondStageObj_apply
  secondStageObj_nonneg bddBelow_secondStageObj recourseValue recourseValue_def recourseValue_apply
  recourseValue_nonneg recourseValue_le le_recourseValue recourseValue_eq_of_isMin
  recourseValue_canonicalize totalScenarioCost totalScenarioCost_def totalScenarioCost_apply
  totalScenarioCost_canonicalize expectedSecondStageCost expectedSecondStageCost_def
  expectedSecondStageCost_apply expectedSecondStageCost_canonicalize expectedTotalCost
  expectedTotalCost_def expectedTotalCost_apply expectedTotalCost_canonicalize)

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def witnessProblem : ORPlanningProblem (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2 :=
  { mandatory := {0}, allowedDays := fun i ↦ if i = 0 then {0, 1} else {1}
    allowedRooms := fun i ↦ if i = 0 then {0} else {0, 1}, totalBeds := ![3, 4]
    sharedFrac := ![1 / 2, 1 / 2], dailyWaitCost := ![100, 150], earliestDay := ![0, 0]
    dayIndex := fun d ↦ (d.1 : ℝ), specialtyOf := fun i ↦ i, postponeCost := ![1500, 1200]
    orOpenCost := 400, minRooms := ![1, 0], maxRooms := ![2, 2], surgeBedCost := ![110, 60]
    overtimeCost := 12, regularTime := 480, maxOvertime := 180 }

private def witnessScenario : Scenario (Fin 2) (Fin 2) (Fin 2) 2 :=
  { surgeryDur := ![500, 120], los := ![![1, 1], ![0, 2]]
    existingBeds := fun s h d ↦ if s = 0 ∧ h = 0 ∧ d = 0 then 2 else 0 }

private def witnessD1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2 :=
  { x := fun i r d ↦ if i = 0 ∧ r = 0 ∧ d = 0 then 1 else 0
    xPostpone := fun i ↦ if i = 1 then 1 else 0, y := fun r d ↦ if r = 0 ∧ d = 0 then 1 else 0
    z := fun s r d ↦ if s = 0 ∧ r = 0 ∧ d = 0 then 1 else 0, u := ![![1, 1], ![1, 1]] }

private def witnessD2 : SecondStageDecision (Fin 2) (Fin 2) (Fin 2) 2 :=
  { overtime := fun r d ↦ if r = 0 ∧ d = 0 then 20 else 0
    sharedBeds := fun s h d ↦ if s = 0 ∧ h = 0 ∧ d = 0 then 1 else 0
    surgeBeds := fun s h d ↦ if s = 0 ∧ h = 0 ∧ d = 0 then 1 else 0 }

/-- Joint non-vacuity witness: a non-degenerate 2-specialty, 2-surgery, 2-day, 2-room, 2-unit
instance with fractional pooling (`sharedFrac = 1 / 2`, `totalBeds = ![3, 4]`), nonnegative
integral scenario, canonical first-stage feasibility, and second-stage feasibility with strictly
positive first-stage and recourse costs. -/
theorem exists_firstAndSecondStage_feasible :
    ∃ (P : ORPlanningProblem (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2)
      (ξ : Scenario (Fin 2) (Fin 2) (Fin 2) 2)
      (d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2)
      (d2 : SecondStageDecision (Fin 2) (Fin 2) (Fin 2) 2),
      ξ.IsNonnegIntegralScenario ∧ P.IsFirstStageFeasible d1 ∧ P.IsCanonicalFirstStage d1 ∧
        P.IsSecondStageFeasible d1 ξ d2 ∧ 0 < P.firstStageCost d1 ∧ 0 < P.secondStageObj d2 := by
  have hscen : witnessScenario.IsNonnegIntegralScenario := by
    rw [isNonnegIntegralScenario_iff]
    intro s h d
    by_cases hs : s = 0 ∧ h = 0 ∧ d = 0 <;>
      [exact ⟨2, by simp [witnessScenario, hs]⟩; exact ⟨0, by simp [witnessScenario, hs]⟩]
  have hceil : ∀ h : Fin 2, ⌈(1 - witnessProblem.sharedFrac h) * (witnessProblem.totalBeds h : ℝ)⌉
      = 2 := fun h ↦ by fin_cases h <;> rw [Int.ceil_eq_iff] <;> simp [witnessProblem] <;> norm_num
  have hf1 : witnessProblem.IsFirstStageFeasible witnessD1 := by
    rw [isFirstStageFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; obtain rfl : i = 0 := Finset.mem_singleton.mp hi
      simp only [witnessProblem, witnessD1, Fin.isValue, ↓reduceIte]; decide
    · intro i hi; have hne : i ≠ 0 := by simpa [witnessProblem] using hi
      have hi1 : i = 1 := by omega
      subst hi1; simp only [witnessProblem, witnessD1, Fin.isValue]; decide
    · intro r d; fin_cases r <;> fin_cases d <;> simp [witnessD1]
    · intro i r hr d hd; fin_cases i <;> fin_cases r <;> fin_cases d <;>
        simp [witnessProblem, witnessD1] at hr hd ⊢
    · intro s; fin_cases s <;> (simp only [witnessProblem, witnessD1]; decide)
    · intro h; rw [hceil h]; fin_cases h <;> simp [witnessD1] <;> norm_num
    · intro i r hr d hd; fin_cases i <;> fin_cases r <;> fin_cases d <;> simp [witnessD1]
    · intro i hi; fin_cases i <;> simp [witnessD1]
    · intro r d; fin_cases r <;> fin_cases d <;> simp [witnessD1]
    · intro s r d; fin_cases s <;> fin_cases r <;> fin_cases d <;> simp [witnessD1]
  have hcan : witnessProblem.IsCanonicalFirstStage witnessD1 := by
    rw [isCanonicalFirstStage_iff]
    refine ⟨fun i r d hnot ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> fin_cases r <;> fin_cases d <;> simp [witnessProblem, witnessD1] at hnot ⊢
    · obtain rfl : i = 0 := Finset.mem_singleton.mp hi; simp [witnessD1]
  have hspec : ∀ s : Fin 2, witnessProblem.specialtySurgeries s = {s} := fun s ↦ by
    ext i; fin_cases s <;> fin_cases i <;> simp [witnessProblem]
  have hfloor : ∀ h : Fin 2, ⌊witnessProblem.sharedFrac h * (witnessProblem.totalBeds h : ℝ)⌋ =
      if h = 0 then 1 else 2 := fun h ↦ by
    fin_cases h <;> rw [Int.floor_eq_iff] <;> simp [witnessProblem] <;> norm_num
  have hf2 : witnessProblem.IsSecondStageFeasible witnessD1 witnessScenario witnessD2 := by
    rw [isSecondStageFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s h d; fin_cases s <;> simp only [patientDemand_apply, newPatientDemand_apply, hspec]
      · (fin_cases h <;> fin_cases d <;> simp [isOccupying_iff, cumLos_def, witnessProblem,
          witnessScenario, witnessD1, witnessD2, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)])
        all_goals norm_num
      · fin_cases h <;> fin_cases d <;>
          simp [isOccupying_iff, cumLos_def, witnessProblem, witnessScenario, witnessD1, witnessD2]
    · intro h d; rw [hfloor h]; fin_cases h <;> fin_cases d <;> simp [witnessD2]
    · intro r d; fin_cases r <;> fin_cases d <;>
        simp [orDuration_apply, witnessProblem, witnessScenario, witnessD1, witnessD2]
      norm_num
    all_goals (intros; dsimp [witnessProblem, witnessD2]; split_ifs <;> norm_num)
  have hcost1 : 0 < witnessProblem.firstStageCost witnessD1 := by
    simp [firstStageCost_apply, waitingCost_apply, witnessProblem, witnessD1,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num
  have hcost2 : 0 < witnessProblem.secondStageObj witnessD2 := by
    simp [secondStageObj_apply, witnessProblem, witnessD2]; norm_num
  exact ⟨witnessProblem, witnessScenario, witnessD1, witnessD2,
    hscen, hf1, hcan, hf2, hcost1, hcost2⟩

/-- Negative feasibility witness: allocating zero rooms to specialty `0` violates Constraint (6)
when `minRooms 0 = 1`. -/
theorem exists_firstStage_infeasible_minRooms :
    ∃ (P : ORPlanningProblem (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2)
      (d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2), ¬ P.IsFirstStageFeasible d1 :=
  ⟨witnessProblem, { witnessD1 with z := fun _ _ _ ↦ 0 }, fun hf ↦ by
    have h6 := ((isFirstStageFeasible_iff _ _).mp hf).2.2.2.2.1 0
    simp [witnessProblem] at h6⟩

/-- Negative feasibility witness: exceeding maximum allowed overtime `O^{max}` violates
Constraint (17). -/
theorem exists_secondStage_infeasible_overtime :
    ∃ (P : ORPlanningProblem (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2)
      (ξ : Scenario (Fin 2) (Fin 2) (Fin 2) 2)
      (d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2)
      (d2 : SecondStageDecision (Fin 2) (Fin 2) (Fin 2) 2), ¬ P.IsSecondStageFeasible d1 ξ d2 :=
  ⟨witnessProblem, witnessScenario, witnessD1, { witnessD2 with overtime := fun _ _ ↦ 200 },
    fun hf ↦ by
      have h17 := (((isSecondStageFeasible_iff _ _ _ _).mp hf).2.2.2.1 0 0).2
      norm_num [witnessProblem] at h17⟩

end Witnesses

end Papers.arxiv_2602_15269
