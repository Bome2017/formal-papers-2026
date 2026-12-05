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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fintype.Prod

/-!
# Problem Parameters, Scenarios, and First-Stage Model

Formalization of the static hospital parameters, stochastic scenario vectors, decision structures,
and first-stage mixed-integer programming model (Section 3.1, Equations (1)–(12)) of Arian Andam
and Hossein Hashemi Doulabi, *Operating room planning with pooling downstream beds among
specialties: A stochastic programming approach* (`arXiv:2602.15269v1`), proved under standard Lean
axioms.

## Main declarations

- **Parameters & scenarios**: `ORPlanningProblem`, `Scenario`, `Scenario.IsIntegralScenario`,
  `Scenario.IsNonnegIntegralScenario`, `Scenario.IsNonnegIntegralScenario.isIntegralScenario`,
  `Scenario.cumLos`, `Scenario.cumLos_zero`, `Scenario.cumLos_succ`, `Scenario.cumLos_val_succ`.
- **Decision structures**: `FirstStageDecision`, `SecondStageDecision`,
  `FirstStageDecision.canonicalize`.
- **First-stage model (Section 3.1, Eqs. (1)–(12))**: `ORPlanningProblem.waitingCost`,
  `ORPlanningProblem.optional`, `ORPlanningProblem.disjoint_mandatory_optional`,
  `ORPlanningProblem.mandatory_union_optional`, `ORPlanningProblem.specialtySurgeries`,
  `ORPlanningProblem.firstStageCost`, `ORPlanningProblem.firstStageCost_canonicalize`,
  `ORPlanningProblem.IsFirstStageFeasible`, `ORPlanningProblem.IsCanonicalFirstStage`,
  `ORPlanningProblem.isFirstStageFeasible_canonicalize`,
  `ORPlanningProblem.isCanonicalFirstStage_canonicalize`,
  `ORPlanningProblem.feasibleFirstStageSet`, `ORPlanningProblem.finite_feasibleFirstStageSet`,
  `ORPlanningProblem.feasibleFirstStageFinset`,
  `ORPlanningProblem.mem_feasibleFirstStageFinset_iff`.

## Source correspondence

- **Section 3.1 (`Operating_room_planning_with_pooling_downstream_beds_among_specialties.tex`,
  lines 354–443)**: `ORPlanningProblem`, `optional`, `waitingCost`, `FirstStageDecision`,
  `IsCanonicalFirstStage`, `FirstStageDecision.canonicalize`, Eq. (1) (`firstStageCost`),
  Eqs. (2)–(12) (`IsFirstStageFeasible`), `feasibleFirstStageFinset`.
- **Section 3.2 (lines 452–493)**: `specialtySurgeries`, `Scenario`, `cumLos`,
  `SecondStageDecision`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_15269

/-! ### Problem specification, scenarios, and decision structures -/

/-- Static parameters and resource sets of the two-stage operating room planning problem with
downstream bed pooling across `H` sequential recovery units (`Fin H`). -/
@[ext]
structure ORPlanningProblem (ℐ 𝒮 𝒟 ℛ : Type*) (H : ℕ) where
  /-- Mandatory surgeries (`\mathcal{I}_1`) whose latest surgery day lies in the horizon. -/
  mandatory : Finset ℐ
  /-- Allowed surgery days (`\mathcal{D}_i`) within the time window of surgery `i`. -/
  allowedDays : ℐ → Finset 𝒟
  /-- Allowed operating rooms (`\mathcal{R}_i`) equipped for surgery `i`. -/
  allowedRooms : ℐ → Finset ℛ
  /-- Total bed capacity (`M_h`) in downstream recovery unit `h`. -/
  totalBeds : Fin H → ℕ
  /-- Fraction of beds (`\alpha_h^{shared}`) in downstream unit `h` pooled across specialties. -/
  sharedFrac : Fin H → ℝ
  /-- Daily waiting cost (`\alpha_i^{waiting}`) incurred by patient `i`. -/
  dailyWaitCost : ℐ → ℝ
  /-- Earliest feasible day (`e_i`) in the time window of surgery `i`. -/
  earliestDay : ℐ → ℝ
  /-- Numeric time index associated with planning day `d`. -/
  dayIndex : 𝒟 → ℝ
  /-- Surgical specialty (`s_i`) to which surgery `i` belongs. -/
  specialtyOf : ℐ → 𝒮
  /-- Cost (`c_i^{postpone}`) of postponing optional surgery `i` to the next horizon. -/
  postponeCost : ℐ → ℝ
  /-- Fixed cost (`c^{OR}`) of opening an operating room on a day. -/
  orOpenCost : ℝ
  /-- Minimum total operating room blocks (`A_s^{\min}`) allocated to specialty `s`. -/
  minRooms : 𝒮 → ℕ
  /-- Maximum total operating room blocks (`A_s^{\max}`) allocated to specialty `s`. -/
  maxRooms : 𝒮 → ℕ
  /-- Per-unit daily surge capacity cost (`c_h^{bed}`) in downstream unit `h`. -/
  surgeBedCost : Fin H → ℝ
  /-- Per-minute operating room overtime cost (`c^{overtime}`). -/
  overtimeCost : ℝ
  /-- Regular daily available time (`A`) in each opened operating room. -/
  regularTime : ℝ
  /-- Maximum allowed daily overtime (`O^{max}`) in each operating room. -/
  maxOvertime : ℝ

/-- A realization of uncertain surgical durations, downstream lengths of stay, and existing
downstream bed occupancy carried over from the previous planning horizon. -/
@[ext]
structure Scenario (ℐ 𝒮 𝒟 : Type*) (H : ℕ) where
  /-- Realized surgical duration (`t_{i\omega}`) of surgery `i`. -/
  surgeryDur : ℐ → ℝ
  /-- Realized length of stay (`l_{ih\omega}`) of patient `i` in downstream unit `h`. -/
  los : ℐ → Fin H → ℝ
  /-- Existing bed occupancy (`b_{shd\omega}`) for specialty `s` in unit `h` on day `d`. -/
  existingBeds : 𝒮 → Fin H → 𝒟 → ℝ

namespace Scenario

variable {ℐ 𝒮 𝒟 : Type*} {H : ℕ} (ξ : Scenario ℐ 𝒮 𝒟 H)

/-- A scenario is integral if existing bed occupancies `ξ.existingBeds s h d` are integers. -/
def IsIntegralScenario : Prop := ∀ s h d, ∃ n : ℤ, ξ.existingBeds s h d = n

lemma isIntegralScenario_def :
    ξ.IsIntegralScenario = ∀ s h d, ∃ n : ℤ, ξ.existingBeds s h d = n := by rfl

@[simp, grind =] lemma isIntegralScenario_iff :
    ξ.IsIntegralScenario ↔ ∀ s h d, ∃ n : ℤ, ξ.existingBeds s h d = n := by rfl

/-- A scenario is nonnegative integral if existing bed occupancies `ξ.existingBeds s h d` are
natural numbers. -/
def IsNonnegIntegralScenario : Prop := ∀ s h d, ∃ n : ℕ, ξ.existingBeds s h d = n

lemma isNonnegIntegralScenario_def :
    ξ.IsNonnegIntegralScenario = ∀ s h d, ∃ n : ℕ, ξ.existingBeds s h d = n := by rfl

@[simp, grind =] lemma isNonnegIntegralScenario_iff :
    ξ.IsNonnegIntegralScenario ↔ ∀ s h d, ∃ n : ℕ, ξ.existingBeds s h d = n := by rfl

/-- Every nonnegative integral scenario is an integral scenario. -/
theorem IsNonnegIntegralScenario.isIntegralScenario {ξ : Scenario ℐ 𝒮 𝒟 H}
    (hξ : ξ.IsNonnegIntegralScenario) : ξ.IsIntegralScenario := by
  rw [isIntegralScenario_iff]
  rw [isNonnegIntegralScenario_iff] at hξ
  intro s h d
  obtain ⟨n, hn⟩ := hξ s h d
  exact ⟨(n : ℤ), by simpa using hn⟩

/-- Cumulative length of stay `∑_{h' < h} l_{ih'\omega}` of patient `i` through the first `h`
downstream recovery units. -/
def cumLos (i : ℐ) (h : ℕ) : ℝ := ∑ h' : Fin H, if h'.1 < h then ξ.los i h' else 0

lemma cumLos_def (i : ℐ) (h : ℕ) :
    ξ.cumLos i h = ∑ h' : Fin H, if h'.1 < h then ξ.los i h' else 0 := by rfl

@[simp, grind =] theorem cumLos_zero (i : ℐ) : ξ.cumLos i 0 = 0 := by simp [cumLos_def]

@[simp, grind =] theorem cumLos_succ (i : ℐ) (k : ℕ) :
    ξ.cumLos i (k + 1) = ξ.cumLos i k + if hk : k < H then ξ.los i ⟨k, hk⟩ else 0 := by
  have hsingle : (if hk : k < H then ξ.los i ⟨k, hk⟩ else 0) =
      ∑ h' : Fin H, if h'.1 = k then ξ.los i h' else 0 := by
    by_cases hk : k < H
    · rw [dite_eq_left hk]
      have hval : (if (⟨k, hk⟩ : Fin H).1 = k then ξ.los i ⟨k, hk⟩ else 0) = ξ.los i ⟨k, hk⟩ :=
        ite_eq_left rfl
      rw [← hval]
      exact (Finset.sum_eq_single (⟨k, hk⟩ : Fin H)
        (fun b _ hb ↦ ite_eq_right fun heq ↦ hb (Fin.ext heq))
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)).symm
    · rw [dite_eq_right (fun hlt ↦ (hk hlt).elim)]; symm
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun (heq : b.1 = k) ↦ hk (heq ▸ b.2)
  rw [cumLos_def, cumLos_def, hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  by_cases hlt : h'.1 < k
  · simp [hlt, Nat.lt_succ_of_lt hlt, Nat.ne_of_lt hlt]
  · by_cases heq : h'.1 = k <;> [simp [heq]; simp [hlt, heq, show ¬ h'.1 < k + 1 by omega]]

/-- For an in-bounds unit `h : Fin H`, `ξ.cumLos i (h.1 + 1) = ξ.cumLos i h.1 + ξ.los i h`. -/
theorem cumLos_val_succ (i : ℐ) (h : Fin H) :
    ξ.cumLos i (h.1 + 1) = ξ.cumLos i h.1 + ξ.los i h := by
  rw [cumLos_succ]
  simp [h.2]

end Scenario

export Scenario (IsIntegralScenario isIntegralScenario_def isIntegralScenario_iff
  IsNonnegIntegralScenario isNonnegIntegralScenario_def isNonnegIntegralScenario_iff cumLos
  cumLos_def cumLos_zero cumLos_succ cumLos_val_succ)

/-- First-stage decision vector `(x, x', y, z, u)` deciding surgery room/day assignments,
postponements, operating room openings, specialty-room blocks, and non-shared downstream beds. -/
@[ext]
structure FirstStageDecision (ℐ 𝒮 𝒟 ℛ : Type*) (H : ℕ) where
  /-- `x_{ird}` equals `1` if surgery `i` is assigned to operating room `r` on day `d`. -/
  x : ℐ → ℛ → 𝒟 → ℕ
  /-- `x'_i` equals `1` if optional surgery `i` is postponed to the next planning horizon. -/
  xPostpone : ℐ → ℕ
  /-- `y_{rd}` equals `1` if operating room `r` is opened on day `d`. -/
  y : ℛ → 𝒟 → ℕ
  /-- `z_{srd}` equals `1` if operating room `r` on day `d` is assigned to specialty `s`. -/
  z : 𝒮 → ℛ → 𝒟 → ℕ
  /-- Number `u_{sh}` of non-shared beds in downstream unit `h` allocated to specialty `s`. -/
  u : 𝒮 → Fin H → ℕ

/-- Second-stage recourse decision vector `(o, q, v)` deciding operating room overtime,
allocated shared downstream beds, and surge capacity usage in a realized scenario. -/
@[ext]
structure SecondStageDecision (𝒮 𝒟 ℛ : Type*) (H : ℕ) where
  /-- Operating room overtime (`o_{rd\omega}`) in room `r` on day `d`. -/
  overtime : ℛ → 𝒟 → ℝ
  /-- Shared beds (`q_{shd\omega}`) in unit `h` assigned to specialty `s` on day `d`. -/
  sharedBeds : 𝒮 → Fin H → 𝒟 → ℝ
  /-- Surge capacity (`v_{shd\omega}`) used by specialty `s` in unit `h` on day `d`. -/
  surgeBeds : 𝒮 → Fin H → 𝒟 → ℝ

namespace FirstStageDecision

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)
  (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)

/-- Projects a first-stage decision onto the canonical support by zeroing `x` outside
`(P.allowedRooms i, P.allowedDays i)` and `xPostpone` on mandatory surgeries. -/
noncomputable def canonicalize : FirstStageDecision ℐ 𝒮 𝒟 ℛ H :=
  let _ := Classical.propDecidable
  { x := fun i r d ↦ if r ∈ P.allowedRooms i ∧ d ∈ P.allowedDays i then d1.x i r d else 0
    xPostpone := fun i ↦ if i ∈ P.mandatory then 0 else d1.xPostpone i
    y := d1.y, z := d1.z, u := d1.u }

lemma canonicalize_def : FirstStageDecision.canonicalize P d1 =
    let _ := Classical.propDecidable
    { x := fun i r d ↦ if r ∈ P.allowedRooms i ∧ d ∈ P.allowedDays i then d1.x i r d else 0
      xPostpone := fun i ↦ if i ∈ P.mandatory then 0 else d1.xPostpone i
      y := d1.y, z := d1.z, u := d1.u } := by rfl

@[simp, grind =] lemma canonicalize_x (i : ℐ) (r : ℛ) (d : 𝒟) :
    (FirstStageDecision.canonicalize P d1).x i r d =
      let _ := Classical.propDecidable
      if r ∈ P.allowedRooms i ∧ d ∈ P.allowedDays i then d1.x i r d else 0 := by rfl

@[simp, grind =] lemma canonicalize_xPostpone (i : ℐ) :
    (FirstStageDecision.canonicalize P d1).xPostpone i =
      let _ := Classical.propDecidable
      if i ∈ P.mandatory then 0 else d1.xPostpone i := by rfl

@[simp, grind =] lemma canonicalize_y : (FirstStageDecision.canonicalize P d1).y = d1.y := by rfl
@[simp, grind =] lemma canonicalize_z : (FirstStageDecision.canonicalize P d1).z = d1.z := by rfl
@[simp, grind =] lemma canonicalize_u : (FirstStageDecision.canonicalize P d1).u = d1.u := by rfl

end FirstStageDecision

namespace ORPlanningProblem

section WaitingCost

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Pre-computed waiting cost `c_{id}^{waiting} = \alpha_i^{waiting} (d - e_i)` for performing
surgery `i` on day `d`. -/
def waitingCost (i : ℐ) (d : 𝒟) : ℝ := P.dailyWaitCost i * (P.dayIndex d - P.earliestDay i)

lemma waitingCost_def (i : ℐ) (d : 𝒟) :
    P.waitingCost i d = P.dailyWaitCost i * (P.dayIndex d - P.earliestDay i) := by rfl

@[simp, grind =] lemma waitingCost_apply (i : ℐ) (d : 𝒟) :
    P.waitingCost i d = P.dailyWaitCost i * (P.dayIndex d - P.earliestDay i) := by rfl

/-- Canonical support condition on a first-stage decision: `x` vanishes outside allowed rooms and
days, and `xPostpone` vanishes on mandatory surgeries. -/
def IsCanonicalFirstStage (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : Prop :=
  (∀ i r d, r ∉ P.allowedRooms i ∨ d ∉ P.allowedDays i → d1.x i r d = 0) ∧
    ∀ i, i ∈ P.mandatory → d1.xPostpone i = 0

lemma isCanonicalFirstStage_def (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.IsCanonicalFirstStage d1 = ((∀ i r d, r ∉ P.allowedRooms i ∨ d ∉ P.allowedDays i →
      d1.x i r d = 0) ∧ ∀ i, i ∈ P.mandatory → d1.xPostpone i = 0) := by rfl

@[simp, grind =] lemma isCanonicalFirstStage_iff (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.IsCanonicalFirstStage d1 ↔ (∀ i r d, r ∉ P.allowedRooms i ∨ d ∉ P.allowedDays i →
      d1.x i r d = 0) ∧ ∀ i, i ∈ P.mandatory → d1.xPostpone i = 0 := by rfl

/-- Canonicalization always produces a canonical first-stage decision. -/
theorem isCanonicalFirstStage_canonicalize (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.IsCanonicalFirstStage (FirstStageDecision.canonicalize P d1) := by
  classical
  rw [isCanonicalFirstStage_iff]
  refine ⟨fun i r d hnot ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [FirstStageDecision.canonicalize_x]
    split_ifs with hmem
    · exact (hnot.elim (fun h ↦ h hmem.1) (fun h ↦ h hmem.2)).elim
    · rfl
  · simp [hi]

end WaitingCost

section HelperSets

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- The set of optional surgeries (`\mathcal{I}_2 = \mathcal{I} \setminus \mathcal{I}_1`). -/
noncomputable def optional : Finset ℐ :=
  let _ := Classical.propDecidable; Finset.univ.filter fun i ↦ i ∉ P.mandatory

lemma optional_def : P.optional =
    let _ := Classical.propDecidable; Finset.univ.filter fun i ↦ i ∉ P.mandatory := by rfl

@[simp, grind =] lemma mem_optional_iff (i : ℐ) : i ∈ P.optional ↔ i ∉ P.mandatory := by
  classical
  simp [optional_def]

/-- Mandatory and optional surgery sets are disjoint. -/
theorem disjoint_mandatory_optional : Disjoint P.mandatory P.optional := by
  rw [Finset.disjoint_left]; intro i hi hopt; exact (mem_optional_iff P i).mp hopt hi

/-- Mandatory and optional surgeries form a disjoint partition of all surgeries `Finset.univ`. -/
theorem mandatory_union_optional :
    P.mandatory.disjUnion P.optional P.disjoint_mandatory_optional = Finset.univ := by
  ext i; simp only [Finset.mem_disjUnion, mem_optional_iff, Finset.mem_univ, iff_true]
  exact em (i ∈ P.mandatory)

/-- The set of surgeries (`\mathcal{I}_s`) belonging to specialty `s`. -/
noncomputable def specialtySurgeries (s : 𝒮) : Finset ℐ :=
  let _ := Classical.propDecidable; Finset.univ.filter fun i ↦ P.specialtyOf i = s

lemma specialtySurgeries_def (s : 𝒮) : P.specialtySurgeries s =
    let _ := Classical.propDecidable; Finset.univ.filter fun i ↦ P.specialtyOf i = s := by rfl

@[simp, grind =] lemma mem_specialtySurgeries_iff (s : 𝒮) (i : ℐ) :
    i ∈ P.specialtySurgeries s ↔ P.specialtyOf i = s := by
  classical
  simp [specialtySurgeries_def]

end HelperSets

/-! ### First-stage objective (Eq. (1)), feasibility (Eqs. (2)–(12)), and finiteness -/

section FirstStageCost

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] [Fintype 𝒟] [Fintype ℛ]
  (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)

/-- First-stage objective cost (Eq. (1)): waiting, postponement, and OR opening costs. -/
noncomputable def firstStageCost : ℝ :=
  (∑ i : ℐ, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i,
    P.waitingCost i d * (d1.x i r d : ℝ)) +
  (∑ i ∈ P.optional, P.postponeCost i * (d1.xPostpone i : ℝ)) +
  (∑ r : ℛ, ∑ d : 𝒟, P.orOpenCost * (d1.y r d : ℝ))

lemma firstStageCost_def : P.firstStageCost d1 =
    (∑ i : ℐ, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i,
      P.waitingCost i d * (d1.x i r d : ℝ)) +
    (∑ i ∈ P.optional, P.postponeCost i * (d1.xPostpone i : ℝ)) +
    (∑ r : ℛ, ∑ d : 𝒟, P.orOpenCost * (d1.y r d : ℝ)) := by rfl

@[simp, grind =] lemma firstStageCost_apply : P.firstStageCost d1 =
    (∑ i : ℐ, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i,
      P.waitingCost i d * (d1.x i r d : ℝ)) +
    (∑ i ∈ P.optional, P.postponeCost i * (d1.xPostpone i : ℝ)) +
    (∑ r : ℛ, ∑ d : 𝒟, P.orOpenCost * (d1.y r d : ℝ)) := by rfl

/-- Canonicalization leaves the first-stage cost unchanged. -/
theorem firstStageCost_canonicalize :
    P.firstStageCost (FirstStageDecision.canonicalize P d1) = P.firstStageCost d1 := by
  classical
  simp only [firstStageCost_apply, FirstStageDecision.canonicalize_y]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d hd ↦
      Finset.sum_congr rfl fun r hr ↦ by simp [hr, hd]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [(mem_optional_iff P i).mp hi]

end FirstStageCost

section FirstStageFeasible

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
  (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Feasibility of a first-stage decision `d1` for `P`, encoding Constraints (2)–(12) verbatim on
their declared index domains. Natural-number fields automatically satisfy integrality and
nonnegativity (Constraint (12)). -/
def IsFirstStageFeasible (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : Prop :=
  (∀ i ∈ P.mandatory, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i, d1.x i r d = 1) ∧
  (∀ i ∈ P.optional, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i, d1.x i r d +
    d1.xPostpone i = 1) ∧
  (∀ r d, ∑ s, d1.z s r d = d1.y r d) ∧
  (∀ i, ∀ r ∈ P.allowedRooms i, ∀ d ∈ P.allowedDays i,
    d1.x i r d ≤ d1.z (P.specialtyOf i) r d) ∧
  (∀ s, P.minRooms s ≤ ∑ d, ∑ r, d1.z s r d ∧ ∑ d, ∑ r, d1.z s r d ≤ P.maxRooms s) ∧
  (∀ h, (∑ s, (d1.u s h : ℝ)) ≤ (⌈(1 - P.sharedFrac h) * (P.totalBeds h : ℝ)⌉ : ℝ)) ∧
  (∀ i, ∀ r ∈ P.allowedRooms i, ∀ d ∈ P.allowedDays i, d1.x i r d ≤ 1) ∧
  (∀ i ∈ P.optional, d1.xPostpone i ≤ 1) ∧
  (∀ r d, d1.y r d ≤ 1) ∧
  (∀ s r d, d1.z s r d ≤ 1)

lemma isFirstStageFeasible_def (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : P.IsFirstStageFeasible d1 =
    ((∀ i ∈ P.mandatory, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i, d1.x i r d = 1) ∧
    (∀ i ∈ P.optional, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i, d1.x i r d +
      d1.xPostpone i = 1) ∧
    (∀ r d, ∑ s, d1.z s r d = d1.y r d) ∧
    (∀ i, ∀ r ∈ P.allowedRooms i, ∀ d ∈ P.allowedDays i,
      d1.x i r d ≤ d1.z (P.specialtyOf i) r d) ∧
    (∀ s, P.minRooms s ≤ ∑ d, ∑ r, d1.z s r d ∧ ∑ d, ∑ r, d1.z s r d ≤ P.maxRooms s) ∧
    (∀ h, (∑ s, (d1.u s h : ℝ)) ≤ (⌈(1 - P.sharedFrac h) * (P.totalBeds h : ℝ)⌉ : ℝ)) ∧
    (∀ i, ∀ r ∈ P.allowedRooms i, ∀ d ∈ P.allowedDays i, d1.x i r d ≤ 1) ∧
    (∀ i ∈ P.optional, d1.xPostpone i ≤ 1) ∧
    (∀ r d, d1.y r d ≤ 1) ∧
    (∀ s r d, d1.z s r d ≤ 1)) := by rfl

@[simp, grind =] lemma isFirstStageFeasible_iff (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.IsFirstStageFeasible d1 ↔
    (∀ i ∈ P.mandatory, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i, d1.x i r d = 1) ∧
    (∀ i ∈ P.optional, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i, d1.x i r d +
      d1.xPostpone i = 1) ∧
    (∀ r d, ∑ s, d1.z s r d = d1.y r d) ∧
    (∀ i, ∀ r ∈ P.allowedRooms i, ∀ d ∈ P.allowedDays i,
      d1.x i r d ≤ d1.z (P.specialtyOf i) r d) ∧
    (∀ s, P.minRooms s ≤ ∑ d, ∑ r, d1.z s r d ∧ ∑ d, ∑ r, d1.z s r d ≤ P.maxRooms s) ∧
    (∀ h, (∑ s, (d1.u s h : ℝ)) ≤ (⌈(1 - P.sharedFrac h) * (P.totalBeds h : ℝ)⌉ : ℝ)) ∧
    (∀ i, ∀ r ∈ P.allowedRooms i, ∀ d ∈ P.allowedDays i, d1.x i r d ≤ 1) ∧
    (∀ i ∈ P.optional, d1.xPostpone i ≤ 1) ∧
    (∀ r d, d1.y r d ≤ 1) ∧
    (∀ s r d, d1.z s r d ≤ 1) := by rfl

/-- Canonicalization preserves first-stage feasibility. -/
theorem isFirstStageFeasible_canonicalize {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    (hd1 : P.IsFirstStageFeasible d1) :
    P.IsFirstStageFeasible (FirstStageDecision.canonicalize P d1) := by
  classical
  rw [isFirstStageFeasible_iff] at hd1 ⊢
  rcases hd1 with ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hsumx : ∀ i, ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i,
      (FirstStageDecision.canonicalize P d1).x i r d =
      ∑ d ∈ P.allowedDays i, ∑ r ∈ P.allowedRooms i, d1.x i r d := fun i ↦
    Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun r hr ↦ by simp [hr, hd]
  refine ⟨fun i hi ↦ (hsumx i).trans (h2 i hi), fun i hi ↦ ?_, h4, ?_, h6, h7, ?_, ?_, h10, h11⟩
  · rw [hsumx i]; simpa [(mem_optional_iff P i).mp hi] using h3 i hi
  · intro i r hr d hd; simpa [hr, hd] using h5 i r hr d hd
  · intro i r hr d hd; simpa [hr, hd] using h8 i r hr d hd
  · intro i hi; simpa [(mem_optional_iff P i).mp hi] using h9 i hi

/-- The set of feasible canonical first-stage decisions. -/
def feasibleFirstStageSet : Set (FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :=
  {d1 | P.IsFirstStageFeasible d1 ∧ P.IsCanonicalFirstStage d1}

lemma feasibleFirstStageSet_def :
    P.feasibleFirstStageSet = {d1 | P.IsFirstStageFeasible d1 ∧ P.IsCanonicalFirstStage d1} := by
  rfl

@[simp, grind =] lemma mem_feasibleFirstStageSet_iff (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    d1 ∈ P.feasibleFirstStageSet ↔ P.IsFirstStageFeasible d1 ∧ P.IsCanonicalFirstStage d1 := by
  rfl

private lemma canonical_x_le_one {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    (hf : P.IsFirstStageFeasible d1) (hc : P.IsCanonicalFirstStage d1) (i : ℐ) (r : ℛ) (d : 𝒟) :
    d1.x i r d ≤ 1 := by
  classical
  rw [isFirstStageFeasible_iff] at hf
  rw [isCanonicalFirstStage_iff] at hc
  by_cases hr : r ∈ P.allowedRooms i
  · by_cases hd : d ∈ P.allowedDays i
    · exact hf.2.2.2.2.2.2.1 i r hr d hd
    · rw [hc.1 i r d (Or.inr hd)]; exact Nat.zero_le 1
  · rw [hc.1 i r d (Or.inl hr)]; exact Nat.zero_le 1

private lemma canonical_xPostpone_le_one {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    (hf : P.IsFirstStageFeasible d1) (hc : P.IsCanonicalFirstStage d1) (i : ℐ) :
    d1.xPostpone i ≤ 1 := by
  classical
  rw [isFirstStageFeasible_iff] at hf
  rw [isCanonicalFirstStage_iff] at hc
  by_cases hi : i ∈ P.mandatory
  · rw [hc.2 i hi]; exact Nat.zero_le 1
  · exact hf.2.2.2.2.2.2.2.1 i ((mem_optional_iff P i).mpr hi)

/-- The set of feasible canonical first-stage decisions is finite. -/
theorem finite_feasibleFirstStageSet : P.feasibleFirstStageSet.Finite := by
  classical
  let B : Fin H → ℕ := fun h ↦ (⌈(1 - P.sharedFrac h) * (P.totalBeds h : ℝ)⌉).toNat + 1
  let T := (ℐ → ℛ → 𝒟 → Fin 2) × (ℐ → Fin 2) × (ℛ → 𝒟 → Fin 2) ×
    (𝒮 → ℛ → 𝒟 → Fin 2) × (𝒮 → ∀ h : Fin H, Fin (B h))
  have hbound_u : ∀ d1 ∈ P.feasibleFirstStageSet, ∀ s h, d1.u s h < B h := fun d1 hd1 s h ↦ by
    rw [mem_feasibleFirstStageSet_iff, isFirstStageFeasible_iff] at hd1
    have hle_sum : (d1.u s h : ℝ) ≤ ∑ s' : 𝒮, (d1.u s' h : ℝ) :=
      Finset.single_le_sum (fun s' _ ↦ Nat.cast_nonneg (d1.u s' h)) (Finset.mem_univ s)
    have hle_ceil : ((d1.u s h : ℤ) : ℝ) ≤
        ((⌈(1 - P.sharedFrac h) * (P.totalBeds h : ℝ)⌉ : ℤ) : ℝ) := by
      simpa using hle_sum.trans (hd1.1.2.2.2.2.2.1 h)
    exact Nat.lt_succ_of_le
      (Int.ofNat_le.mp ((Int.cast_le.mp hle_ceil).trans (Int.self_le_toNat _)))
  let encode : P.feasibleFirstStageSet → T := fun d1 ↦
    let hd := (mem_feasibleFirstStageSet_iff P d1.1).mp d1.2
    let hf := (isFirstStageFeasible_iff P d1.1).mp hd.1
    ( fun i r d ↦ ⟨d1.1.x i r d, Nat.lt_succ_of_le (P.canonical_x_le_one hd.1 hd.2 i r d)⟩,
      fun i ↦ ⟨d1.1.xPostpone i, Nat.lt_succ_of_le (P.canonical_xPostpone_le_one hd.1 hd.2 i)⟩,
      fun r d ↦ ⟨d1.1.y r d, Nat.lt_succ_of_le (hf.2.2.2.2.2.2.2.2.1 r d)⟩,
      fun s r d ↦ ⟨d1.1.z s r d, Nat.lt_succ_of_le (hf.2.2.2.2.2.2.2.2.2 s r d)⟩,
      fun s h ↦ ⟨d1.1.u s h, hbound_u d1.1 d1.2 s h⟩ )
  have hinj : Function.Injective encode := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; apply Subtype.ext; apply FirstStageDecision.ext
    · ext i r d
      exact congrArg Fin.val (congrFun (congrFun (congrFun (congrArg Prod.fst hab) i) r) d)
    · ext i; exact congrArg Fin.val (congrFun (congrArg (fun p ↦ p.2.1) hab) i)
    · ext r d; exact congrArg Fin.val (congrFun (congrFun (congrArg (fun p ↦ p.2.2.1) hab) r) d)
    · ext s r d; exact congrArg Fin.val
        (congrFun (congrFun (congrFun (congrArg (fun p ↦ p.2.2.2.1) hab) s) r) d)
    · ext s h; exact congrArg Fin.val (congrFun (congrFun (congrArg (fun p ↦ p.2.2.2.2) hab) s) h)
  have : Finite T := Finite.of_fintype T
  exact Set.finite_coe_iff.mp (Finite.of_injective encode hinj)

/-- The finite set (`Finset`) of all feasible canonical first-stage decisions. -/
noncomputable def feasibleFirstStageFinset : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :=
  P.finite_feasibleFirstStageSet.toFinset

lemma feasibleFirstStageFinset_def :
    P.feasibleFirstStageFinset = P.finite_feasibleFirstStageSet.toFinset := by rfl

@[simp, grind =] theorem mem_feasibleFirstStageFinset_iff
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    d1 ∈ P.feasibleFirstStageFinset ↔ P.IsFirstStageFeasible d1 ∧ P.IsCanonicalFirstStage d1 := by
  simp [feasibleFirstStageFinset_def, feasibleFirstStageSet_def]

end FirstStageFeasible

end ORPlanningProblem

export ORPlanningProblem (optional optional_def mem_optional_iff disjoint_mandatory_optional
  mandatory_union_optional specialtySurgeries specialtySurgeries_def mem_specialtySurgeries_iff
  waitingCost waitingCost_def waitingCost_apply IsFirstStageFeasible isFirstStageFeasible_def
  isFirstStageFeasible_iff IsCanonicalFirstStage isCanonicalFirstStage_def
  isCanonicalFirstStage_iff isFirstStageFeasible_canonicalize isCanonicalFirstStage_canonicalize
  firstStageCost firstStageCost_def firstStageCost_apply firstStageCost_canonicalize
  feasibleFirstStageSet feasibleFirstStageSet_def mem_feasibleFirstStageSet_iff
  finite_feasibleFirstStageSet feasibleFirstStageFinset feasibleFirstStageFinset_def
  mem_feasibleFirstStageFinset_iff)

end Papers.arxiv_2602_15269
