module

/- Source paper attribution (adapted work):
   Adapted from: Alban Kryeziu, Stuart X. Zhu, and Evrim Ursavas, "From Product Evidence to
   Access Rights: Auditing and Routing Non-Firm Grid Connections", arXiv:2610.15510,
   https://arxiv.org/abs/2610.15510. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_15510.Defs

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Stage B: Product-Evidence Audit, Bounded Repair, and Joint Oracle

Stage-B product-evidence audit for calendarized non-firm grid connections: core arrays,
materiality and offered-direction flags, single-direction knapsack oracles, submitted and repaired
scores, bounded repair and joint-oracle optimization, and primary directional evidence states.

## Main declarations

- **Constants**: `stageBSafeguard`, `muMinDefault`, `rlMinMassDefault`, `oMinDefault`,
  `rhoZeroDefault`, `repairShareDefault`.
- **Core arrays, materiality, offered**: `coreEvidenceArray`, `coreEvidenceArray_mem_Icc`,
  `rlMass`, `rlShare`, `IsMaterialDirection`, `rlShare_sum_lt_one`,
  `not_both_material_of_half_lt_muMin`, `offeredShare`, `IsOfferedDirection`.
- **Single-direction oracle & submitted score**: `cellEvidence`, `calendarEvidenceValue`,
  `IsDirectionalCalendarFeasible`, `singleDirectionOracle`,
  `calendarEvidenceValue_le_singleDirectionOracle`, `exists_singleDirectionOracle_attained`,
  `activeCoreEvidenceSet`, `submittedScore`.
- **Bounded repair & joint oracle**: `jointEvidenceIndex`, `repairRadius`, `repairDistance`,
  `repairDistance_swap_cell`, `IsJointAdmissible`, `IsInRepairNeighborhood`,
  `IsRepairEpigraphFeasible`, `IsJointOracleEpigraphFeasible`, `jointMinRatio`,
  `isRepairEpigraphFeasible_iff_le_jointMinRatio`,
  `isJointOracleEpigraphFeasible_iff_le_jointMinRatio`, `jointOracleMax`,
  `exists_jointOracleMax_attained`, `boundedRepairMax`, `exists_boundedRepairMax_attained`,
  `boundedRepairMax_le_jointOracleMax`, `not_repair_pass_of_jointConflict`, `repairedScore`,
  `repairedScore_le_jointMinRatio`, `exists_repairedScore_le_jointMinRatio`.
- **Primary evidence state**: `assignEvidenceState`, `directionalEvidenceState`, outcome `iff`s,
  `assignEvidenceState_ne_approveFixed_of_not_submittedJointValid`, and separation/invariance.

## Source correspondence

Corresponds to `MAIN.tex` (`arXiv:2610.15510`),
 (–
and primary evidence-state rules).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2610_15510

/-! ### 1. Stage B constants -/

/-- Numerical denominator safeguard `\varepsilon = 10^{-12}` in Stage-B ratio scores. -/
def stageBSafeguard : ℝ := 1e-12
lemma stageBSafeguard_def : stageBSafeguard = 1e-12 := rfl
/-- Default directional-materiality share threshold `\mu_{\min} = 0.20`. -/
def muMinDefault : ℝ := 0.20
lemma muMinDefault_def : muMinDefault = 0.20 := rfl
/-- Default nonzero residual-load mass guard `10^{-9}` for directional materiality. -/
def rlMinMassDefault : ℝ := 1e-9
lemma rlMinMassDefault_def : rlMinMassDefault = 1e-9 := rfl
/-- Default offered-direction share threshold `O_{\min} = 0.05`. -/
def oMinDefault : ℝ := 0.05
lemma oMinDefault_def : oMinDefault = 0.05 := rfl
/-- Default retained-value approval threshold `\rho_0 = 0.80`. -/
def rhoZeroDefault : ℝ := 0.80
lemma rhoZeroDefault_def : rhoZeroDefault = 0.80 := rfl
/-- Default bounded-repair edit-distance share `0.02` of physical hours. -/
def repairShareDefault : ℝ := 0.02
lemma repairShareDefault_def : repairShareDefault = 0.02 := rfl

theorem stageBSafeguard_pos : 0 < stageBSafeguard := by rw [stageBSafeguard_def]; norm_num
theorem muMinDefault_lt_half : muMinDefault < 1 / 2 := by rw [muMinDefault_def]; norm_num
theorem rlMinMassDefault_pos : 0 < rlMinMassDefault := by rw [rlMinMassDefault_def]; norm_num
theorem oMinDefault_pos : 0 < oMinDefault := by rw [oMinDefault_def]; norm_num
theorem rhoZeroDefault_mem_Icc : rhoZeroDefault ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rhoZeroDefault_def]; norm_num
theorem repairShareDefault_pos : 0 < repairShareDefault := by
  rw [repairShareDefault_def]; norm_num

/-! ### 2. Core arrays, residual-load materiality, and offered direction -/

section CoreEvidence
variable {ℋ : Type*} [Fintype ℋ] [Nonempty ℋ]

/-- Stage-B core physical-hour evidence array `S^{m,d}_{nyt}`. -/
noncomputable def coreEvidenceArray (m : EvidenceComponent) (d : Direction)
    (rl pnorm : ℋ → ℝ) (t : ℋ) : ℝ :=
  match m, d with
  | .rl, d => normalizedPressure d rl t
  | .priceTiming, .imp => pnorm t
  | .priceTiming, .exp => 1 - pnorm t
lemma coreEvidenceArray_def (m : EvidenceComponent) (d : Direction) (rl pnorm : ℋ → ℝ) (t : ℋ) :
    coreEvidenceArray m d rl pnorm t = match m, d with
      | .rl, d => normalizedPressure d rl t | .priceTiming, .imp => pnorm t
      | .priceTiming, .exp => 1 - pnorm t := rfl
@[simp, grind =] lemma coreEvidenceArray_rl (d : Direction) (rl pnorm : ℋ → ℝ) (t : ℋ) :
    coreEvidenceArray .rl d rl pnorm t = normalizedPressure d rl t := rfl
@[simp, grind =] lemma coreEvidenceArray_priceTiming_imp (rl pnorm : ℋ → ℝ) (t : ℋ) :
    coreEvidenceArray .priceTiming .imp rl pnorm t = pnorm t := rfl
@[simp, grind =] lemma coreEvidenceArray_priceTiming_exp (rl pnorm : ℋ → ℝ) (t : ℋ) :
    coreEvidenceArray .priceTiming .exp rl pnorm t = 1 - pnorm t := rfl

/-- When `pnorm` takes values in `[0, 1]`, every entry of `coreEvidenceArray` lies in `[0, 1]`. -/
theorem coreEvidenceArray_mem_Icc (m : EvidenceComponent) (d : Direction)
    {rl pnorm : ℋ → ℝ} (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (t : ℋ) :
    coreEvidenceArray m d rl pnorm t ∈ Set.Icc (0 : ℝ) 1 := by
  cases m with
  | rl => rw [coreEvidenceArray_rl, normalizedPressure_def]; exact minMaxNorm_mem_Icc _ t
  | priceTiming => cases d with
    | imp => exact hp t | exp => exact ⟨sub_nonneg.mpr (hp t).2, sub_le_self 1 (hp t).1⟩

/-- Total normalized residual-load mass `T^{\mathrm{RL},d}_{ny}` over physical hours `ℋ`. -/
noncomputable def rlMass (d : Direction) (rl : ℋ → ℝ) : ℝ := ∑ t : ℋ, normalizedPressure d rl t
lemma rlMass_def (d : Direction) (rl : ℋ → ℝ) :
    rlMass d rl = ∑ t : ℋ, normalizedPressure d rl t := rfl
/-- Directional residual-load mass `rlMass d rl` is always nonnegative. -/
theorem rlMass_nonneg (d : Direction) (rl : ℋ → ℝ) : 0 ≤ rlMass d rl :=
  Finset.sum_nonneg fun t _ ↦ by rw [normalizedPressure_def]; exact minMaxNorm_nonneg _ t

/-- Directional share `\mu_{nyd}` of total normalized residual-load mass with safeguard `ε`. -/
noncomputable def rlShare (d : Direction) (rl : ℋ → ℝ) (ε : ℝ) : ℝ :=
  rlMass d rl / (rlMass .imp rl + rlMass .exp rl + ε)
lemma rlShare_def (d : Direction) (rl : ℋ → ℝ) (ε : ℝ) :
    rlShare d rl ε = rlMass d rl / (rlMass .imp rl + rlMass .exp rl + ε) := rfl
/-- Directional residual-load share is nonnegative whenever `0 ≤ ε`. -/
theorem rlShare_nonneg (d : Direction) (rl : ℋ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ rlShare d rl ε :=
  div_nonneg (rlMass_nonneg d rl)
    (add_nonneg (add_nonneg (rlMass_nonneg .imp rl) (rlMass_nonneg .exp rl)) hε)
/-- For strictly positive safeguard `0 < ε`, the sum of import and export shares is `< 1`. -/
theorem rlShare_sum_lt_one (rl : ℋ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    rlShare .imp rl ε + rlShare .exp rl ε < 1 := by
  rw [rlShare_def, rlShare_def, ← add_div, div_lt_one (add_pos_of_nonneg_of_pos
    (add_nonneg (rlMass_nonneg .imp rl) (rlMass_nonneg .exp rl)) hε)]
  linarith

/-- Implemented directional materiality flag `M_{nyd}`: share `≥ μMin` and mass `≥ rlMinMass`. -/
def IsMaterialDirection (d : Direction) (rl : ℋ → ℝ) (ε μMin rlMinMass : ℝ) : Prop :=
  μMin ≤ rlShare d rl ε ∧ rlMinMass ≤ rlMass d rl
lemma isMaterialDirection_def (d : Direction) (rl : ℋ → ℝ) (ε μMin rlMinMass : ℝ) :
    IsMaterialDirection d rl ε μMin rlMinMass =
      (μMin ≤ rlShare d rl ε ∧ rlMinMass ≤ rlMass d rl) := rfl
@[simp, grind =] lemma isMaterialDirection_iff (d : Direction) (rl : ℋ → ℝ)
    (ε μMin rlMinMass : ℝ) : IsMaterialDirection d rl ε μMin rlMinMass ↔
      μMin ≤ rlShare d rl ε ∧ rlMinMass ≤ rlMass d rl := Iff.rfl

/-- If `1 / 2 < μMin` and `0 < ε`, import and export cannot both be material simultaneously. -/
theorem not_both_material_of_half_lt_muMin (rl : ℋ → ℝ) {ε μMin rlMinMass : ℝ}
    (hε : 0 < ε) (hμ : (1 : ℝ) / 2 < μMin) : ¬ (IsMaterialDirection .imp rl ε μMin rlMinMass ∧
      IsMaterialDirection .exp rl ε μMin rlMinMass) := by
  rintro ⟨hImp, hExp⟩; linarith [rlShare_sum_lt_one rl hε, hImp.1, hExp.1]
end CoreEvidence

private lemma fin2_normalizedPressure_val (d : Direction) (s : Fin 2) :
    let rl : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    normalizedPressure d rl s =
      if s = (match d with | .imp => 0 | .exp => 1) then 1 else 0 := by
  intro rl; rw [normalizedPressure_def, minMaxNorm_def]; dsimp only
  have hbnd : ∀ (d' : Direction) (a b : Fin 2), directionalPressure d' (rl a) = 0 →
      directionalPressure d' (rl b) = 1 →
      Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 2 ↦ directionalPressure d' (rl t)) = 0 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun t : Fin 2 ↦ directionalPressure d' (rl t)) = 1 :=
    fun d' a b ha hb ↦ ⟨le_antisymm ((Finset.inf'_le _ (Finset.mem_univ a)).trans ha.le)
      (Finset.le_inf' _ _ fun t _ ↦ directionalPressure_nonneg d' (rl t)),
      le_antisymm (Finset.sup'_le _ _ fun t _ ↦ by fin_cases t <;> cases d' <;> simp [rl])
        (hb.symm.le.trans (Finset.le_sup' (fun t : Fin 2 ↦ directionalPressure d' (rl t))
          (Finset.mem_univ b)))⟩
  cases d
  · obtain ⟨h0, h1⟩ := hbnd .imp 1 0 (by simp [rl]) (by simp [rl])
    rw [h0, h1]; fin_cases s <;> simp [rl]
  · obtain ⟨h0, h1⟩ := hbnd .exp 0 1 (by simp [rl]) (by simp [rl])
    rw [h0, h1]; fin_cases s <;> simp [rl]

/-- Witness showing `muMinDefault = 0.20` allows both directions to be simultaneously material. -/
theorem both_material_muMinDefault_witness :
    let rl : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    IsMaterialDirection .imp rl stageBSafeguard muMinDefault rlMinMassDefault ∧
      IsMaterialDirection .exp rl stageBSafeguard muMinDefault rlMinMassDefault := by
  intro rl
  have hImp : rlMass .imp rl = 1 := by
    rw [rlMass_def, Fin.sum_univ_two, fin2_normalizedPressure_val .imp 0,
      fin2_normalizedPressure_val .imp 1]; norm_num
  have hExp : rlMass .exp rl = 1 := by
    rw [rlMass_def, Fin.sum_univ_two, fin2_normalizedPressure_val .exp 0,
      fin2_normalizedPressure_val .exp 1]; norm_num
  rw [isMaterialDirection_iff, isMaterialDirection_iff, rlShare_def, rlShare_def, hImp, hExp,
    stageBSafeguard_def, muMinDefault_def, rlMinMassDefault_def]
  constructor <;> constructor <;> norm_num

section OfferedDirection
variable {ℋ 𝒬 : Type*} [Fintype ℋ] (q : ℋ → 𝒬) (φ : ℋ → Fin 168)

/-- Submitted offered-direction restriction share `\nu_{nyd} = (\sum_t w^0_{nydt}) / (K_y + ε)`. -/
noncomputable def offeredShare (w0 : Direction → CanonicalCell 𝒬 → ℝ)
    (d : Direction) (K : ℕ) (ε : ℝ) : ℝ :=
  (∑ t : ℋ, liftCalendar q φ (w0 d) t) / ((K : ℝ) + ε)
lemma offeredShare_def (w0 : Direction → CanonicalCell 𝒬 → ℝ) (d : Direction) (K : ℕ) (ε : ℝ) :
    offeredShare q φ w0 d K ε = (∑ t : ℋ, liftCalendar q φ (w0 d) t) / ((K : ℝ) + ε) := rfl
/-- Submitted calendar offers direction `d` (`O_{nyd} = 1`) when `oMin ≤ offeredShare`. -/
def IsOfferedDirection (w0 : Direction → CanonicalCell 𝒬 → ℝ)
    (d : Direction) (K : ℕ) (ε oMin : ℝ) : Prop := oMin ≤ offeredShare q φ w0 d K ε
lemma isOfferedDirection_def (w0 : Direction → CanonicalCell 𝒬 → ℝ)
    (d : Direction) (K : ℕ) (ε oMin : ℝ) :
    IsOfferedDirection q φ w0 d K ε oMin = (oMin ≤ offeredShare q φ w0 d K ε) := rfl
@[simp, grind =] lemma isOfferedDirection_iff (w0 : Direction → CanonicalCell 𝒬 → ℝ)
    (d : Direction) (K : ℕ) (ε oMin : ℝ) :
    IsOfferedDirection q φ w0 d K ε oMin ↔ oMin ≤ offeredShare q φ w0 d K ε := Iff.rfl
/-- Offered directional share is nonnegative when `w0 d` is nonnegative and `0 ≤ ε`. -/
theorem offeredShare_nonneg (d : Direction) {w0 : Direction → CanonicalCell 𝒬 → ℝ}
    (hw : ∀ j, 0 ≤ w0 d j) (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ offeredShare q φ w0 d K ε :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ by rw [liftCalendar_apply]; exact hw _)
    (add_nonneg (Nat.cast_nonneg K) hε)
/-- When `w0 d` satisfies the occupancy budget `K` and `0 < ε`, the offered share is `< 1`. -/
theorem offeredShare_lt_one [Fintype 𝒬] [DecidableEq 𝒬]
    (w0 : Direction → CanonicalCell 𝒬 → ℝ) (d : Direction) (K : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hbud : ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * w0 d j ≤ (K : ℝ)) :
    offeredShare q φ w0 d K ε < 1 := by
  rw [offeredShare_def, sum_liftCalendar_eq_sum_cellOccupancy]
  simp only [nsmul_eq_mul]; rw [div_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg K) hε)]
  linarith
end OfferedDirection

/-! ### 3. Cell evidence, single-direction knapsack oracle, and submitted score -/

section CalendarValue
variable {𝒬 : Type*} [Fintype 𝒬]
/-- Retained evidence value `V(w) = \sum_{j \in \mathcal{J}} s_j w_j` of calendar `w`. -/
def calendarEvidenceValue (s w : CanonicalCell 𝒬 → ℝ) : ℝ := ∑ j : CanonicalCell 𝒬, s j * w j
lemma calendarEvidenceValue_def (s w : CanonicalCell 𝒬 → ℝ) :
    calendarEvidenceValue s w = ∑ j : CanonicalCell 𝒬, s j * w j := rfl
/-- Retained evidence value is nonnegative when both `s` and `w` are entrywise nonnegative. -/
theorem calendarEvidenceValue_nonneg {s w : CanonicalCell 𝒬 → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hw : ∀ j, 0 ≤ w j) : 0 ≤ calendarEvidenceValue s w :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j) (hw j)
end CalendarValue

/-- Indicator `{0, 1}` vector of a canonical-cell subset `A`. -/
def cellIndicator {𝒬 : Type*} [DecidableEq 𝒬]
    (A : Finset (CanonicalCell 𝒬)) (j : CanonicalCell 𝒬) : ℝ := if j ∈ A then 1 else 0
lemma cellIndicator_def {𝒬 : Type*} [DecidableEq 𝒬]
    (A : Finset (CanonicalCell 𝒬)) (j : CanonicalCell 𝒬) :
    cellIndicator A j = if j ∈ A then 1 else 0 := rfl

section SingleDirectionOracle
variable {ℋ 𝒬 : Type*} [Fintype ℋ] [DecidableEq 𝒬] (q : ℋ → 𝒬) (φ : ℋ → Fin 168)

/-- Canonical-cell evidence mass `s^{m,d}_{nyj}` aggregated over physical hours mapped to `j`. -/
noncomputable def cellEvidence [Nonempty ℋ] (m : EvidenceComponent) (d : Direction)
    (rl pnorm : ℋ → ℝ) (j : CanonicalCell 𝒬) : ℝ :=
  cellMass q φ (coreEvidenceArray m d rl pnorm) j
lemma cellEvidence_def [Nonempty ℋ] (m : EvidenceComponent) (d : Direction)
    (rl pnorm : ℋ → ℝ) (j : CanonicalCell 𝒬) :
    cellEvidence q φ m d rl pnorm j = cellMass q φ (coreEvidenceArray m d rl pnorm) j := rfl
/-- When `pnorm` takes values in `[0, 1]`, cell evidence mass `cellEvidence` is nonnegative. -/
theorem cellEvidence_nonneg [Nonempty ℋ] (m : EvidenceComponent) (d : Direction)
    {rl pnorm : ℋ → ℝ} (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (j : CanonicalCell 𝒬) :
    0 ≤ cellEvidence q φ m d rl pnorm j := by
  rw [cellEvidence_def, cellMass_def]
  exact Finset.sum_nonneg fun t _ ↦ (coreEvidenceArray_mem_Icc m d hp t).1

variable [Fintype 𝒬]
/-- Lifting `w` equates `calendarEvidenceValue` against `cellEvidence` with physical-hour sum. -/
theorem calendarEvidenceValue_eq_sum_liftCalendar [Nonempty ℋ] (m : EvidenceComponent)
    (d : Direction) (rl pnorm : ℋ → ℝ) (w : CanonicalCell 𝒬 → ℝ) :
    calendarEvidenceValue (cellEvidence q φ m d rl pnorm) w =
      ∑ t : ℋ, liftCalendar q φ w t * coreEvidenceArray m d rl pnorm t := by
  rw [calendarEvidenceValue_def, sum_liftCalendar_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cellEvidence_def, mul_comm]

/-- Single-direction canonical-calendar feasibility: binary `{0, 1}` with occupancy budget `K`. -/
def IsDirectionalCalendarFeasible (K : ℕ) (w : CanonicalCell 𝒬 → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec w ∧
    ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * w j ≤ (K : ℝ)
lemma isDirectionalCalendarFeasible_def (K : ℕ) (w : CanonicalCell 𝒬 → ℝ) :
    IsDirectionalCalendarFeasible q φ K w = (UnitCommitment.IsBinaryVec w ∧
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * w j ≤ (K : ℝ)) := rfl
@[simp, grind =] lemma isDirectionalCalendarFeasible_iff (K : ℕ) (w : CanonicalCell 𝒬 → ℝ) :
    IsDirectionalCalendarFeasible q φ K w ↔ UnitCommitment.IsBinaryVec w ∧
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * w j ≤ (K : ℝ) := Iff.rfl
/-- The zero calendar is always directionally feasible. -/
theorem isDirectionalCalendarFeasible_zero (K : ℕ) : IsDirectionalCalendarFeasible q φ K 0 :=
  ⟨fun _ ↦ Or.inl rfl, by simp [Nat.cast_nonneg]⟩

/-- Finite set of canonical-cell subsets satisfying the annual occupancy budget `K`. -/
def feasibleDirectionalSubsets (K : ℕ) : Finset (Finset (CanonicalCell 𝒬)) :=
  (Finset.univ : Finset (CanonicalCell 𝒬)).powerset.filter fun A ↦
    ∑ j ∈ A, cellOccupancy q φ j ≤ K
lemma feasibleDirectionalSubsets_nonempty (K : ℕ) :
    (feasibleDirectionalSubsets q φ K).Nonempty :=
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
lemma mem_feasibleDirectionalSubsets_iff (K : ℕ) (A : Finset (CanonicalCell 𝒬)) :
    A ∈ feasibleDirectionalSubsets q φ K ↔ ∑ j ∈ A, cellOccupancy q φ j ≤ K := by
  rw [feasibleDirectionalSubsets, Finset.mem_filter, Finset.mem_powerset]
  exact and_iff_right (Finset.subset_univ A)

private lemma isDirectionalCalendarFeasible_cellIndicator {K : ℕ}
    {A : Finset (CanonicalCell 𝒬)} (hA : A ∈ feasibleDirectionalSubsets q φ K) :
    IsDirectionalCalendarFeasible q φ K (cellIndicator A) := by
  refine ⟨fun j ↦ by by_cases hj : j ∈ A <;> simp [cellIndicator_def, hj], ?_⟩
  have hsum : ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * cellIndicator A j =
      ((∑ j ∈ A, cellOccupancy q φ j : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; simp [cellIndicator_def, mul_ite]
  rw [hsum]; exact Nat.cast_le.mpr ((mem_feasibleDirectionalSubsets_iff q φ K A).mp hA)

/-- Constructive single-direction knapsack oracle `V^{m,d,\star}_K` via `Finset.sup'`. -/
noncomputable def singleDirectionOracle (K : ℕ) (s : CanonicalCell 𝒬 → ℝ) : ℝ :=
  (feasibleDirectionalSubsets q φ K).sup' (feasibleDirectionalSubsets_nonempty q φ K)
    fun A ↦ calendarEvidenceValue s (cellIndicator A)
lemma singleDirectionOracle_def (K : ℕ) (s : CanonicalCell 𝒬 → ℝ) :
    singleDirectionOracle q φ K s = (feasibleDirectionalSubsets q φ K).sup'
      (feasibleDirectionalSubsets_nonempty q φ K)
      fun A ↦ calendarEvidenceValue s (cellIndicator A) := rfl

/-- Every directionally feasible calendar has evidence value at most `singleDirectionOracle`. -/
theorem calendarEvidenceValue_le_singleDirectionOracle (K : ℕ) (s : CanonicalCell 𝒬 → ℝ)
    {w : CanonicalCell 𝒬 → ℝ} (hw : IsDirectionalCalendarFeasible q φ K w) :
    calendarEvidenceValue s w ≤ singleDirectionOracle q φ K s := by
  classical
  let A : Finset (CanonicalCell 𝒬) := Finset.univ.filter fun j ↦ w j = 1
  have hw_eq : w = cellIndicator A := by
    ext j; rcases hw.1 j with h0 | h1
    · have hj : j ∉ A := by simp [A, h0]
      simp [cellIndicator_def, hj, h0]
    · have hj : j ∈ A := by simp [A, h1]
      simp [cellIndicator_def, hj, h1]
  have hsum : ((∑ j ∈ A, cellOccupancy q φ j : ℕ) : ℝ) =
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * w j := by
    rw [hw_eq, Nat.cast_sum]; simp [cellIndicator_def, mul_ite]
  rw [hw_eq, singleDirectionOracle_def]
  exact Finset.le_sup' (fun B ↦ calendarEvidenceValue s (cellIndicator B))
    ((mem_feasibleDirectionalSubsets_iff q φ K A).mpr (Nat.cast_le.mp (hsum.symm ▸ hw.2)))

/-- `singleDirectionOracle` is nonnegative for any `s` since the zero calendar is feasible. -/
theorem singleDirectionOracle_nonneg (K : ℕ) (s : CanonicalCell 𝒬 → ℝ) :
    0 ≤ singleDirectionOracle q φ K s := by
  simpa [calendarEvidenceValue_def] using
    calendarEvidenceValue_le_singleDirectionOracle q φ K s
      (isDirectionalCalendarFeasible_zero q φ K)

/-- `singleDirectionOracle` is attained by a feasible binary canonical-cell calendar. -/
theorem exists_singleDirectionOracle_attained (K : ℕ) (s : CanonicalCell 𝒬 → ℝ) :
    ∃ wStar : CanonicalCell 𝒬 → ℝ, IsDirectionalCalendarFeasible q φ K wStar ∧
      calendarEvidenceValue s wStar = singleDirectionOracle q φ K s := by
  obtain ⟨AStar, hAStar, hEq⟩ := Finset.exists_mem_eq_sup'
    (feasibleDirectionalSubsets_nonempty q φ K)
    (fun A ↦ calendarEvidenceValue s (cellIndicator A))
  rw [singleDirectionOracle_def]
  exact ⟨cellIndicator AStar, isDirectionalCalendarFeasible_cellIndicator q φ hAStar, hEq.symm⟩
end SingleDirectionOracle

section ActiveAndSubmitted
variable {ℋ 𝒬 : Type*} [Fintype ℋ] [Nonempty ℋ] [Fintype 𝒬] [DecidableEq 𝒬]
  (q : ℋ → 𝒬) (φ : ℋ → Fin 168)

/-- Active core-evidence set `\mathcal{M}^{\mathrm{core}}_{nyd}`. -/
noncomputable def activeCoreEvidenceSet (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) : Finset EvidenceComponent :=
  @Finset.filter EvidenceComponent (fun m ↦ IsMaterialDirection d rl ε μMin rlMinMass ∧
    0 < singleDirectionOracle q φ K (cellEvidence q φ m d rl pnorm))
    (Classical.decPred _) Finset.univ
lemma activeCoreEvidenceSet_def (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) : activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass =
      @Finset.filter EvidenceComponent (fun m ↦ IsMaterialDirection d rl ε μMin rlMinMass ∧
        0 < singleDirectionOracle q φ K (cellEvidence q φ m d rl pnorm))
        (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] lemma mem_activeCoreEvidenceSet_iff (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) (m : EvidenceComponent) :
    m ∈ activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass ↔
      IsMaterialDirection d rl ε μMin rlMinMass ∧
        0 < singleDirectionOracle q φ K (cellEvidence q φ m d rl pnorm) := by
  rw [activeCoreEvidenceSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]
/-- When a direction is not material, its active core-evidence set is empty. -/
theorem activeCoreEvidenceSet_eq_empty_of_not_material {d : Direction} {rl pnorm : ℋ → ℝ}
    {K : ℕ} {ε μMin rlMinMass : ℝ} (hnot : ¬ IsMaterialDirection d rl ε μMin rlMinMass) :
    activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦
    hnot ((mem_activeCoreEvidenceSet_iff q φ d rl pnorm K ε μMin rlMinMass m).mp hm).1

/-- Submitted retained-value score `H_{0,nyd}`, guarded to `0` when the active set is empty. -/
noncomputable def submittedScore (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) (w0 : Direction → CanonicalCell 𝒬 → ℝ) : ℝ :=
  let M := activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass
  if h : M.Nonempty then M.inf' h fun m ↦
    calendarEvidenceValue (cellEvidence q φ m d rl pnorm) (w0 d) /
      (singleDirectionOracle q φ K (cellEvidence q φ m d rl pnorm) + ε)
  else 0
lemma submittedScore_def (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) (w0 : Direction → CanonicalCell 𝒬 → ℝ) :
    submittedScore q φ d rl pnorm K ε μMin rlMinMass w0 =
      let M := activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass
      if h : M.Nonempty then M.inf' h fun m ↦
        calendarEvidenceValue (cellEvidence q φ m d rl pnorm) (w0 d) /
          (singleDirectionOracle q φ K (cellEvidence q φ m d rl pnorm) + ε)
      else 0 := rfl

/-- When the active core-evidence set is nonempty, `submittedScore` equals `Finset.inf'`. -/
theorem submittedScore_eq_inf'_of_nonempty (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) (w0 : Direction → CanonicalCell 𝒬 → ℝ)
    (hM : (activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass).Nonempty) :
    submittedScore q φ d rl pnorm K ε μMin rlMinMass w0 =
      (activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass).inf' hM fun m ↦
        calendarEvidenceValue (cellEvidence q φ m d rl pnorm) (w0 d) /
          (singleDirectionOracle q φ K (cellEvidence q φ m d rl pnorm) + ε) := by
  rw [submittedScore_def]; dsimp only; split_ifs; rfl
/-- When the active core-evidence set is empty, `submittedScore` equals `0`. -/
theorem submittedScore_eq_zero_of_empty (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) (w0 : Direction → CanonicalCell 𝒬 → ℝ)
    (hM : activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass = ∅) :
    submittedScore q φ d rl pnorm K ε μMin rlMinMass w0 = 0 := by
  rw [submittedScore_def]; dsimp only; split_ifs with h
  · exact absurd h (Finset.not_nonempty_iff_eq_empty.mpr hM)
  · rfl

/-- Submitted score `H_{0,nyd}` is nonnegative when `0 ≤ ε`, `pnorm ∈ [0, 1]`, and `w0 d ≥ 0`. -/
theorem submittedScore_nonneg (d : Direction) {rl pnorm : ℋ → ℝ} (K : ℕ) {ε : ℝ}
    (μMin rlMinMass : ℝ) {w0 : Direction → CanonicalCell 𝒬 → ℝ}
    (hε : 0 ≤ ε) (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ j, 0 ≤ w0 d j) :
    0 ≤ submittedScore q φ d rl pnorm K ε μMin rlMinMass w0 := by
  by_cases hM : (activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass).Nonempty
  · rw [submittedScore_eq_inf'_of_nonempty q φ d rl pnorm K ε μMin rlMinMass w0 hM]
    exact Finset.le_inf' hM _ fun m hm ↦ div_nonneg
      (calendarEvidenceValue_nonneg (cellEvidence_nonneg q φ m d hp) hw) (add_nonneg
        ((mem_activeCoreEvidenceSet_iff q φ d rl pnorm K ε μMin rlMinMass m).mp hm).2.le hε)
  · rw [submittedScore_eq_zero_of_empty q φ d rl pnorm K ε μMin rlMinMass w0
      (Finset.not_nonempty_iff_eq_empty.mp hM)]

/-- When `w0 d` is directionally feasible for budget `K` and `0 < ε`, `submittedScore < 1`. -/
theorem submittedScore_lt_one (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ) {ε : ℝ}
    (μMin rlMinMass : ℝ) {w0 : Direction → CanonicalCell 𝒬 → ℝ}
    (hε : 0 < ε) (hw : IsDirectionalCalendarFeasible q φ K (w0 d)) :
    submittedScore q φ d rl pnorm K ε μMin rlMinMass w0 < 1 := by
  by_cases hM : (activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass).Nonempty
  · rw [submittedScore_eq_inf'_of_nonempty q φ d rl pnorm K ε μMin rlMinMass w0 hM]
    obtain ⟨m, hm⟩ := hM; refine (Finset.inf'_le _ hm).trans_lt ?_
    have hV := ((mem_activeCoreEvidenceSet_iff q φ d rl pnorm K ε μMin rlMinMass m).mp hm).2
    have hle := calendarEvidenceValue_le_singleDirectionOracle q φ K
      (cellEvidence q φ m d rl pnorm) hw
    rw [div_lt_one (add_pos hV hε)]; linarith
  · rw [submittedScore_eq_zero_of_empty q φ d rl pnorm K ε μMin rlMinMass w0
      (Finset.not_nonempty_iff_eq_empty.mp hM)]; exact zero_lt_one

/-- Repaired directional retained-value score `H_{R,nyd}`, guarded to `0` when empty. -/
noncomputable def repairedScore (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) (wR : Direction → CanonicalCell 𝒬 → ℝ) : ℝ :=
  submittedScore q φ d rl pnorm K ε μMin rlMinMass wR
lemma repairedScore_def (d : Direction) (rl pnorm : ℋ → ℝ) (K : ℕ)
    (ε μMin rlMinMass : ℝ) (wR : Direction → CanonicalCell 𝒬 → ℝ) :
    repairedScore q φ d rl pnorm K ε μMin rlMinMass wR =
      let M := activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass
      if h : M.Nonempty then M.inf' h fun m ↦
        calendarEvidenceValue (cellEvidence q φ m d rl pnorm) (wR d) /
          (singleDirectionOracle q φ K (cellEvidence q φ m d rl pnorm) + ε)
      else 0 := rfl
/-- Repaired score `H_{R,nyd}` is nonnegative when `0 ≤ ε`, `pnorm ∈ [0, 1]`, and `wR d ≥ 0`. -/
theorem repairedScore_nonneg (d : Direction) {rl pnorm : ℋ → ℝ} (K : ℕ) {ε : ℝ}
    (μMin rlMinMass : ℝ) {wR : Direction → CanonicalCell 𝒬 → ℝ}
    (hε : 0 ≤ ε) (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ j, 0 ≤ wR d j) :
    0 ≤ repairedScore q φ d rl pnorm K ε μMin rlMinMass wR :=
  submittedScore_nonneg q φ d K μMin rlMinMass hε hp hw
end ActiveAndSubmitted

/-! ### 4. Bounded repair and joint oracle -/

section JointRepairAndOracle
/-- Edit-distance repair radius `B_{0y} = \lfloor \alpha_{\mathrm{rep}} |\mathcal{H}_y| \rfloor`.
-/
noncomputable def repairRadius (αRep : ℝ) (hcard : ℕ) : ℕ := Nat.floor (αRep * (hcard : ℝ))
lemma repairRadius_def (αRep : ℝ) (hcard : ℕ) :
    repairRadius αRep hcard = Nat.floor (αRep * (hcard : ℝ)) := rfl
/-- When `0 ≤ αRep`, the cast repair radius is at most `αRep * hcard`. -/
theorem repairRadius_cast_le {αRep : ℝ} (hα : 0 ≤ αRep) (hcard : ℕ) :
    (repairRadius αRep hcard : ℝ) ≤ αRep * (hcard : ℝ) := by
  rw [repairRadius_def]; exact Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg hcard))

/-- Pair indicator calendar `Direction → CanonicalCell 𝒬 → ℝ` from `(A_imp, A_exp)`. -/
def pairIndicator {𝒬 : Type*} [DecidableEq 𝒬]
    (p : Finset (CanonicalCell 𝒬) × Finset (CanonicalCell 𝒬))
    (d : Direction) (j : CanonicalCell 𝒬) : ℝ :=
  match d with | .imp => cellIndicator p.1 j | .exp => cellIndicator p.2 j
lemma pairIndicator_def {𝒬 : Type*} [DecidableEq 𝒬]
    (p : Finset (CanonicalCell 𝒬) × Finset (CanonicalCell 𝒬)) (d : Direction)
    (j : CanonicalCell 𝒬) : pairIndicator p d j =
      match d with | .imp => cellIndicator p.1 j | .exp => cellIndicator p.2 j := rfl

variable {ℋ 𝒬 : Type*} [Fintype ℋ] [Fintype 𝒬] [DecidableEq 𝒬] (q : ℋ → 𝒬) (φ : ℋ → Fin 168)

/-- Occupancy-weighted directional repair edit distance between joint calendars `w` and `w0`. -/
def repairDistance (w w0 : Direction → CanonicalCell 𝒬 → ℝ) : ℝ :=
  ∑ d : Direction, ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * |w d j - w0 d j|
lemma repairDistance_def (w w0 : Direction → CanonicalCell 𝒬 → ℝ) : repairDistance q φ w w0 =
    ∑ d : Direction, ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * |w d j - w0 d j| := rfl
/-- Repair distance is always nonnegative. -/
theorem repairDistance_nonneg (w w0 : Direction → CanonicalCell 𝒬 → ℝ) :
    0 ≤ repairDistance q φ w w0 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
/-- Repair distance from a calendar to itself is `0`. -/
@[simp] theorem repairDistance_self (w : Direction → CanonicalCell 𝒬 → ℝ) :
    repairDistance q φ w w = 0 := by simp [repairDistance_def]
/-- Repair distance is symmetric in its two joint calendars. -/
theorem repairDistance_symm (w₁ w₂ : Direction → CanonicalCell 𝒬 → ℝ) :
    repairDistance q φ w₁ w₂ = repairDistance q φ w₂ w₁ := by
  rw [repairDistance_def, repairDistance_def]
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [abs_sub_comm]
/-- Repair distance satisfies the triangle inequality. -/
theorem repairDistance_triangle (w₁ w₂ w₃ : Direction → CanonicalCell 𝒬 → ℝ) :
    repairDistance q φ w₁ w₃ ≤ repairDistance q φ w₁ w₂ + repairDistance q φ w₂ w₃ := by
  rw [repairDistance_def, repairDistance_def, repairDistance_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (Nat.cast_nonneg _)

/-- Switching cell `j₀` from import to export adds `2 * cellOccupancy q φ j₀` to distance. -/
theorem repairDistance_swap_cell (w0 w w' : Direction → CanonicalCell 𝒬 → ℝ)
    (j₀ : CanonicalCell 𝒬) (hw0Imp : w0 .imp j₀ = 1) (hw0Exp : w0 .exp j₀ = 0)
    (hwImp : w .imp j₀ = 1) (hwExp : w .exp j₀ = 0)
    (hw'Imp : w' .imp j₀ = 0) (hw'Exp : w' .exp j₀ = 1)
    (hoff : ∀ d j, j ≠ j₀ → w' d j = w d j) :
    repairDistance q φ w' w0 = repairDistance q φ w w0 + 2 * (cellOccupancy q φ j₀ : ℝ) := by
  rw [repairDistance_def, repairDistance_def, sum_direction, sum_direction]
  have hsplit : ∀ f : CanonicalCell 𝒬 → ℝ, ∑ j, f j = f j₀ + ∑ j ∈ Finset.univ.erase j₀, f j :=
    fun f ↦ (Finset.add_sum_erase _ f (Finset.mem_univ j₀)).symm
  rw [hsplit (fun j ↦ (cellOccupancy q φ j : ℝ) * |w' .imp j - w0 .imp j|),
    hsplit (fun j ↦ (cellOccupancy q φ j : ℝ) * |w' .exp j - w0 .exp j|),
    hsplit (fun j ↦ (cellOccupancy q φ j : ℝ) * |w .imp j - w0 .imp j|),
    hsplit (fun j ↦ (cellOccupancy q φ j : ℝ) * |w .exp j - w0 .exp j|)]
  have hE : ∀ d, ∑ j ∈ Finset.univ.erase j₀, (cellOccupancy q φ j : ℝ) * |w' d j - w0 d j| =
      ∑ j ∈ Finset.univ.erase j₀, (cellOccupancy q φ j : ℝ) * |w d j - w0 d j| := fun d ↦
    Finset.sum_congr rfl fun j hj ↦ by rw [hoff d j (Finset.mem_erase.mp hj).1]
  rw [hE .imp, hE .exp, hw0Imp, hw0Exp, hwImp, hwExp, hw'Imp, hw'Exp]; norm_num; ring

/-- Joint admissibility of `w`: binary per direction, non-overlapping per cell, and within `K`. -/
def IsJointAdmissible (K : ℕ) (w : Direction → CanonicalCell 𝒬 → ℝ) : Prop :=
  (∀ d : Direction, UnitCommitment.IsBinaryVec (w d)) ∧
    (∀ j : CanonicalCell 𝒬, w .imp j + w .exp j ≤ 1) ∧
    ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * (w .imp j + w .exp j) ≤ (K : ℝ)
lemma isJointAdmissible_def (K : ℕ) (w : Direction → CanonicalCell 𝒬 → ℝ) :
    IsJointAdmissible q φ K w = ((∀ d : Direction, UnitCommitment.IsBinaryVec (w d)) ∧
      (∀ j : CanonicalCell 𝒬, w .imp j + w .exp j ≤ 1) ∧
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * (w .imp j + w .exp j) ≤ (K : ℝ)) := rfl
@[simp, grind =] lemma isJointAdmissible_iff (K : ℕ) (w : Direction → CanonicalCell 𝒬 → ℝ) :
    IsJointAdmissible q φ K w ↔ (∀ d : Direction, UnitCommitment.IsBinaryVec (w d)) ∧
      (∀ j : CanonicalCell 𝒬, w .imp j + w .exp j ≤ 1) ∧
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * (w .imp j + w .exp j) ≤ (K : ℝ) :=
  Iff.rfl
/-- The zero joint calendar is always jointly admissible. -/
theorem isJointAdmissible_zero (K : ℕ) : IsJointAdmissible q φ K 0 :=
  ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by norm_num, by simp [Nat.cast_nonneg]⟩

/-- Every direction of a jointly admissible calendar is directionally feasible for `K`. -/
theorem IsJointAdmissible.isDirectionalCalendarFeasible {q : ℋ → 𝒬} {φ : ℋ → Fin 168}
    {K : ℕ} {w : Direction → CanonicalCell 𝒬 → ℝ} (hw : IsJointAdmissible q φ K w)
    (d : Direction) : IsDirectionalCalendarFeasible q φ K (w d) := by
  refine ⟨hw.1 d, le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hw.2.2⟩
  have hn : ∀ d' : Direction, 0 ≤ w d' j := fun d' ↦ by rcases hw.1 d' j with h0 | h1 <;> linarith
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  cases d <;> [exact le_add_of_nonneg_right (hn .exp); exact le_add_of_nonneg_left (hn .imp)]

/-- Joint admissibility with `K = annualBudget α |ℋ|` coincides with `IsJointCalendarFeasible`. -/
theorem isJointAdmissible_annualBudget_iff (α : ℝ) (w : Direction → CanonicalCell 𝒬 → ℝ) :
    IsJointAdmissible q φ (annualBudget α (Fintype.card ℋ)) w ↔
      IsJointCalendarFeasible q φ α (w .imp) (w .exp) := by
  rw [isJointAdmissible_iff, isJointCalendarFeasible_iff]
  exact ⟨fun ⟨hb, hn, hbd⟩ ↦ ⟨hb .imp, hb .exp, hn, hbd⟩,
    fun ⟨hi, he, hn, hbd⟩ ↦ ⟨fun d ↦ by cases d <;> assumption, hn, hbd⟩⟩

/-- Bounded-repair neighborhood `\mathcal{R}_{B_0}(w^0)`. -/
def IsInRepairNeighborhood (K B0 : ℕ) (w w0 : Direction → CanonicalCell 𝒬 → ℝ) : Prop :=
  IsJointAdmissible q φ K w ∧ repairDistance q φ w w0 ≤ (B0 : ℝ)
lemma isInRepairNeighborhood_def (K B0 : ℕ) (w w0 : Direction → CanonicalCell 𝒬 → ℝ) :
    IsInRepairNeighborhood q φ K B0 w w0 =
      (IsJointAdmissible q φ K w ∧ repairDistance q φ w w0 ≤ (B0 : ℝ)) := rfl
@[simp, grind =] lemma isInRepairNeighborhood_iff (K B0 : ℕ)
    (w w0 : Direction → CanonicalCell 𝒬 → ℝ) : IsInRepairNeighborhood q φ K B0 w w0 ↔
      IsJointAdmissible q φ K w ∧ repairDistance q φ w w0 ≤ (B0 : ℝ) := Iff.rfl
/-- Any jointly admissible `w0` lies in its own repair neighborhood for every radius `B0`. -/
theorem isInRepairNeighborhood_self_of_isJointAdmissible {q : ℋ → 𝒬} {φ : ℋ → Fin 168}
    {K : ℕ} (B0 : ℕ) {w0 : Direction → CanonicalCell 𝒬 → ℝ} (hw0 : IsJointAdmissible q φ K w0) :
    IsInRepairNeighborhood q φ K B0 w0 w0 := ⟨hw0, by simp [Nat.cast_nonneg]⟩

/-- Finite set of jointly admissible canonical-cell subset pairs `(A_imp, A_exp)`. -/
def feasibleJointPairs (K : ℕ) : Finset (Finset (CanonicalCell 𝒬) × Finset (CanonicalCell 𝒬)) :=
  ((Finset.univ : Finset (CanonicalCell 𝒬)).powerset ×ˢ
    (Finset.univ : Finset (CanonicalCell 𝒬)).powerset).filter fun p ↦
      Disjoint p.1 p.2 ∧ ∑ j ∈ p.1 ∪ p.2, cellOccupancy q φ j ≤ K
lemma feasibleJointPairs_nonempty (K : ℕ) : (feasibleJointPairs q φ K).Nonempty :=
  ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
     Finset.mem_powerset.mpr (Finset.empty_subset _)⟩, by simp⟩⟩
lemma mem_feasibleJointPairs_iff (K : ℕ) (p : Finset (CanonicalCell 𝒬) × Finset (CanonicalCell 𝒬)) :
    p ∈ feasibleJointPairs q φ K ↔
      Disjoint p.1 p.2 ∧ ∑ j ∈ p.1 ∪ p.2, cellOccupancy q φ j ≤ K := by
  rw [feasibleJointPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
    Finset.mem_powerset]; simp [Finset.subset_univ]

private lemma sum_cellOccupancy_pairIndicator {A B : Finset (CanonicalCell 𝒬)}
    (hdisj : Disjoint A B) : ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) *
      (pairIndicator (A, B) .imp j + pairIndicator (A, B) .exp j) =
      ((∑ j ∈ A ∪ B, cellOccupancy q φ j : ℕ) : ℝ) := by
  simp only [pairIndicator_def, mul_add, Finset.sum_add_distrib, cellIndicator_def, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, Finset.sum_union hdisj]

private lemma isJointAdmissible_pairIndicator {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {K : ℕ}
    {p : Finset (CanonicalCell 𝒬) × Finset (CanonicalCell 𝒬)}
    (hp : p ∈ feasibleJointPairs q φ K) : IsJointAdmissible q φ K (pairIndicator p) := by
  obtain ⟨hdisj, hbud⟩ := (mem_feasibleJointPairs_iff q φ K p).mp hp
  refine ⟨fun d j ↦ ?_, fun j ↦ ?_, ?_⟩
  · cases d <;> by_cases hj : j ∈ p.1 <;> by_cases hj2 : j ∈ p.2 <;>
      simp [pairIndicator_def, cellIndicator_def, hj, hj2]
  · by_cases hj1 : j ∈ p.1 <;> by_cases hj2 : j ∈ p.2
    · exact absurd (Finset.disjoint_left.mp hdisj hj1 hj2) id
    · simp [pairIndicator_def, cellIndicator_def, hj1, hj2]
    · simp [pairIndicator_def, cellIndicator_def, hj1, hj2]
    · simp [pairIndicator_def, cellIndicator_def, hj1, hj2]
  · rw [sum_cellOccupancy_pairIndicator q φ hdisj]; exact Nat.cast_le.mpr hbud

private lemma exists_pair_mem_feasibleJointPairs {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {K : ℕ}
    {w : Direction → CanonicalCell 𝒬 → ℝ} (hw : IsJointAdmissible q φ K w) :
    ∃ p ∈ feasibleJointPairs q φ K, w = pairIndicator p := by
  classical
  let A := Finset.univ.filter fun j ↦ w .imp j = 1
  let B := Finset.univ.filter fun j ↦ w .exp j = 1
  have hw_eq : w = pairIndicator (A, B) := by
    ext d j; cases d
    · rcases hw.1 .imp j with h0 | h1
      · have hj : j ∉ A := by simp [A, h0]
        simp [pairIndicator_def, cellIndicator_def, hj, h0]
      · have hj : j ∈ A := by simp [A, h1]
        simp [pairIndicator_def, cellIndicator_def, hj, h1]
    · rcases hw.1 .exp j with h0 | h1
      · have hj : j ∉ B := by simp [B, h0]
        simp [pairIndicator_def, cellIndicator_def, hj, h0]
      · have hj : j ∈ B := by simp [B, h1]
        simp [pairIndicator_def, cellIndicator_def, hj, h1]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB ↦ by
    have h1 : w .imp j = 1 := (Finset.mem_filter.mp hjA).2
    have h2 : w .exp j = 1 := (Finset.mem_filter.mp hjB).2
    linarith [hw.2.1 j]
  have hsum : ((∑ j ∈ A ∪ B, cellOccupancy q φ j : ℕ) : ℝ) =
      ∑ j : CanonicalCell 𝒬, (cellOccupancy q φ j : ℝ) * (w .imp j + w .exp j) := by
    rw [hw_eq]; exact (sum_cellOccupancy_pairIndicator q φ hdisj).symm
  exact ⟨(A, B), (mem_feasibleJointPairs_iff q φ K (A, B)).mpr
    ⟨hdisj, Nat.cast_le.mp (hsum.symm ▸ hw.2.2)⟩, hw_eq⟩

/-- Finite set of feasible bounded-repair canonical-cell pairs `(A_imp, A_exp)`. -/
noncomputable def feasibleRepairPairs (K B0 : ℕ) (w0 : Direction → CanonicalCell 𝒬 → ℝ) :
    Finset (Finset (CanonicalCell 𝒬) × Finset (CanonicalCell 𝒬)) :=
  @Finset.filter (Finset (CanonicalCell 𝒬) × Finset (CanonicalCell 𝒬))
    (fun p ↦ repairDistance q φ (pairIndicator p) w0 ≤ (B0 : ℝ))
    (Classical.decPred _) (feasibleJointPairs q φ K)

section EpigraphAndMax
variable [Nonempty ℋ] (rl pnorm : ℋ → ℝ) (K : ℕ)

/-- Joint active evidence index set `\mathcal{I}_{ny}`. -/
noncomputable def jointEvidenceIndex (ε μMin rlMinMass : ℝ) :
    Finset (Direction × EvidenceComponent) :=
  @Finset.filter (Direction × EvidenceComponent)
    (fun p ↦ p.2 ∈ activeCoreEvidenceSet q φ p.1 rl pnorm K ε μMin rlMinMass)
    (Classical.decPred _) Finset.univ
lemma jointEvidenceIndex_def (ε μMin rlMinMass : ℝ) :
    jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass =
      @Finset.filter (Direction × EvidenceComponent)
        (fun p ↦ p.2 ∈ activeCoreEvidenceSet q φ p.1 rl pnorm K ε μMin rlMinMass)
        (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] lemma mem_jointEvidenceIndex_iff (ε μMin rlMinMass : ℝ)
    (p : Direction × EvidenceComponent) :
    p ∈ jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass ↔
      p.2 ∈ activeCoreEvidenceSet q φ p.1 rl pnorm K ε μMin rlMinMass := by
  rw [jointEvidenceIndex_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]

/-- Bounded-repair epigraph feasibility `(w, z)` for `eq:stageB_common_repair`. -/
def IsRepairEpigraphFeasible (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    (w0 w : Direction → CanonicalCell 𝒬 → ℝ) (z : ℝ) : Prop :=
  IsInRepairNeighborhood q φ K B0 w w0 ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ p ∈ jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass,
      z * singleDirectionOracle q φ K (cellEvidence q φ p.2 p.1 rl pnorm) ≤
        calendarEvidenceValue (cellEvidence q φ p.2 p.1 rl pnorm) (w p.1)
lemma isRepairEpigraphFeasible_def (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    (w0 w : Direction → CanonicalCell 𝒬 → ℝ) (z : ℝ) :
    IsRepairEpigraphFeasible q φ rl pnorm K B0 ε μMin rlMinMass w0 w z =
      (IsInRepairNeighborhood q φ K B0 w w0 ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧
       ∀ p ∈ jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass,
         z * singleDirectionOracle q φ K (cellEvidence q φ p.2 p.1 rl pnorm) ≤
           calendarEvidenceValue (cellEvidence q φ p.2 p.1 rl pnorm) (w p.1)) := rfl

/-- Joint-oracle epigraph feasibility `(w, z)` for `eq:stageB_joint_oracle`. -/
def IsJointOracleEpigraphFeasible (ε μMin rlMinMass : ℝ)
    (w : Direction → CanonicalCell 𝒬 → ℝ) (z : ℝ) : Prop :=
  IsJointAdmissible q φ K w ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ p ∈ jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass,
      z * singleDirectionOracle q φ K (cellEvidence q φ p.2 p.1 rl pnorm) ≤
        calendarEvidenceValue (cellEvidence q φ p.2 p.1 rl pnorm) (w p.1)
lemma isJointOracleEpigraphFeasible_def (ε μMin rlMinMass : ℝ)
    (w : Direction → CanonicalCell 𝒬 → ℝ) (z : ℝ) :
    IsJointOracleEpigraphFeasible q φ rl pnorm K ε μMin rlMinMass w z =
      (IsJointAdmissible q φ K w ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧
       ∀ p ∈ jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass,
         z * singleDirectionOracle q φ K (cellEvidence q φ p.2 p.1 rl pnorm) ≤
           calendarEvidenceValue (cellEvidence q φ p.2 p.1 rl pnorm) (w p.1)) := rfl

/-- Any bounded-repair feasible `(w, z)` is also joint-oracle feasible. -/
theorem IsRepairEpigraphFeasible.isJointOracleEpigraphFeasible
    {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {rl pnorm : ℋ → ℝ} {K B0 : ℕ} {ε μMin rlMinMass : ℝ}
    {w0 w : Direction → CanonicalCell 𝒬 → ℝ} {z : ℝ}
    (h : IsRepairEpigraphFeasible q φ rl pnorm K B0 ε μMin rlMinMass w0 w z) :
    IsJointOracleEpigraphFeasible q φ rl pnorm K ε μMin rlMinMass w z := ⟨h.1.1, h.2⟩

/-- Closed-form joint min-ratio `min_{(d,m) \in \mathcal{I}} min 1 (V(w_d) / V^\star)`. -/
noncomputable def jointMinRatio (ε μMin rlMinMass : ℝ)
    (w : Direction → CanonicalCell 𝒬 → ℝ) : ℝ :=
  let I := jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass
  if hI : I.Nonempty then I.inf' hI fun p ↦ min 1
    (calendarEvidenceValue (cellEvidence q φ p.2 p.1 rl pnorm) (w p.1) /
      singleDirectionOracle q φ K (cellEvidence q φ p.2 p.1 rl pnorm))
  else 1
lemma jointMinRatio_def (ε μMin rlMinMass : ℝ) (w : Direction → CanonicalCell 𝒬 → ℝ) :
    jointMinRatio q φ rl pnorm K ε μMin rlMinMass w =
      let I := jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass
      if hI : I.Nonempty then I.inf' hI fun p ↦ min 1
        (calendarEvidenceValue (cellEvidence q φ p.2 p.1 rl pnorm) (w p.1) /
          singleDirectionOracle q φ K (cellEvidence q φ p.2 p.1 rl pnorm))
      else 1 := rfl
/-- `jointMinRatio` is at most `1`. -/
theorem jointMinRatio_le_one (ε μMin rlMinMass : ℝ) (w : Direction → CanonicalCell 𝒬 → ℝ) :
    jointMinRatio q φ rl pnorm K ε μMin rlMinMass w ≤ 1 := by
  rw [jointMinRatio_def]; dsimp only; split_ifs with hI
  · obtain ⟨p, hp⟩ := hI; exact (Finset.inf'_le _ hp).trans (min_le_left _ _)
  · exact le_rfl

/-- `jointMinRatio` is nonnegative when `pnorm ∈ [0, 1]` and `w` is entrywise nonnegative. -/
theorem jointMinRatio_nonneg {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {rl pnorm : ℋ → ℝ} {K : ℕ}
    (ε μMin rlMinMass : ℝ) {w : Direction → CanonicalCell 𝒬 → ℝ}
    (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ d j, 0 ≤ w d j) :
    0 ≤ jointMinRatio q φ rl pnorm K ε μMin rlMinMass w := by
  rw [jointMinRatio_def]; dsimp only; split_ifs with hI
  · refine Finset.le_inf' hI _ fun p hpMem ↦ le_min zero_le_one (div_nonneg
      (calendarEvidenceValue_nonneg (cellEvidence_nonneg q φ p.2 p.1 hp) (hw p.1)) ?_)
    exact ((mem_activeCoreEvidenceSet_iff q φ p.1 rl pnorm K ε μMin rlMinMass p.2).mp
      ((mem_jointEvidenceIndex_iff q φ rl pnorm K ε μMin rlMinMass p).mp hpMem)).2.le
  · exact zero_le_one

private lemma epigraph_constraints_iff_le_jointMinRatio (ε μMin rlMinMass : ℝ)
    (w : Direction → CanonicalCell 𝒬 → ℝ) (z : ℝ) :
    (z ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ p ∈ jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass,
        z * singleDirectionOracle q φ K (cellEvidence q φ p.2 p.1 rl pnorm) ≤
          calendarEvidenceValue (cellEvidence q φ p.2 p.1 rl pnorm) (w p.1)) ↔
      0 ≤ z ∧ z ≤ jointMinRatio q φ rl pnorm K ε μMin rlMinMass w := by
  rw [jointMinRatio_def]; dsimp only; split_ifs with hI
  · have hVpos : ∀ p ∈ jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass,
        0 < singleDirectionOracle q φ K (cellEvidence q φ p.2 p.1 rl pnorm) := fun p hp ↦
      ((mem_activeCoreEvidenceSet_iff q φ p.1 rl pnorm K ε μMin rlMinMass p.2).mp
        ((mem_jointEvidenceIndex_iff q φ rl pnorm K ε μMin rlMinMass p).mp hp)).2
    refine ⟨fun ⟨⟨hz0, hz1⟩, hcov⟩ ↦ ⟨hz0, Finset.le_inf' hI _ fun p hp ↦
      le_min hz1 ((le_div_iff₀ (hVpos p hp)).mpr (hcov p hp))⟩, fun ⟨hz0, hzInf⟩ ↦ ?_⟩
    obtain ⟨p₀, hp₀⟩ := hI
    exact ⟨⟨hz0, hzInf.trans ((Finset.inf'_le _ hp₀).trans (min_le_left _ _))⟩, fun p hp ↦
      (le_div_iff₀ (hVpos p hp)).mp
        (hzInf.trans ((Finset.inf'_le _ hp).trans (min_le_right _ _)))⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

/-- Characterization of `IsRepairEpigraphFeasible` via `jointMinRatio` for `w` in `ℛ_{B0}`. -/
theorem isRepairEpigraphFeasible_iff_le_jointMinRatio (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    {w0 w : Direction → CanonicalCell 𝒬 → ℝ}
    (hw : IsInRepairNeighborhood q φ K B0 w w0) (z : ℝ) :
    IsRepairEpigraphFeasible q φ rl pnorm K B0 ε μMin rlMinMass w0 w z ↔
      0 ≤ z ∧ z ≤ jointMinRatio q φ rl pnorm K ε μMin rlMinMass w := by
  rw [isRepairEpigraphFeasible_def]; simp only [hw, true_and]
  exact epigraph_constraints_iff_le_jointMinRatio q φ rl pnorm K ε μMin rlMinMass w z

/-- Characterization of `IsJointOracleEpigraphFeasible` via `jointMinRatio`. -/
theorem isJointOracleEpigraphFeasible_iff_le_jointMinRatio (ε μMin rlMinMass : ℝ)
    {w : Direction → CanonicalCell 𝒬 → ℝ} (hw : IsJointAdmissible q φ K w) (z : ℝ) :
    IsJointOracleEpigraphFeasible q φ rl pnorm K ε μMin rlMinMass w z ↔
      0 ≤ z ∧ z ≤ jointMinRatio q φ rl pnorm K ε μMin rlMinMass w := by
  rw [isJointOracleEpigraphFeasible_def]; simp only [hw, true_and]
  exact epigraph_constraints_iff_le_jointMinRatio q φ rl pnorm K ε μMin rlMinMass w z

/-- Constructive joint-oracle optimal value `H^{J,\star}_{ny}`. -/
noncomputable def jointOracleMax (ε μMin rlMinMass : ℝ) : ℝ :=
  (feasibleJointPairs q φ K).sup' (feasibleJointPairs_nonempty q φ K) fun p ↦
    jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator p)
lemma jointOracleMax_def (ε μMin rlMinMass : ℝ) :
    jointOracleMax q φ rl pnorm K ε μMin rlMinMass =
      (feasibleJointPairs q φ K).sup' (feasibleJointPairs_nonempty q φ K) fun p ↦
        jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator p) := rfl

/-- Constructive bounded-repair optimal value `H^{R,\star}_{ny}`, guarded to `0` when empty. -/
noncomputable def boundedRepairMax (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    (w0 : Direction → CanonicalCell 𝒬 → ℝ) : ℝ :=
  let R := feasibleRepairPairs q φ K B0 w0
  if hR : R.Nonempty then
    R.sup' hR fun p ↦ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator p)
  else 0
lemma boundedRepairMax_def (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    (w0 : Direction → CanonicalCell 𝒬 → ℝ) :
    boundedRepairMax q φ rl pnorm K B0 ε μMin rlMinMass w0 =
      let R := feasibleRepairPairs q φ K B0 w0
      if hR : R.Nonempty then
        R.sup' hR fun p ↦ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator p)
      else 0 := rfl

private lemma jointMinRatio_zero_nonneg (ε μMin rlMinMass : ℝ) :
    0 ≤ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator (∅, ∅)) := by
  rw [jointMinRatio_def]; dsimp only; split_ifs with hI
  · refine Finset.le_inf' hI _ fun p _ ↦ le_min zero_le_one ?_
    have hzero : calendarEvidenceValue (cellEvidence q φ p.2 p.1 rl pnorm)
        (pairIndicator (∅, ∅) p.1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by cases p.1 <;> simp [pairIndicator_def, cellIndicator_def]
    rw [hzero, zero_div]
  · exact zero_le_one

/-- `jointOracleMax` is always nonnegative (`w = 0, z = 0` is feasible). -/
theorem jointOracleMax_nonneg (ε μMin rlMinMass : ℝ) :
    0 ≤ jointOracleMax q φ rl pnorm K ε μMin rlMinMass := by
  have hmem : (∅, ∅) ∈ feasibleJointPairs q φ K :=
    (mem_feasibleJointPairs_iff q φ K (∅, ∅)).mpr ⟨Finset.disjoint_empty_left _, by simp⟩
  rw [jointOracleMax_def]
  exact (jointMinRatio_zero_nonneg q φ rl pnorm K ε μMin rlMinMass).trans
    (Finset.le_sup' (fun p ↦ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator p)) hmem)

/-- Every joint-oracle feasible `(w, z)` has `z ≤ jointOracleMax`. -/
theorem le_jointOracleMax_of_feasible (ε μMin rlMinMass : ℝ)
    {w : Direction → CanonicalCell 𝒬 → ℝ} {z : ℝ}
    (h : IsJointOracleEpigraphFeasible q φ rl pnorm K ε μMin rlMinMass w z) :
    z ≤ jointOracleMax q φ rl pnorm K ε μMin rlMinMass := by
  obtain ⟨p, hp, hw_eq⟩ := exists_pair_mem_feasibleJointPairs h.1
  have hz := ((isJointOracleEpigraphFeasible_iff_le_jointMinRatio q φ rl pnorm K ε μMin rlMinMass
    h.1 z).mp h).2
  rw [hw_eq] at hz; rw [jointOracleMax_def]
  exact hz.trans
    (Finset.le_sup' (fun r ↦ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator r)) hp)

/-- Unconditional attainment of the joint oracle `H^{J,\star}` by a feasible `(wStar, zStar)`. -/
theorem exists_jointOracleMax_attained (ε μMin rlMinMass : ℝ) :
    ∃ wStar : Direction → CanonicalCell 𝒬 → ℝ,
      IsJointOracleEpigraphFeasible q φ rl pnorm K ε μMin rlMinMass wStar
        (jointOracleMax q φ rl pnorm K ε μMin rlMinMass) := by
  obtain ⟨pStar, hpStar, hEq⟩ := Finset.exists_mem_eq_sup' (feasibleJointPairs_nonempty q φ K)
    (fun p ↦ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator p))
  refine ⟨pairIndicator pStar, (isJointOracleEpigraphFeasible_iff_le_jointMinRatio q φ rl pnorm K
    ε μMin rlMinMass (isJointAdmissible_pairIndicator hpStar) _).mpr
    ⟨jointOracleMax_nonneg q φ rl pnorm K ε μMin rlMinMass, ?_⟩⟩
  rw [jointOracleMax_def, ← hEq]

/-- Every bounded-repair feasible `(w, z)` has `z ≤ boundedRepairMax`. -/
theorem le_boundedRepairMax_of_feasible (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    {w0 w : Direction → CanonicalCell 𝒬 → ℝ} {z : ℝ}
    (h : IsRepairEpigraphFeasible q φ rl pnorm K B0 ε μMin rlMinMass w0 w z) :
    z ≤ boundedRepairMax q φ rl pnorm K B0 ε μMin rlMinMass w0 := by
  obtain ⟨p, hp, hw_eq⟩ := exists_pair_mem_feasibleJointPairs h.1.1
  have hpR : p ∈ feasibleRepairPairs q φ K B0 w0 := by
    rw [feasibleRepairPairs, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨hp, hw_eq ▸ h.1.2⟩
  have hz := ((isRepairEpigraphFeasible_iff_le_jointMinRatio q φ rl pnorm K B0 ε μMin rlMinMass
    h.1 z).mp h).2
  rw [hw_eq] at hz; rw [boundedRepairMax_def]; dsimp only; split_ifs with hR
  · exact hz.trans (Finset.le_sup'
      (fun r ↦ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator r)) hpR)
  · exact absurd ⟨p, hpR⟩ hR

/-- When the repair neighborhood is nonempty and `pnorm ∈ [0, 1]`, `boundedRepairMax` is attained
by a feasible repair pair. -/
theorem exists_boundedRepairMax_attained {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {rl pnorm : ℋ → ℝ}
    {K : ℕ} (B0 : ℕ) (ε μMin rlMinMass : ℝ) (w0 : Direction → CanonicalCell 𝒬 → ℝ)
    (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1)
    (hne : ∃ w, IsInRepairNeighborhood q φ K B0 w w0) :
    ∃ wStar : Direction → CanonicalCell 𝒬 → ℝ,
      IsRepairEpigraphFeasible q φ rl pnorm K B0 ε μMin rlMinMass w0 wStar
        (boundedRepairMax q φ rl pnorm K B0 ε μMin rlMinMass w0) := by
  obtain ⟨w, hw⟩ := hne; obtain ⟨p, hpJ, hw_eq⟩ := exists_pair_mem_feasibleJointPairs hw.1
  have hR : (feasibleRepairPairs q φ K B0 w0).Nonempty := ⟨p, by
    rw [feasibleRepairPairs, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨hpJ, hw_eq ▸ hw.2⟩⟩
  obtain ⟨pStar, hpStar, hEq⟩ := Finset.exists_mem_eq_sup' hR
    (fun r ↦ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator r))
  rw [feasibleRepairPairs, @Finset.mem_filter _ _ (Classical.decPred _)] at hpStar
  have hnb : IsInRepairNeighborhood q φ K B0 (pairIndicator pStar) w0 :=
    ⟨isJointAdmissible_pairIndicator hpStar.1, hpStar.2⟩
  have hnonneg : 0 ≤ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator pStar) :=
    jointMinRatio_nonneg ε μMin rlMinMass hp fun d j ↦ by
      rcases hnb.1.1 d j with h0 | h1 <;> linarith
  refine ⟨pairIndicator pStar, (isRepairEpigraphFeasible_iff_le_jointMinRatio q φ rl pnorm K B0
    ε μMin rlMinMass hnb _).mpr ?_⟩
  rw [boundedRepairMax_def]; dsimp only; split_ifs; rw [← hEq] at hnonneg
  exact ⟨hnonneg, hEq.le⟩

/-- When `w0` is jointly admissible and `pnorm ∈ [0, 1]`, `boundedRepairMax` is attained. -/
theorem exists_boundedRepairMax_attained_of_isJointAdmissible {q : ℋ → 𝒬} {φ : ℋ → Fin 168}
    {rl pnorm : ℋ → ℝ} {K : ℕ} (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    {w0 : Direction → CanonicalCell 𝒬 → ℝ}
    (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (hw0 : IsJointAdmissible q φ K w0) :
    ∃ wStar : Direction → CanonicalCell 𝒬 → ℝ,
      IsRepairEpigraphFeasible q φ rl pnorm K B0 ε μMin rlMinMass w0 wStar
        (boundedRepairMax q φ rl pnorm K B0 ε μMin rlMinMass w0) :=
  exists_boundedRepairMax_attained B0 ε μMin rlMinMass w0 hp
    ⟨w0, isInRepairNeighborhood_self_of_isJointAdmissible B0 hw0⟩

/-- Oracle relaxation dominance: `boundedRepairMax ≤ jointOracleMax`. -/
theorem boundedRepairMax_le_jointOracleMax (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    (w0 : Direction → CanonicalCell 𝒬 → ℝ) :
    boundedRepairMax q φ rl pnorm K B0 ε μMin rlMinMass w0 ≤
      jointOracleMax q φ rl pnorm K ε μMin rlMinMass := by
  rw [boundedRepairMax_def]; dsimp only; split_ifs with hR
  · refine Finset.sup'_le hR _ fun p hp ↦ ?_
    rw [feasibleRepairPairs, @Finset.mem_filter _ _ (Classical.decPred _)] at hp
    rw [jointOracleMax_def]
    exact Finset.le_sup'
      (fun r ↦ jointMinRatio q φ rl pnorm K ε μMin rlMinMass (pairIndicator r)) hp.1
  · exact jointOracleMax_nonneg q φ rl pnorm K ε μMin rlMinMass

/-- A joint-oracle conflict (`H^{J,\star} < \rho_0`) rules out any repair reaching `\rho_0`. -/
theorem not_repair_pass_of_jointConflict (B0 : ℕ) (ε μMin rlMinMass : ℝ)
    (w0 : Direction → CanonicalCell 𝒬 → ℝ) {ρ0 : ℝ}
    (hconf : jointOracleMax q φ rl pnorm K ε μMin rlMinMass < ρ0) :
    ¬ ∃ w z, IsRepairEpigraphFeasible q φ rl pnorm K B0 ε μMin rlMinMass w0 w z ∧ ρ0 ≤ z := by
  rintro ⟨w, z, hfeas, hz⟩
  linarith [le_jointOracleMax_of_feasible q φ rl pnorm K ε μMin rlMinMass
    hfeas.isJointOracleEpigraphFeasible]

private lemma repairedScore_le_min_one_of_mem {q : ℋ → 𝒬} {φ : ℋ → Fin 168} {d : Direction}
    {rl pnorm : ℋ → ℝ} {K : ℕ} {ε μMin rlMinMass : ℝ}
    {wR : Direction → CanonicalCell 𝒬 → ℝ}
    (hε : 0 ≤ ε) (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (hwR : IsJointAdmissible q φ K wR)
    {m : EvidenceComponent} (hm : m ∈ activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass) :
    repairedScore q φ d rl pnorm K ε μMin rlMinMass wR ≤
      min 1 (calendarEvidenceValue (cellEvidence q φ m d rl pnorm) (wR d) /
        singleDirectionOracle q φ K (cellEvidence q φ m d rl pnorm)) := by
  have hEq : repairedScore q φ d rl pnorm K ε μMin rlMinMass wR =
      submittedScore q φ d rl pnorm K ε μMin rlMinMass wR := rfl
  rw [hEq, submittedScore_eq_inf'_of_nonempty q φ d rl pnorm K ε μMin rlMinMass wR ⟨m, hm⟩]
  refine (Finset.inf'_le _ hm).trans ?_
  have hV := ((mem_activeCoreEvidenceSet_iff q φ d rl pnorm K ε μMin rlMinMass m).mp hm).2
  have h0 : 0 ≤ calendarEvidenceValue (cellEvidence q φ m d rl pnorm) (wR d) :=
    calendarEvidenceValue_nonneg (cellEvidence_nonneg q φ m d hp) fun j ↦ by
      rcases hwR.1 d j with h0 | h1 <;> linarith
  have hle := calendarEvidenceValue_le_singleDirectionOracle q φ K
    (cellEvidence q φ m d rl pnorm) (hwR.isDirectionalCalendarFeasible d)
  exact le_min ((div_le_one (add_pos_of_pos_of_nonneg hV hε)).mpr (by linarith))
    (div_le_div_of_nonneg_left h0 hV (le_add_of_nonneg_right hε))

/-- When the opposite direction has no active evidence (or the assessed direction itself is
inactive), `repairedScore` is bounded above by `jointMinRatio`. -/
theorem repairedScore_le_jointMinRatio {q : ℋ → 𝒬} {φ : ℋ → Fin 168} (d : Direction)
    {rl pnorm : ℋ → ℝ} (K : ℕ) {ε : ℝ} (μMin rlMinMass : ℝ)
    {wR : Direction → CanonicalCell 𝒬 → ℝ} (hε : 0 < ε)
    (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (hwR : IsJointAdmissible q φ K wR)
    (hEmpty : activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass = ∅ ∨
      activeCoreEvidenceSet q φ d.other rl pnorm K ε μMin rlMinMass = ∅) :
    repairedScore q φ d rl pnorm K ε μMin rlMinMass wR ≤
      jointMinRatio q φ rl pnorm K ε μMin rlMinMass wR := by
  have hEq : repairedScore q φ d rl pnorm K ε μMin rlMinMass wR =
      submittedScore q φ d rl pnorm K ε μMin rlMinMass wR := rfl
  rcases hEmpty with hd | hother
  · rw [hEq, submittedScore_eq_zero_of_empty q φ d rl pnorm K ε μMin rlMinMass wR hd]
    exact jointMinRatio_nonneg ε μMin rlMinMass hp fun d' j ↦ by
      rcases hwR.1 d' j with h0 | h1 <;> linarith
  · rw [jointMinRatio_def]; dsimp only; split_ifs with hI
    · refine Finset.le_inf' hI _ fun p hpMem ↦ ?_
      have hm := (mem_jointEvidenceIndex_iff q φ rl pnorm K ε μMin rlMinMass p).mp hpMem
      have hdir : p.1 = d := by
        by_cases h1 : p.1 = d; · exact h1
        · have hoth : p.1 = d.other := by cases hd : d <;> cases hp1 : p.1 <;> simp_all
          rw [hoth, hother] at hm; simp at hm
      subst hdir; exact repairedScore_le_min_one_of_mem hε.le hp hwR hm
    · rw [hEq]; exact (submittedScore_lt_one q φ d rl pnorm K μMin rlMinMass hε
        (hwR.isDirectionalCalendarFeasible d)).le

/-- Whenever `jointEvidenceIndex` is nonempty and `wR` is jointly admissible, at least one
active direction has `repairedScore ≤ jointMinRatio`. -/
theorem exists_repairedScore_le_jointMinRatio {q : ℋ → 𝒬} {φ : ℋ → Fin 168}
    {rl pnorm : ℋ → ℝ} (K : ℕ) {ε : ℝ} (μMin rlMinMass : ℝ)
    {wR : Direction → CanonicalCell 𝒬 → ℝ} (hε : 0 < ε)
    (hp : ∀ s, pnorm s ∈ Set.Icc (0 : ℝ) 1) (hwR : IsJointAdmissible q φ K wR)
    (hI : (jointEvidenceIndex q φ rl pnorm K ε μMin rlMinMass).Nonempty) :
    ∃ d : Direction, (activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass).Nonempty ∧
      repairedScore q φ d rl pnorm K ε μMin rlMinMass wR ≤
        jointMinRatio q φ rl pnorm K ε μMin rlMinMass wR := by
  obtain ⟨p, hpMem, hEq⟩ := Finset.exists_mem_eq_inf' hI fun r ↦
    min 1 (calendarEvidenceValue (cellEvidence q φ r.2 r.1 rl pnorm) (wR r.1) /
      singleDirectionOracle q φ K (cellEvidence q φ r.2 r.1 rl pnorm))
  have hm := (mem_jointEvidenceIndex_iff q φ rl pnorm K ε μMin rlMinMass p).mp hpMem
  refine ⟨p.1, ⟨p.2, hm⟩, ?_⟩
  rw [jointMinRatio_def]; dsimp only; split_ifs
  exact (repairedScore_le_min_one_of_mem hε.le hp hwR hm).trans_eq hEq.symm

end EpigraphAndMax
end JointRepairAndOracle

/-! ### 5. Primary directional evidence state -/

section EvidenceStateAssignment

/-- Primary directional evidence-state assignment for Stage B. -/
noncomputable def assignEvidenceState (mat : Prop) (activeCore : Finset EvidenceComponent)
    (offered submittedJointValid : Prop) (h0 : ℝ)
    (status : RepairStatus) (repairedJointValid : Prop) (hR rho0 : ℝ) : EvidenceState :=
  let _ := Classical.propDecidable
  if ¬ mat then .noMaterialProduct else if activeCore = ∅ then .noEvidence
  else if ¬ submittedJointValid then
    if status = .pass ∧ rho0 ≤ hR ∧ repairedJointValid then .approveRepairable else .unsupported
  else if ¬ offered then .unsupported else if rho0 ≤ h0 then .approveFixed
  else if status = .pass ∧ rho0 ≤ hR ∧ repairedJointValid then .approveRepairable else .unsupported

lemma assignEvidenceState_def (mat : Prop) (activeCore : Finset EvidenceComponent)
    (offered submittedJointValid : Prop) (h0 : ℝ) (status : RepairStatus)
    (repairedJointValid : Prop) (hR rho0 : ℝ) :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status
        repairedJointValid hR rho0 =
      let _ := Classical.propDecidable
      if ¬ mat then .noMaterialProduct else if activeCore = ∅ then .noEvidence
      else if ¬ submittedJointValid then
        if status = .pass ∧ rho0 ≤ hR ∧ repairedJointValid then .approveRepairable else .unsupported
      else if ¬ offered then .unsupported else if rho0 ≤ h0 then .approveFixed
      else if status = .pass ∧ rho0 ≤ hR ∧ repairedJointValid then
        .approveRepairable else .unsupported := rfl

/-- Stage-B directional evidence state evaluated from physical-hour signals and calendars. -/
noncomputable def directionalEvidenceState {ℋ 𝒬 : Type*} [Fintype ℋ] [Nonempty ℋ]
    [Fintype 𝒬] [DecidableEq 𝒬] (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (d : Direction)
    (rl pnorm : ℋ → ℝ) (K : ℕ) (ε μMin rlMinMass oMin : ℝ)
    (w0 : Direction → CanonicalCell 𝒬 → ℝ) (status : RepairStatus)
    (wR : Direction → CanonicalCell 𝒬 → ℝ) (rho0 : ℝ) : EvidenceState :=
  assignEvidenceState (IsMaterialDirection d rl ε μMin rlMinMass)
    (activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass)
    (IsOfferedDirection q φ w0 d K ε oMin) (IsJointAdmissible q φ K w0)
    (submittedScore q φ d rl pnorm K ε μMin rlMinMass w0) status
    (IsJointAdmissible q φ K wR) (repairedScore q φ d rl pnorm K ε μMin rlMinMass wR) rho0

lemma directionalEvidenceState_def {ℋ 𝒬 : Type*} [Fintype ℋ] [Nonempty ℋ]
    [Fintype 𝒬] [DecidableEq 𝒬] (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (d : Direction)
    (rl pnorm : ℋ → ℝ) (K : ℕ) (ε μMin rlMinMass oMin : ℝ)
    (w0 : Direction → CanonicalCell 𝒬 → ℝ) (status : RepairStatus)
    (wR : Direction → CanonicalCell 𝒬 → ℝ) (rho0 : ℝ) :
    directionalEvidenceState q φ d rl pnorm K ε μMin rlMinMass oMin w0 status wR rho0 =
      assignEvidenceState (IsMaterialDirection d rl ε μMin rlMinMass)
        (activeCoreEvidenceSet q φ d rl pnorm K ε μMin rlMinMass)
        (IsOfferedDirection q φ w0 d K ε oMin) (IsJointAdmissible q φ K w0)
        (submittedScore q φ d rl pnorm K ε μMin rlMinMass w0) status
        (IsJointAdmissible q φ K wR) (repairedScore q φ d rl pnorm K ε μMin rlMinMass wR)
        rho0 := rfl

section OutcomeEquivalences
variable (mat : Prop) (activeCore : Finset EvidenceComponent)
  (offered submittedJointValid : Prop) (h0 : ℝ)
  (status : RepairStatus) (repairedJointValid : Prop) (hR rho0 : ℝ)

/-- Exact characterization of `.noMaterialProduct` in `assignEvidenceState`. -/
theorem assignEvidenceState_noMaterialProduct_iff :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status
        repairedJointValid hR rho0 = .noMaterialProduct ↔ ¬ mat := by
  classical
  rw [assignEvidenceState_def]; dsimp only; split_ifs <;> simp_all
/-- Exact characterization of `.noEvidence` in `assignEvidenceState`. -/
theorem assignEvidenceState_noEvidence_iff :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status
        repairedJointValid hR rho0 = .noEvidence ↔ mat ∧ activeCore = ∅ := by
  classical
  rw [assignEvidenceState_def]; dsimp only; split_ifs <;> simp_all
/-- Exact characterization of `.approveFixed` in `assignEvidenceState`. -/
theorem assignEvidenceState_approveFixed_iff :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status
        repairedJointValid hR rho0 = .approveFixed ↔
      mat ∧ activeCore.Nonempty ∧ submittedJointValid ∧ offered ∧ rho0 ≤ h0 := by
  classical
  rw [assignEvidenceState_def]; dsimp only
  split_ifs <;> simp_all [Finset.nonempty_iff_ne_empty]
/-- Exact characterization of `.approveRepairable` in `assignEvidenceState`. -/
theorem assignEvidenceState_approveRepairable_iff :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status
        repairedJointValid hR rho0 = .approveRepairable ↔
      mat ∧ activeCore.Nonempty ∧ (status = .pass ∧ rho0 ≤ hR ∧ repairedJointValid) ∧
        (¬ submittedJointValid ∨ (offered ∧ h0 < rho0)) := by
  classical
  rw [assignEvidenceState_def]; dsimp only; split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals simp_all [Finset.nonempty_iff_ne_empty, not_le]
/-- Exact characterization of `.unsupported` in `assignEvidenceState`. -/
theorem assignEvidenceState_unsupported_iff :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status
        repairedJointValid hR rho0 = .unsupported ↔
      mat ∧ activeCore.Nonempty ∧
        ((¬ submittedJointValid ∧ ¬ (status = .pass ∧ rho0 ≤ hR ∧ repairedJointValid)) ∨
         (submittedJointValid ∧
           (¬ offered ∨ (h0 < rho0 ∧ ¬ (status = .pass ∧ rho0 ≤ hR ∧ repairedJointValid))))) := by
  classical
  rw [assignEvidenceState_def]; dsimp only; split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals simp_all [Finset.nonempty_iff_ne_empty, not_le]
/-- A submitted joint-product budget or non-overlap violation rules out `.approveFixed`. -/
theorem assignEvidenceState_ne_approveFixed_of_not_submittedJointValid
    (hnot : ¬ submittedJointValid) :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status
      repairedJointValid hR rho0 ≠ .approveFixed := by
  rw [ne_eq, assignEvidenceState_approveFixed_iff]
  rintro ⟨_, _, hsub, _⟩; exact hnot hsub
end OutcomeEquivalences

/-- When the submitted product achieves `.approveFixed`, the primary state is invariant under
changes to `(status, repairedJointValid, hR)`. -/
theorem assignEvidenceState_irrel_repair_of_approveFixed
    {mat : Prop} {activeCore : Finset EvidenceComponent} {offered submittedJointValid : Prop}
    {h0 rho0 : ℝ} (hmat : mat) (hact : activeCore.Nonempty) (hsub : submittedJointValid)
    (hoff : offered) (hh0 : rho0 ≤ h0) (status₁ status₂ : RepairStatus) (rep₁ rep₂ : Prop)
    (hR₁ hR₂ : ℝ) :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status₁ rep₁ hR₁ rho0 =
      assignEvidenceState mat activeCore offered submittedJointValid h0 status₂ rep₂ hR₂ rho0 :=
  ((assignEvidenceState_approveFixed_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨hmat, hact, hsub, hoff, hh0⟩).trans
    ((assignEvidenceState_approveFixed_iff _ _ _ _ _ _ _ _ _).mpr
      ⟨hmat, hact, hsub, hoff, hh0⟩).symm

/-- Whenever `status₁ ≠ .pass` and `status₂ ≠ .pass`, `assignEvidenceState` is invariant under
changes to `status`, `repairedJointValid`, and `hR`. -/
theorem assignEvidenceState_irrel_repair_of_not_pass (mat : Prop)
    (activeCore : Finset EvidenceComponent) (offered submittedJointValid : Prop) (h0 rho0 : ℝ)
    {status₁ status₂ : RepairStatus} (hs₁ : status₁ ≠ .pass) (hs₂ : status₂ ≠ .pass)
    (rep₁ rep₂ : Prop) (hR₁ hR₂ : ℝ) :
    assignEvidenceState mat activeCore offered submittedJointValid h0 status₁ rep₁ hR₁ rho0 =
      assignEvidenceState mat activeCore offered submittedJointValid h0 status₂ rep₂ hR₂ rho0 := by
  classical
  simp only [assignEvidenceState_def, hs₁, hs₂, false_and, ↓reduceIte]

/-- One-way invariance for `directionalEvidenceState`: when repair does not pass (`≠ .pass`),
changing the repair witness `wR` and status does not alter the primary evidence state. -/
theorem directionalEvidenceState_irrel_repair_of_not_pass {ℋ 𝒬 : Type*} [Fintype ℋ] [Nonempty ℋ]
    [Fintype 𝒬] [DecidableEq 𝒬] (q : ℋ → 𝒬) (φ : ℋ → Fin 168) (d : Direction)
    (rl pnorm : ℋ → ℝ) (K : ℕ) (ε μMin rlMinMass oMin : ℝ)
    (w0 : Direction → CanonicalCell 𝒬 → ℝ) {status₁ status₂ : RepairStatus}
    (hs₁ : status₁ ≠ .pass) (hs₂ : status₂ ≠ .pass)
    (wR₁ wR₂ : Direction → CanonicalCell 𝒬 → ℝ) (rho0 : ℝ) :
    directionalEvidenceState q φ d rl pnorm K ε μMin rlMinMass oMin w0 status₁ wR₁ rho0 =
      directionalEvidenceState q φ d rl pnorm K ε μMin rlMinMass oMin w0 status₂ wR₂ rho0 :=
  assignEvidenceState_irrel_repair_of_not_pass _ _ _ _ _ _ hs₁ hs₂ _ _ _ _

private theorem unsupported_with_jointOracleMax_ge_aux
    {𝒬 : Type*} [Fintype 𝒬] [DecidableEq 𝒬] (q : Fin 2 → 𝒬) (φ : Fin 2 → Fin 168)
    (j₀ j₁ : CanonicalCell 𝒬) (hj : j₀ ≠ j₁) (h0 : (q 0, φ 0) = j₀) (h1 : (q 1, φ 1) = j₁) :
    let rl : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 else -1
    let pnorm : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 else 0
    rhoZeroDefault ≤
        jointOracleMax q φ rl pnorm 2 stageBSafeguard muMinDefault rlMinMassDefault ∧
      directionalEvidenceState q φ .imp rl pnorm 2 stageBSafeguard muMinDefault rlMinMassDefault
        oMinDefault 0 .fail 0 rhoZeroDefault = .unsupported := by
  intro rl pnorm
  have hmat := both_material_muMinDefault_witness
  have hocc : ∀ (c : Fin 2) (jc : CanonicalCell 𝒬), (q c, φ c) = jc →
      (∀ t : Fin 2, t ≠ c → (q t, φ t) ≠ jc) → cellOccupancy q φ jc = 1 := fun c jc hc hne ↦ by
    rw [cellOccupancy_def]
    have hflt : Finset.univ.filter (fun t : Fin 2 ↦ (q t, φ t) = jc) = {c} := by
      ext t; constructor
      · intro ht; by_contra htc
        exact hne t (Finset.mem_singleton.not.mp htc) (Finset.mem_filter.mp ht).2
      · intro ht; rw [Finset.mem_singleton.mp ht]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    rw [hflt, Finset.card_singleton]
  have hocc0 : cellOccupancy q φ j₀ = 1 :=
    hocc 0 j₀ h0 fun t ht ↦ by fin_cases t <;> [exact absurd rfl ht; exact h1.symm ▸ hj.symm]
  have hocc1 : cellOccupancy q φ j₁ = 1 :=
    hocc 1 j₁ h1 fun t ht ↦ by fin_cases t <;> [exact h0.symm ▸ hj; exact absurd rfl ht]
  let A : Finset (CanonicalCell 𝒬) := {j₀}; let B : Finset (CanonicalCell 𝒬) := {j₁}
  have hdisj : Disjoint A B := Finset.disjoint_singleton.mpr hj
  have hpMem : (A, B) ∈ feasibleJointPairs q φ 2 := by
    rw [mem_feasibleJointPairs_iff]
    exact ⟨hdisj, by rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_singleton,
      hocc0, hocc1]⟩
  have hcore : ∀ (m : EvidenceComponent) (d : Direction) (s : Fin 2),
      coreEvidenceArray m d rl pnorm s =
        if s = (match d with | .imp => 0 | .exp => 1) then 1 else 0 := fun m d s ↦ by
    cases m with
    | rl => rw [coreEvidenceArray_rl, fin2_normalizedPressure_val]
    | priceTiming => cases d <;> fin_cases s <;> simp [pnorm]
  have hval_pair : ∀ (d : Direction) (m : EvidenceComponent),
      calendarEvidenceValue (cellEvidence q φ m d rl pnorm) (pairIndicator (A, B) d) = 1 ∧
        singleDirectionOracle q φ 2 (cellEvidence q φ m d rl pnorm) = 1 := by
    intro d m
    have hV : calendarEvidenceValue (cellEvidence q φ m d rl pnorm)
        (pairIndicator (A, B) d) = 1 := by
      rw [calendarEvidenceValue_eq_sum_liftCalendar, Fin.sum_univ_two, liftCalendar_apply,
        liftCalendar_apply, h0, h1]
      cases d <;> simp [pairIndicator_def, cellIndicator_def, A, B, hj, hj.symm, hcore]
    refine ⟨hV, le_antisymm ?_ ?_⟩
    · obtain ⟨wStar, hwStar, hEq⟩ := exists_singleDirectionOracle_attained q φ 2
        (cellEvidence q φ m d rl pnorm)
      rw [← hEq, calendarEvidenceValue_eq_sum_liftCalendar, Fin.sum_univ_two]
      have hwle : ∀ t : Fin 2, liftCalendar q φ wStar t ≤ 1 := fun t ↦ by
        rw [liftCalendar_apply]; rcases hwStar.1 (q t, φ t) with h0 | h1 <;> linarith
      cases d <;> simp only [hcore, Fin.isValue, ↓reduceIte, mul_one] <;>
        [simpa using hwle 0; simpa using hwle 1]
    · have hfeas := (isJointAdmissible_pairIndicator hpMem).isDirectionalCalendarFeasible d
      linarith [hV, calendarEvidenceValue_le_singleDirectionOracle q φ 2
        (cellEvidence q φ m d rl pnorm) hfeas]
  have hjmr1 : jointMinRatio q φ rl pnorm 2 stageBSafeguard muMinDefault rlMinMassDefault
      (pairIndicator (A, B)) = 1 := by
    rw [jointMinRatio_def]; dsimp only; split_ifs with hI
    · refine le_antisymm
        (by obtain ⟨p, hp⟩ := hI; exact (Finset.inf'_le _ hp).trans (min_le_left _ _))
        (Finset.le_inf' hI _ fun p _ ↦ le_min le_rfl ?_)
      rw [(hval_pair p.1 p.2).1, (hval_pair p.1 p.2).2, div_one]
    · rfl
  refine ⟨rhoZeroDefault_mem_Icc.2.trans ?_, ?_⟩
  · rw [← hjmr1, jointOracleMax_def]
    exact Finset.le_sup' (fun p ↦ jointMinRatio q φ rl pnorm 2 stageBSafeguard
      muMinDefault rlMinMassDefault (pairIndicator p)) hpMem
  · rw [directionalEvidenceState_def, assignEvidenceState_unsupported_iff]
    exact ⟨hmat.1, ⟨.rl, (mem_activeCoreEvidenceSet_iff _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hmat.1, by rw [(hval_pair .imp .rl).2]; exact zero_lt_one⟩⟩,
      Or.inr ⟨isJointAdmissible_zero q φ 2, Or.inl (by
        rw [isOfferedDirection_iff, offeredShare_def]
        simpa [liftCalendar_apply] using oMinDefault_pos)⟩⟩

/-- Concrete witness separating the diagnostic joint oracle from the primary evidence state. -/
theorem exists_unsupported_with_jointOracleMax_ge :
    let q : Fin 2 → Fin 1 := fun _ ↦ 0
    let φ : Fin 2 → Fin 168 := fun t ↦ ⟨t.val, by omega⟩
    let rl : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 else -1
    let pnorm : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 else 0
    rhoZeroDefault ≤
        jointOracleMax q φ rl pnorm 2 stageBSafeguard muMinDefault rlMinMassDefault ∧
      directionalEvidenceState q φ .imp rl pnorm 2 stageBSafeguard muMinDefault rlMinMassDefault
        oMinDefault 0 .fail 0 rhoZeroDefault = .unsupported :=
  unsupported_with_jointOracleMax_ge_aux (fun _ : Fin 2 ↦ (0 : Fin 1))
    (fun t ↦ ⟨t.val, by omega⟩) ((0 : Fin 1), (0 : Fin 168)) ((0 : Fin 1), (1 : Fin 168))
    (by decide) rfl rfl

end EvidenceStateAssignment

end Papers.arxiv_2610_15510
