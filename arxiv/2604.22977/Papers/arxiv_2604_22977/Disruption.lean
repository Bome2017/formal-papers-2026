module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Dolatkhah, Hossein Hashemi Doulabi,
   Walter Rei, Michel Gendreau, "A Reinforcement-learning-based Column Generation Algorithm for
   Integrated Operating Room Planning and Scheduling", arXiv:2604.22977 (v1),
   https://arxiv.org/abs/2604.22977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22977.Reformulation
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operational Disruption Analysis and Duration-Variability Buffer Policies

Formalizes operational disruption scenarios, rolling-horizon rescheduling constraints, and
regular-shift time-buffer policies for Integrated Operating Room Planning and Scheduling (IORPS):
contiguous daily buffer-time policies with end-of-horizon filtered start slots and multi-room
hospital non-vacuity, priority escalation via due-date tightening, stochastic duration variability
with schedule-level realized overtime and total objective evaluation under buffer absorption,
rolling-horizon near-term decision freezing, and exogenous same-day emergency arrival insertion.

## Main declarations

- `Papers.arxiv_2604_22977.bufferedProblem`,
  `Papers.arxiv_2604_22977.bufferedProblem_allSlots_eq_Icc`,
  `Papers.arxiv_2604_22977.bufferedProblem_disjoint_slots`,
  `Papers.arxiv_2604_22977.bufferedFeasible_antitone`,
  `Papers.arxiv_2604_22977.exists_buffered_twoRoomHospitalProblem_schedule`
- `Papers.arxiv_2604_22977.tightenDueDatesProblem`,
  `Papers.arxiv_2604_22977.tightenDueDates_feasible_subset`,
  `Papers.arxiv_2604_22977.tightenDueDates_objective_le`
- `Papers.arxiv_2604_22977.realizedDuration`, `Papers.arxiv_2604_22977.realizedOvertimeUnits`,
  `Papers.arxiv_2604_22977.regularShift_no_spillover_iff`,
  `Papers.arxiv_2604_22977.realizedPMIORPSOvertimeCost`,
  `Papers.arxiv_2604_22977.realizedPMIORPSObjective`,
  `Papers.arxiv_2604_22977.realizedPMIORPSObjective_zero_eps`,
  `Papers.arxiv_2604_22977.realizedPMIORPSObjective_antitone_cutoff`,
  `Papers.arxiv_2604_22977.realizedPMIORPSOvertimeCost_eq_zero_of_regularShift_buffer`,
  `Papers.arxiv_2604_22977.realizedPMIORPSObjective_eq_of_regularShift_buffer`
- `Papers.arxiv_2604_22977.IsRollingHorizonFrozen`,
  `Papers.arxiv_2604_22977.rollingHorizonFreeze_elective_not_postponed`
- `Papers.arxiv_2604_22977.insertEmergencyProblem`,
  `Papers.arxiv_2604_22977.insertEmergency_feasible_restrict`,
  `Papers.arxiv_2604_22977.insertEmergency_objective_le`,
  `Papers.arxiv_2604_22977.insertEmergency_rollingHorizon_sameDay`

## Source correspondence

- `main.tex` (`arXiv:2604.22977v1`):
  - Section 7.4.3:
    `insertEmergencyProblem`, `insertEmergency_feasible_restrict`,
    `insertEmergency_objective_eq_add`, `insertEmergency_objective_le`,
    `insertEmergency_rollingHorizon_sameDay`, `tightenDueDatesProblem`,
    `tightenDueDates_feasible_subset`, `tightenDueDates_objective_le`, `IsRollingHorizonFrozen`,
    `rollingHorizonFreeze_feasible_subset`, `rollingHorizonFreeze_antitone`,
    `rollingHorizonFreeze_elective_not_postponed`.
  - Section 7.4.4 (`\label{Robustness_Duration_Variability_Buffer_Analysis}`, Eq.
    `\ref{Eq_buffer}`): `bufferedProblem`, `bufferedProblem_allSlots_eq_Icc`,
    `bufferedProblem_disjoint_slots`, `bufferedFeasible_antitone`,
    `exists_buffered_twoRoomHospitalProblem_schedule`, `realizedDuration`,
    `realizedDuration_bounds`, `regularShift_no_spillover_iff`, `realizedOvertimeUnits`,
    `realizedOvertimeUnits_nat_eq_overtimeUnits`, `realizedOvertimeUnits_antitone_cutoff`,
    `realizedPMIORPSOvertimeCost`, `realizedPMIORPSObjective`, `realizedPMIORPSObjective_zero_eps`,
    `realizedPMIORPSObjective_antitone_cutoff`,
    `realizedPMIORPSOvertimeCost_eq_zero_of_regularShift_buffer`,
    `realizedPMIORPSObjective_eq_of_regularShift_buffer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_22977

open Optimization (IsBinary)

section RobustnessAndDisruption

private lemma sum_subset_zero {α : Type*} {s₁ s₂ : Finset α} (hSub : s₁ ⊆ s₂)
    (f : α → ℝ) (hZero : ∀ a ∈ s₂, a ∉ s₁ → f a = 0) :
    (∑ a ∈ s₂, f a) = ∑ a ∈ s₁, f a :=
  (Finset.sum_subset hSub hZero).symm

private lemma sum_days_tightened_eq {δ : Type*} [LinearOrder δ] {days : Finset δ} {due₁ due₂ : δ}
    (hle : due₁ ≤ due₂) (f : δ → ℝ) (hZero : ∀ d ∈ days, due₁ < d → d ≤ due₂ → f d = 0) :
    (∑ d ∈ days with d ≤ due₂, f d) = ∑ d ∈ days with d ≤ due₁, f d :=
  sum_subset_zero (fun _ hd ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.trans hle⟩) f fun d hd1 hd2 ↦
    hZero d (Finset.mem_filter.mp hd1).1
      (lt_of_not_ge fun h ↦ hd2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd1).1, h⟩))
      (Finset.mem_filter.mp hd1).2

private lemma sum_surgeries_tightened_eq {ι δ : Type*} [LinearOrder δ] {S : Finset ι} {d : δ}
    {due₁ due₂ : ι → δ} (hle : ∀ i ∈ S, due₁ i ≤ due₂ i) (g : ι → ℝ)
    (hZero : ∀ i ∈ S, due₁ i < d → d ≤ due₂ i → g i = 0) :
    (∑ i ∈ S with d ≤ due₂ i, g i) = ∑ i ∈ S with d ≤ due₁ i, g i :=
  sum_subset_zero (fun i hi ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2.trans (hle i (Finset.mem_filter.mp hi).1)⟩) g fun i hi1 hi2 ↦
    hZero i (Finset.mem_filter.mp hi1).1
      (lt_of_not_ge fun h ↦ hi2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi1).1, h⟩))
      (Finset.mem_filter.mp hi1).2

/-! ### 1. Buffer-time policies and priority escalation via due-date tightening -/

section BufferedAndDueDates

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Buffer-time policy instance with contiguous regular-shift slots `Icc 1 (|T₁| - B)`, shifted
overtime slots `Icc (|T₁| - B + 1) (|T| - B)`, and end-of-horizon filtered `startSlots`, holding
all other parameters fixed. -/
def bufferedProblem (P : IORPSProblem ι σ δ ρ) (B : ℕ) : IORPSProblem ι σ δ ρ :=
  { P with
    normalSlots := Finset.Icc 1 (P.normalSlots.card - B)
    overtimeSlots := Finset.Icc (P.normalSlots.card - B + 1) (P.allSlots.card - B)
    startSlots := fun i ↦
      (P.startSlots i).filter (fun t ↦ t + P.duration i - 1 ≤ P.allSlots.card - B)
    startSlots_subset := fun i hi t ht ↦ by
      rw [Finset.mem_filter] at ht
      have hSub : P.normalSlots ⊆ P.allSlots := Finset.subset_union_left
      have hCardLe := Nat.sub_le_sub_right (Finset.card_le_card hSub) B
      have htPos := P.allSlots_pos t (P.startSlots_subset i hi ht.1)
      have hDurPos := P.duration_pos i hi
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    allSlots_pos := fun t ht ↦ by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at ht; omega }

/-- The buffered horizon `allSlots` forms the contiguous interval `Icc 1 (|T| - B)` with no
mid-horizon slot gap. -/
@[simp] theorem bufferedProblem_allSlots_eq_Icc (P : IORPSProblem ι σ δ ρ) (B : ℕ) :
    (bufferedProblem P B).allSlots = Finset.Icc 1 (P.allSlots.card - B) := by
  have hSub : P.normalSlots ⊆ P.allSlots := Finset.subset_union_left
  have hCardLe := Nat.sub_le_sub_right (Finset.card_le_card hSub) B
  rw [IORPSProblem.allSlots_def]; ext t
  simp only [bufferedProblem, Finset.mem_union, Finset.mem_Icc]; omega

/-- Normal-shift and overtime slot sets of `bufferedProblem P B` are disjoint. -/
theorem bufferedProblem_disjoint_slots (P : IORPSProblem ι σ δ ρ) (B : ℕ) :
    Disjoint (bufferedProblem P B).normalSlots (bufferedProblem P B).overtimeSlots := by
  rw [Finset.disjoint_left]; intro t ht1 ht2
  simp only [bufferedProblem, Finset.mem_Icc] at ht1 ht2; omega

/-- Regular-shift capacity of `bufferedProblem P B` equals `|T₁| - B`. -/
@[simp] theorem bufferedProblem_normalSlots_card (P : IORPSProblem ι σ δ ρ) (B : ℕ) :
    (bufferedProblem P B).normalSlots.card = P.normalSlots.card - B := by
  simp [bufferedProblem]

/-- A surgery `i ∈ P.allSurgeries` incurs zero nominal overtime in `bufferedProblem P B` at start
slot `t` iff `t + P.duration i ≤ P.normalSlots.card - B`. -/
theorem bufferedProblem_overtimeUnits_eq_zero_iff {P : IORPSProblem ι σ δ ρ} (B : ℕ) {i : ι}
    (hi : i ∈ P.allSurgeries) (t : ℕ) :
    overtimeUnits (bufferedProblem P B).normalSlots.card (P.duration i) t = 0 ↔
      t + P.duration i ≤ P.normalSlots.card - B := by
  have hpos := P.duration_pos i hi
  rw [bufferedProblem_normalSlots_card, overtimeUnits_def]; split_ifs <;> omega

/-- Increasing buffer `B` shrinks `normalSlots`. -/
theorem bufferedProblem_normalSlots_antitone (P : IORPSProblem ι σ δ ρ) {B₁ B₂ : ℕ}
    (hLe : B₁ ≤ B₂) : (bufferedProblem P B₂).normalSlots ⊆ (bufferedProblem P B₁).normalSlots := by
  intro t ht; simp only [bufferedProblem, Finset.mem_Icc] at ht ⊢; omega

/-- Increasing buffer `B` shrinks `allSlots`. -/
theorem bufferedProblem_allSlots_antitone (P : IORPSProblem ι σ δ ρ) {B₁ B₂ : ℕ}
    (hLe : B₁ ≤ B₂) : (bufferedProblem P B₂).allSlots ⊆ (bufferedProblem P B₁).allSlots := by
  rw [bufferedProblem_allSlots_eq_Icc, bufferedProblem_allSlots_eq_Icc]
  intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega

/-- Increasing buffer `B` shrinks `startSlots i`. -/
theorem bufferedProblem_startSlots_antitone (P : IORPSProblem ι σ δ ρ) {B₁ B₂ : ℕ}
    (hLe : B₁ ≤ B₂) (i : ι) :
    (bufferedProblem P B₂).startSlots i ⊆ (bufferedProblem P B₁).startSlots i := by
  intro t ht; simp only [bufferedProblem, Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.trans (Nat.sub_le_sub_left hLe _)⟩

private lemma active_sum_le_witness (P : IORPSProblem ι σ δ ρ) (start₁ start₂ : ι → Finset ℕ)
    (allSlots₂ : Finset ℕ) (hStartSub : ∀ i, start₂ i ⊆ start₁ i)
    (hStartAll : ∀ i ∈ P.allSurgeries, start₂ i ⊆ allSlots₂) (hAllPos : ∀ t ∈ allSlots₂, 0 < t)
    {x : ι → δ → ℕ → ℝ} {d : δ}
    (hBin : ∀ i ∈ P.allSurgeries, d ≤ P.dueDate i → ∀ t ∈ start₂ i, IsBinary (x i d t))
    (hSupp : ∀ i ∈ P.allSurgeries, d ≤ P.dueDate i → ∀ t, t ∉ start₂ i → x i d t = 0)
    (S : Finset ι) (hS : S ⊆ P.allSurgeries) (t : ℕ) (bound : ℝ) (hBound0 : 0 ≤ bound)
    (hAtSlot : ∀ tStar ∈ allSlots₂, (∑ i ∈ S with d ≤ P.dueDate i,
      ∑ t' ∈ start₂ i with IsActiveSlot (P.duration i) tStar t', x i d t') ≤ bound) :
    (∑ i ∈ S with d ≤ P.dueDate i,
      ∑ t' ∈ start₁ i with IsActiveSlot (P.duration i) t t', x i d t') ≤ bound := by
  classical
  rw [Finset.sum_congr rfl fun i hi ↦
    sum_subset_zero (Finset.filter_subset_filter _ (hStartSub i)) _ fun t' ht'1 ht'2 ↦
      hSupp i (hS (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2 t' fun hmem ↦
        ht'2 (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp ht'1).2⟩)]
  let activePairs : Finset (ι × ℕ) :=
    ((S.filter (fun i ↦ d ≤ P.dueDate i)).biUnion fun i ↦ (start₂ i).image fun t' ↦ (i, t')).filter
      fun p ↦ IsActiveSlot (P.duration p.1) t p.2 ∧ x p.1 d p.2 = 1
  by_cases hNe : activePairs.Nonempty
  · obtain ⟨pStar, hpStarMem, hpStarEq⟩ := Finset.exists_mem_eq_sup activePairs hNe Prod.snd
    let tStar := activePairs.sup Prod.snd
    rw [Finset.mem_filter, Finset.mem_biUnion] at hpStarMem
    rcases hpStarMem with ⟨⟨iStar, hiStarFilt, hImg⟩, hpStarAct, _⟩
    rw [Finset.mem_filter] at hiStarFilt; rw [Finset.mem_image] at hImg
    rcases hImg with ⟨tStar', htStarSlot, rfl⟩
    have htStarEq : tStar' = tStar := hpStarEq.symm
    have htStarAll : tStar ∈ allSlots₂ := htStarEq ▸ hStartAll iStar (hS hiStarFilt.1) htStarSlot
    rw [isActiveSlot_iff_mem_Icc (hAllPos tStar' (hStartAll iStar (hS hiStarFilt.1) htStarSlot))
      (P.duration_pos iStar (hS hiStarFilt.1))] at hpStarAct
    have htStarLeT : tStar ≤ t := htStarEq ▸ hpStarAct.1
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (hAtSlot tStar htStarAll)
    rw [Finset.mem_filter] at hi
    let B₀ := (start₂ i).filter (IsActiveSlot (P.duration i) t)
    have hSubA : B₀.filter (fun t' ↦ x i d t' = 1) ⊆
        (start₂ i).filter (IsActiveSlot (P.duration i) tStar) := by
      intro t' ht'; rw [Finset.mem_filter, Finset.mem_filter] at ht'; rw [Finset.mem_filter]
      have hpMem : (i, t') ∈ activePairs := by
        simp [activePairs, hi.1, hi.2, ht'.1.1, ht'.1.2, ht'.2]
      have ht'Le : t' ≤ tStar := Finset.le_sup (f := Prod.snd) hpMem
      have hActT := ht'.1.2
      rw [isActiveSlot_iff_mem_Icc (hAllPos t' (hStartAll i (hS hi.1) ht'.1.1))
        (P.duration_pos i (hS hi.1))] at hActT ⊢
      exact ⟨ht'.1.1, ht'Le, htStarLeT.trans hActT.2⟩
    rw [sum_subset_zero (Finset.filter_subset (fun t' ↦ x i d t' = 1) B₀) _ fun t' ht'1 ht'2 ↦
      (hBin i (hS hi.1) hi.2 t' (Finset.mem_filter.mp ht'1).1).resolve_right fun h1 ↦
        ht'2 (Finset.mem_filter.mpr ⟨ht'1, h1⟩)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSubA fun t' ht' _ ↦
      (hBin i (hS hi.1) hi.2 t' (Finset.mem_filter.mp ht').1).nonneg
  · refine (Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun t' ht' ↦ le_of_eq ?_).trans hBound0
    rw [Finset.mem_filter] at hi ht'; rcases hBin i (hS hi.1) hi.2 t' ht'.1 with h0 | h1
    · exact h0
    · have hpMem : (i, t') ∈ activePairs := by simp [activePairs, hi.1, hi.2, ht'.1, ht'.2, h1]
      exact absurd (⟨(i, t'), hpMem⟩ : activePairs.Nonempty) hNe

/-- Feasibility is antitone in buffer size `B` (for schedules vanishing outside buffered start
slots). -/
theorem bufferedFeasible_antitone {P : IORPSProblem ι σ δ ρ} {B₁ B₂ : ℕ}
    {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ} (hLe : B₁ ≤ B₂)
    (hSupp : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
      ∀ t, t ∉ (bufferedProblem P B₂).startSlots i → x i d t = 0)
    (hFeas : IsPMIORPSFeasible (bufferedProblem P B₂) x y z) :
    IsPMIORPSFeasible (bufferedProblem P B₁) x y z := by
  have hStartSub := bufferedProblem_startSlots_antitone P hLe
  have hSumEq : ∀ i ∈ P.allSurgeries,
      (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ (bufferedProblem P B₁).startSlots i, x i d t) =
        ∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ (bufferedProblem P B₂).startSlots i, x i d t :=
    fun i hi ↦ Finset.sum_congr rfl fun d hd ↦ sum_subset_zero (hStartSub i) _ fun t _ ht2 ↦
      hSupp i hi d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2 t ht2
  refine ⟨⟨fun i hi d hd hdd t _ ↦ ?_, hFeas.toInt.binZ,
    fun i hi ↦ (hSumEq i (P.mem_allSurgeries.mpr (.inl hi))).trans
      (hFeas.toInt.mandatoryAssign i hi),
    fun i hi ↦ ?_, fun d hd t _ ↦ ?_, fun l hl d hd t _ ↦ ?_, fun l hl d hd ↦ ?_,
    hFeas.toInt.orMaxBound⟩, hFeas.nonnegY⟩
  · by_cases ht2 : t ∈ (bufferedProblem P B₂).startSlots i
    · exact hFeas.toInt.binX i hi d hd hdd t ht2
    · rw [hSupp i hi d hd hdd t ht2]; exact Optimization.isBinary_zero
  · change (∑ d ∈ P.days with d ≤ P.dueDate i,
        ∑ t ∈ (bufferedProblem P B₁).startSlots i, x i d t) + z i = 1
    rw [hSumEq i (P.mem_allSurgeries.mpr (.inr hi))]; exact hFeas.toInt.electiveAssign i hi
  · exact active_sum_le_witness P (bufferedProblem P B₁).startSlots
      (bufferedProblem P B₂).startSlots (bufferedProblem P B₂).allSlots hStartSub
      (bufferedProblem P B₂).startSlots_subset (bufferedProblem P B₂).allSlots_pos
      (fun i hi hdd t' ht' ↦ hFeas.toInt.binX i hi d hd hdd t' ht')
      (fun i hi hdd t' ht' ↦ hSupp i hi d hd hdd t' ht') P.allSurgeries Finset.Subset.rfl t
      (y d : ℝ) (Int.cast_nonneg (hFeas.nonnegY d hd)) (hFeas.toInt.orCapacity d hd)
  · exact active_sum_le_witness P (bufferedProblem P B₁).startSlots
      (bufferedProblem P B₂).startSlots (bufferedProblem P B₂).allSlots hStartSub
      (bufferedProblem P B₂).startSlots_subset (bufferedProblem P B₂).allSlots_pos
      (fun i hi hdd t' ht' ↦ hFeas.toInt.binX i hi d hd hdd t' ht')
      (fun i hi hdd t' ht' ↦ hSupp i hi d hd hdd t' ht') (P.surgeonSurgeries l)
      (P.surgeonSurgeries_subset l hl) t 1 zero_le_one (hFeas.toInt.surgeonNoOverlap l hl d hd)
  · change (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
        ∑ t ∈ (bufferedProblem P B₁).startSlots i, (P.duration i : ℝ) * x i d t) ≤
      (P.surgeonAvail l d : ℝ)
    rw [Finset.sum_congr rfl fun i hi ↦ sum_subset_zero (hStartSub i) _ fun t _ ht2 ↦ by
      rw [hSupp i (P.surgeonSurgeries_subset l hl (Finset.mem_filter.mp hi).1) d hd
        (Finset.mem_filter.mp hi).2 t ht2, mul_zero]]
    exact hFeas.toInt.surgeonAvailBound l hl d hd

/-- Priority-escalation instance obtained by tightening due dates to `d'` and promoting
`escalated ⊆ P.elective` into the mandatory set. -/
def tightenDueDatesProblem (P : IORPSProblem ι σ δ ρ) (d' : ι → δ)
    (escalated : Finset ι) (hEscSub : escalated ⊆ P.elective) : IORPSProblem ι σ δ ρ :=
  have hUnion : (P.mandatory ∪ escalated) ∪ (P.elective \ escalated) = P.mandatory ∪ P.elective :=
    (Finset.union_assoc _ _ _).trans (congrArg _ (Finset.union_sdiff_of_subset hEscSub))
  { P with
    mandatory := P.mandatory ∪ escalated, elective := P.elective \ escalated
    disjoint_mandatory_elective := Finset.disjoint_union_left.mpr
      ⟨P.disjoint_mandatory_elective.mono_right Finset.sdiff_subset, disjoint_sdiff_self_right⟩
    surgeonSurgeries_subset := fun l hl ↦ hUnion.symm ▸ P.surgeonSurgeries_subset l hl
    startSlots_subset := fun i hi ↦ P.startSlots_subset i (hUnion ▸ hi)
    duration_pos := fun i hi ↦ P.duration_pos i (hUnion ▸ hi)
    dueDate := d' }

private lemma tightenDueDatesProblem_allSurgeries (P : IORPSProblem ι σ δ ρ) (d' : ι → δ)
    (escalated : Finset ι) (hEscSub : escalated ⊆ P.elective) :
    (tightenDueDatesProblem P d' escalated hEscSub).allSurgeries = P.allSurgeries := by
  change (P.mandatory ∪ escalated) ∪ (P.elective \ escalated) = P.mandatory ∪ P.elective
  rw [Finset.union_assoc, Finset.union_sdiff_of_subset hEscSub]

/-- Any schedule feasible for the priority-escalated (due-date tightened) instance that vanishes on
days `(d' i, P.dueDate i]` and sets `z_i = 0` on escalated surgeries is feasible for `P`. -/
theorem tightenDueDates_feasible_subset {P : IORPSProblem ι σ δ ρ} {d' : ι → δ}
    {escalated : Finset ι} (hEscSub : escalated ⊆ P.elective)
    (hd' : ∀ i ∈ P.allSurgeries, d' i ≤ P.dueDate i) {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ}
    (hxSupp : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d' i < d → d ≤ P.dueDate i →
      ∀ t ∈ P.startSlots i, x i d t = 0)
    (hzEsc : ∀ i ∈ escalated, z i = 0)
    (hFeas : IsPMIORPSFeasible (tightenDueDatesProblem P d' escalated hEscSub) x y z) :
    IsPMIORPSFeasible P x y z := by
  let P' := tightenDueDatesProblem P d' escalated hEscSub
  have hFeas' : IsPMIORPSFeasible P' x y z := hFeas
  have hAllEq := tightenDueDatesProblem_allSurgeries P d' escalated hEscSub
  have hSurgDue : ∀ l ∈ P.surgeons, ∀ i ∈ P.surgeonSurgeries l, d' i ≤ P.dueDate i :=
    fun l hl i hi ↦ hd' i (P.surgeonSurgeries_subset l hl hi)
  have hSumDaysEq : ∀ i ∈ P.allSurgeries,
      (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t) =
        ∑ d ∈ P.days with d ≤ d' i, ∑ t ∈ P.startSlots i, x i d t :=
    fun i hi ↦ sum_days_tightened_eq (hd' i hi) _ fun d hd hgt hle ↦
      Finset.sum_eq_zero fun t ht ↦ hxSupp i hi d hd hgt hle t ht
  refine ⟨⟨fun i hi d hd hdd t ht ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun d hd t ht ↦ ?_, fun l hl d hd t ht ↦ ?_, fun l hl d hd ↦ ?_,
    hFeas'.toInt.orMaxBound⟩, hFeas'.nonnegY⟩
  · by_cases hdd' : d ≤ d' i
    · exact hFeas'.toInt.binX i (hAllEq ▸ hi) d hd hdd' t ht
    · rw [hxSupp i hi d hd (lt_of_not_ge hdd') hdd t ht]; exact Optimization.isBinary_zero
  · by_cases hEsc : i ∈ escalated
    · rw [hzEsc i hEsc]; exact Optimization.isBinary_zero
    · exact hFeas'.toInt.binZ i (Finset.mem_sdiff.mpr ⟨hi, hEsc⟩)
  · rw [hSumDaysEq i (P.mem_allSurgeries.mpr (.inl hi))]
    exact hFeas'.toInt.mandatoryAssign i (Finset.mem_union_left _ hi)
  · rw [hSumDaysEq i (P.mem_allSurgeries.mpr (.inr hi))]
    by_cases hEsc : i ∈ escalated
    · rw [hzEsc i hEsc, add_zero]
      exact hFeas'.toInt.mandatoryAssign i (Finset.mem_union_right _ hEsc)
    · exact hFeas'.toInt.electiveAssign i (Finset.mem_sdiff.mpr ⟨hi, hEsc⟩)
  · rw [sum_surgeries_tightened_eq hd' _ fun i hi hgt hle ↦
      Finset.sum_eq_zero fun t' ht' ↦ hxSupp i hi d hd hgt hle t' (Finset.mem_filter.mp ht').1]
    exact hAllEq ▸ hFeas'.toInt.orCapacity d hd t ht
  · rw [sum_surgeries_tightened_eq (hSurgDue l hl) _ fun i hi hgt hle ↦
      Finset.sum_eq_zero fun t' ht' ↦
        hxSupp i (P.surgeonSurgeries_subset l hl hi) d hd hgt hle t' (Finset.mem_filter.mp ht').1]
    exact hFeas'.toInt.surgeonNoOverlap l hl d hd t ht
  · rw [sum_surgeries_tightened_eq (hSurgDue l hl) _ fun i hi hgt hle ↦
      Finset.sum_eq_zero fun t ht ↦ by
        rw [hxSupp i (P.surgeonSurgeries_subset l hl hi) d hd hgt hle t ht, mul_zero]]
    exact hFeas'.toInt.surgeonAvailBound l hl d hd

/-- When `0 ≤ P.postponeCost`, the objective of the priority-escalated instance is at most the
objective of the baseline instance on matching schedules. -/
theorem tightenDueDates_objective_le {P : IORPSProblem ι σ δ ρ} {d' : ι → δ}
    {escalated : Finset ι} (hEscSub : escalated ⊆ P.elective)
    (hd' : ∀ i ∈ P.allSurgeries, d' i ≤ P.dueDate i) {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ}
    (hPos : 0 ≤ P.postponeCost) (hzNonneg : ∀ i ∈ escalated, 0 ≤ z i)
    (hxSupp : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d' i < d → d ≤ P.dueDate i →
      ∀ t ∈ P.startSlots i, x i d t = 0) :
    pmiorpsObjective (tightenDueDatesProblem P d' escalated hEscSub) x y z ≤
      pmiorpsObjective P x y z := by
  let P' := tightenDueDatesProblem P d' escalated hEscSub
  change pmiorpsObjective P' x y z ≤ pmiorpsObjective P x y z
  rw [pmiorpsObjective_def, pmiorpsObjective_def,
    tightenDueDatesProblem_allSurgeries P d' escalated hEscSub]
  refine add_le_add (add_le_add ?_ le_rfl) (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_))
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i hi hNot ↦
      mul_nonneg hPos (hzNonneg i (by
        by_contra hNotEsc; exact hNot (Finset.mem_sdiff.mpr ⟨hi, hNotEsc⟩)))
  · exact (sum_days_tightened_eq (hd' i hi) _ fun d hd hgt hle ↦
      Finset.sum_eq_zero fun t ht ↦ by rw [hxSupp i hi d hd hgt hle t ht, mul_zero]).symm

end BufferedAndDueDates

/-- Concrete multi-room, multi-slot non-vacuity on `twoRoomHospitalProblem`: unit buffering yields
contiguous slots `{1, 2, 3, 4}` partitioned into regular shift `{1, 2, 3}` and overtime `{4}`, and
admits a feasible three-index schedule witnessed by `twoRoomPMIORPSWitness`. -/
theorem exists_buffered_twoRoomHospitalProblem_schedule :
    (bufferedProblem twoRoomHospitalProblem 1).allSlots = {1, 2, 3, 4} ∧
      (bufferedProblem twoRoomHospitalProblem 1).normalSlots = {1, 2, 3} ∧
      (bufferedProblem twoRoomHospitalProblem 1).overtimeSlots = {4} ∧
      Nonempty (PMIORPSSchedule (bufferedProblem twoRoomHospitalProblem 1)) := by
  let P₀ := twoRoomHospitalProblem; let P₁ := bufferedProblem P₀ 1; let s := twoRoomPMIORPSWitness
  refine ⟨by decide, by decide, by decide, ⟨⟨s.x, s.y, s.z, ?_⟩⟩⟩
  have hSubAll : P₁.allSlots ⊆ P₀.allSlots := by decide
  have hSubStart : ∀ i, P₁.startSlots i ⊆ P₀.startSlots i := fun _ ↦ Finset.filter_subset _ _
  have hMem1 : ∀ i : Fin 3, 1 ∈ P₁.startSlots i := by decide
  have hSumEq : ∀ (i : Fin 3) (d : Fin 2),
      (∑ t ∈ P₁.startSlots i, s.x i d t) = ∑ t ∈ P₀.startSlots i, s.x i d t := fun i d ↦
    (sum_subset_zero (hSubStart i) _ fun t _ htNot ↦ by
      simp only [s, twoRoomPMIORPSWitness_x]
      split_ifs with h <;> [exact absurd (h.2.2 ▸ hMem1 i) htNot; rfl]).symm
  refine ⟨⟨fun i hi d hd hdd t ht ↦ s.feasible.toInt.binX i hi d hd hdd t (hSubStart i ht),
    s.feasible.toInt.binZ,
    fun i hi ↦ (Finset.sum_congr rfl fun d _ ↦ hSumEq i d).trans
      (s.feasible.toInt.mandatoryAssign i hi),
    fun i hi ↦ ?_, fun d hd t ht ↦ ?_, fun l hl d hd t ht ↦ ?_, fun l hl d hd ↦ ?_,
    s.feasible.toInt.orMaxBound⟩, s.feasible.nonnegY⟩
  · change (∑ d ∈ P₀.days with d ≤ P₀.dueDate i, ∑ t ∈ P₁.startSlots i, s.x i d t) + s.z i = 1
    rw [Finset.sum_congr rfl fun d _ ↦ hSumEq i d]; exact s.feasible.toInt.electiveAssign i hi
  · exact (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (hSubStart i)) fun t' ht' _ ↦
        (s.feasible.toInt.binX i (Finset.mem_filter.mp hi).1 d hd (Finset.mem_filter.mp hi).2
          t' (Finset.mem_filter.mp ht').1).nonneg).trans
      (s.feasible.toInt.orCapacity d hd t (hSubAll ht))
  · exact (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (hSubStart i)) fun t' ht' _ ↦
        (s.feasible.toInt.binX i (P₀.surgeonSurgeries_subset l hl (Finset.mem_filter.mp hi).1) d hd
          (Finset.mem_filter.mp hi).2 t' (Finset.mem_filter.mp ht').1).nonneg).trans
      (s.feasible.toInt.surgeonNoOverlap l hl d hd t (hSubAll ht))
  · exact (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg (hSubStart i)
      fun t ht _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (s.feasible.toInt.binX i (P₀.surgeonSurgeries_subset l hl (Finset.mem_filter.mp hi).1) d hd
          (Finset.mem_filter.mp hi).2 t ht).nonneg).trans
      (s.feasible.toInt.surgeonAvailBound l hl d hd)

/-! ### 2. Duration uncertainty, realized overtime, and rolling-horizon freezing -/

section DurationUncertaintyAndRollingHorizon

/-- Realized surgery duration `t (1 + eps)` under relative perturbation `eps`. -/
def realizedDuration (t : ℕ) (eps : ℝ) : ℝ := (t : ℝ) * (1 + eps)

@[simp, grind =] lemma realizedDuration_def (t : ℕ) (eps : ℝ) :
    realizedDuration t eps = (t : ℝ) * (1 + eps) := rfl

/-- Under `±20%` duration variability (`|eps| ≤ 1 / 5`), realized duration lies in
`[(4 / 5) * t, (6 / 5) * t]`. -/
theorem realizedDuration_bounds (t : ℕ) {eps : ℝ} (heps : |eps| ≤ 1 / 5) :
    (4 / 5 : ℝ) * t ≤ realizedDuration t eps ∧ realizedDuration t eps ≤ (6 / 5 : ℝ) * t := by
  rw [realizedDuration_def]
  have habs := abs_le.mp heps; have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  constructor <;> nlinarith

/-- For a 480-minute regular shift and `+20%` worst-case duration expansion, regular-shift
workload `L ≤ 480 - B` never spills into overtime iff `80 ≤ B`. -/
theorem regularShift_no_spillover_iff (B : ℕ) :
    (∀ L : ℕ, L ≤ 480 - B → (6 / 5 : ℝ) * (L : ℝ) ≤ 480) ↔ 80 ≤ B := by
  refine ⟨fun h ↦ ?_, fun hB L hL ↦ ?_⟩
  · have hLe : 480 - B ≤ 400 := by exact_mod_cast (by linarith [h (480 - B) le_rfl] :
      ((480 - B : ℕ) : ℝ) ≤ 400)
    omega
  · have hR : (L : ℝ) ≤ 400 := by exact_mod_cast (by omega : L ≤ 400)
    linarith

/-- Continuous overtime units incurred by a surgery of realized duration `realDur` starting at
slot `t` against overtime threshold `cutoff`. -/
def realizedOvertimeUnits (cutoff realDur : ℝ) (t : ℕ) : ℝ :=
  max 0 (min realDur ((t : ℝ) + realDur - cutoff))

lemma realizedOvertimeUnits_def (cutoff realDur : ℝ) (t : ℕ) :
    realizedOvertimeUnits cutoff realDur t = max 0 (min realDur ((t : ℝ) + realDur - cutoff)) :=
  rfl

/-- On integer shift length `normalLen` and integer duration `dur`, `realizedOvertimeUnits` agrees
with discrete `overtimeUnits`. -/
@[simp] theorem realizedOvertimeUnits_nat_eq_overtimeUnits (normalLen dur t : ℕ) :
    realizedOvertimeUnits (normalLen : ℝ) (dur : ℝ) t = (overtimeUnits normalLen dur t : ℝ) := by
  rw [realizedOvertimeUnits_def, overtimeUnits_def]
  have hD : (0 : ℝ) ≤ (dur : ℝ) := Nat.cast_nonneg _
  split_ifs with h1 h2
  · have hlt : (t : ℝ) + (dur : ℝ) < (normalLen : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_zero, max_eq_left (min_le_of_right_le (by linarith))]
  · have hle : (normalLen : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2
    rw [min_eq_left (by linarith), max_eq_right hD]
  · have hge : normalLen ≤ t + dur := not_lt.mp h1
    have hgeR : (normalLen : ℝ) ≤ (t : ℝ) + (dur : ℝ) := by exact_mod_cast hge
    have hltR : (t : ℝ) < (normalLen : ℝ) := by exact_mod_cast (not_le.mp h2)
    rw [Nat.cast_sub hge, Nat.cast_add, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Increasing the overtime threshold `cutoff` monotonically decreases realized overtime units. -/
theorem realizedOvertimeUnits_antitone_cutoff {c₁ c₂ realDur : ℝ} (hc : c₁ ≤ c₂) (t : ℕ) :
    realizedOvertimeUnits c₂ realDur t ≤ realizedOvertimeUnits c₁ realDur t := by
  rw [realizedOvertimeUnits_def, realizedOvertimeUnits_def]
  exact max_le (le_max_left _ _)
    ((le_min (min_le_left _ _) ((min_le_right _ _).trans (by linarith))).trans (le_max_right _ _))

/-- Rolling-horizon freeze predicate locking `x_{idt}` and `y_d` on `frozenDays` to `(x₀, y₀)`. -/
def IsRollingHorizonFrozen {ι δ : Type*} (frozenDays : Finset δ)
    (x₀ : ι → δ → ℕ → ℝ) (y₀ : δ → ℤ) (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) : Prop :=
  (∀ i, ∀ d ∈ frozenDays, ∀ t, x i d t = x₀ i d t) ∧ (∀ d ∈ frozenDays, y d = y₀ d)

@[simp, grind =] lemma isRollingHorizonFrozen_iff {ι δ : Type*} (frozenDays : Finset δ)
    (x₀ : ι → δ → ℕ → ℝ) (y₀ : δ → ℤ) (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) :
    IsRollingHorizonFrozen frozenDays x₀ y₀ x y ↔
      ((∀ i, ∀ d ∈ frozenDays, ∀ t, x i d t = x₀ i d t) ∧ (∀ d ∈ frozenDays, y d = y₀ d)) :=
  Iff.rfl

/-- Freezing a larger set of near-term days imposes a stronger restriction. -/
theorem rollingHorizonFreeze_antitone {ι δ : Type*} {frozenDays₁ frozenDays₂ : Finset δ}
    (hSub : frozenDays₁ ⊆ frozenDays₂) {x₀ : ι → δ → ℕ → ℝ} {y₀ : δ → ℤ}
    {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} (hFrozen : IsRollingHorizonFrozen frozenDays₂ x₀ y₀ x y) :
    IsRollingHorizonFrozen frozenDays₁ x₀ y₀ x y :=
  ⟨fun i d hd t ↦ hFrozen.1 i d (hSub hd) t, fun d hd ↦ hFrozen.2 d (hSub hd)⟩

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Schedule-level realized overtime cost under duration perturbations `eps` and overtime threshold
`cutoff` (with buffer time consumed before overtime). -/
def realizedPMIORPSOvertimeCost (P : IORPSProblem ι σ δ ρ) (eps : ι → ℝ) (cutoff : ℝ)
    (x : ι → δ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i,
    P.overtimeRate * realizedOvertimeUnits cutoff (realizedDuration (P.duration i) (eps i)) t *
      x i d t

lemma realizedPMIORPSOvertimeCost_def (P : IORPSProblem ι σ δ ρ) (eps : ι → ℝ) (cutoff : ℝ)
    (x : ι → δ → ℕ → ℝ) :
    realizedPMIORPSOvertimeCost P eps cutoff x =
      ∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i,
        P.overtimeRate * realizedOvertimeUnits cutoff (realizedDuration (P.duration i) (eps i)) t *
          x i d t := rfl

/-- Schedule-level realized total three-index objective holding decisions `(x, y, z)` fixed under
realized surgery durations `realizedDuration (P.duration i) (eps i)` and overtime threshold
`cutoff`. -/
def realizedPMIORPSObjective (P : IORPSProblem ι σ δ ρ) (eps : ι → ℝ) (cutoff : ℝ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) (z : ι → ℝ) : ℝ :=
  (∑ i ∈ P.elective, P.postponeCost * z i) + (∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
    realizedPMIORPSOvertimeCost P eps cutoff x

lemma realizedPMIORPSObjective_def (P : IORPSProblem ι σ δ ρ) (eps : ι → ℝ) (cutoff : ℝ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) (z : ι → ℝ) :
    realizedPMIORPSObjective P eps cutoff x y z =
      (∑ i ∈ P.elective, P.postponeCost * z i) + (∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
        realizedPMIORPSOvertimeCost P eps cutoff x := rfl

/-- Under zero perturbation (`eps = 0`) and nominal shift threshold `|T₁|`, realized total
objective coincides with the deterministic objective `pmiorpsObjective`. -/
theorem realizedPMIORPSObjective_zero_eps (P : IORPSProblem ι σ δ ρ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) (z : ι → ℝ) :
    realizedPMIORPSObjective P (fun _ ↦ 0) (P.normalSlots.card : ℝ) x y z =
      pmiorpsObjective P x y z := by
  rw [realizedPMIORPSObjective_def, realizedPMIORPSOvertimeCost_def, pmiorpsObjective_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  rw [realizedDuration_def, add_zero, mul_one, realizedOvertimeUnits_nat_eq_overtimeUnits,
    IORPSProblem.surgeryCost_def]

/-- For `0 ≤ P.overtimeRate` and nonnegative `x`, raising the overtime threshold `c₁ ≤ c₂`
monotonically reduces schedule-level realized overtime cost. -/
theorem realizedPMIORPSOvertimeCost_antitone_cutoff {P : IORPSProblem ι σ δ ρ} (eps : ι → ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hOvt : 0 ≤ P.overtimeRate) {x : ι → δ → ℕ → ℝ}
    (hx : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ t ∈ P.startSlots i, 0 ≤ x i d t) :
    realizedPMIORPSOvertimeCost P eps c₂ x ≤ realizedPMIORPSOvertimeCost P eps c₁ x := by
  rw [realizedPMIORPSOvertimeCost_def, realizedPMIORPSOvertimeCost_def]
  refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun t ht ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (realizedOvertimeUnits_antitone_cutoff hc t) hOvt)
    (hx i hi d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2 t ht)

/-- For `0 ≤ P.overtimeRate` and nonnegative `x`, raising the overtime threshold `c₁ ≤ c₂`
monotonically reduces the realized total objective on fixed `(x, y, z)`. -/
theorem realizedPMIORPSObjective_antitone_cutoff {P : IORPSProblem ι σ δ ρ} (eps : ι → ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hOvt : 0 ≤ P.overtimeRate) {x : ι → δ → ℕ → ℝ} (y : δ → ℤ)
    (z : ι → ℝ)
    (hx : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ t ∈ P.startSlots i, 0 ≤ x i d t) :
    realizedPMIORPSObjective P eps c₂ x y z ≤ realizedPMIORPSObjective P eps c₁ x y z := by
  rw [realizedPMIORPSObjective_def, realizedPMIORPSObjective_def]
  linarith [realizedPMIORPSOvertimeCost_antitone_cutoff eps hc hOvt hx]

/-- On a 480-minute regular shift (`|T₁| = 480`) with buffer `80 ≤ B` consumed before overtime and
perturbations `|eps i| ≤ 1 / 5`, any schedule `x` supported on regular-shift buffered placements
(`t + P.duration i ≤ 480 - B`) incurs zero realized overtime cost. -/
theorem realizedPMIORPSOvertimeCost_eq_zero_of_regularShift_buffer {P : IORPSProblem ι σ δ ρ}
    {B : ℕ} (hNorm : P.normalSlots.card = 480) (hB : 80 ≤ B)
    {eps : ι → ℝ} (heps : ∀ i ∈ P.allSurgeries, |eps i| ≤ 1 / 5) {x : ι → δ → ℕ → ℝ}
    (hBuf : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
      ∀ t ∈ P.startSlots i, x i d t ≠ 0 → t + P.duration i ≤ 480 - B) :
    realizedPMIORPSOvertimeCost P eps (P.normalSlots.card : ℝ) x = 0 := by
  rw [realizedPMIORPSOvertimeCost_def, hNorm]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun d hd ↦
    Finset.sum_eq_zero fun t ht ↦ ?_
  by_cases hx0 : x i d t = 0
  · rw [hx0, mul_zero]
  · have hLe := hBuf i hi d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2 t ht hx0
    have hSpill : (6 / 5 : ℝ) * ((t + P.duration i : ℕ) : ℝ) ≤ 480 :=
      (regularShift_no_spillover_iff B).mpr hB (t + P.duration i) hLe
    have hDur := (realizedDuration_bounds (P.duration i) (heps i hi)).2
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hEnd : (t : ℝ) + realizedDuration (P.duration i) (eps i) - ((480 : ℕ) : ℝ) ≤ 0 := by
      push_cast at hSpill ⊢; linarith
    rw [realizedOvertimeUnits_def, max_eq_left ((min_le_right _ _).trans hEnd), mul_zero, zero_mul]

/-- Under the hypotheses of `realizedPMIORPSOvertimeCost_eq_zero_of_regularShift_buffer`, the
realized total objective reduces to postponement plus OR-opening cost. -/
theorem realizedPMIORPSObjective_eq_of_regularShift_buffer {P : IORPSProblem ι σ δ ρ}
    {B : ℕ} (hNorm : P.normalSlots.card = 480) (hB : 80 ≤ B)
    {eps : ι → ℝ} (heps : ∀ i ∈ P.allSurgeries, |eps i| ≤ 1 / 5)
    {x : ι → δ → ℕ → ℝ} (y : δ → ℤ) (z : ι → ℝ)
    (hBuf : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
      ∀ t ∈ P.startSlots i, x i d t ≠ 0 → t + P.duration i ≤ 480 - B) :
    realizedPMIORPSObjective P eps (P.normalSlots.card : ℝ) x y z =
      (∑ i ∈ P.elective, P.postponeCost * z i) + (∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) := by
  rw [realizedPMIORPSObjective_def,
    realizedPMIORPSOvertimeCost_eq_zero_of_regularShift_buffer hNorm hB heps hBuf, add_zero]

/-- Rolling-horizon freeze constraints restrict the feasible set to a subset of
`IsPMIORPSFeasible P`. -/
theorem rollingHorizonFreeze_feasible_subset (P : IORPSProblem ι σ δ ρ) (frozenDays : Finset δ)
    (x₀ : ι → δ → ℕ → ℝ) (y₀ : δ → ℤ) :
    {p : (ι → δ → ℕ → ℝ) × (δ → ℤ) × (ι → ℝ) |
      IsPMIORPSFeasible P p.1 p.2.1 p.2.2 ∧ IsRollingHorizonFrozen frozenDays x₀ y₀ p.1 p.2.1} ⊆
    {p : (ι → δ → ℕ → ℝ) × (δ → ℤ) × (ι → ℝ) | IsPMIORPSFeasible P p.1 p.2.1 p.2.2} :=
  fun _ hp ↦ hp.1

/-- Any elective surgery scheduled on a frozen day in `(x₀, y₀)` cannot be postponed (`z i = 0`)
in any feasible rolling-horizon extension. -/
theorem rollingHorizonFreeze_elective_not_postponed {P : IORPSProblem ι σ δ ρ}
    {frozenDays : Finset δ} {x₀ : ι → δ → ℕ → ℝ} {y₀ : δ → ℤ}
    {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ}
    (hFeas : IsPMIORPSFeasible P x y z) (hFrozen : IsRollingHorizonFrozen frozenDays x₀ y₀ x y)
    {i : ι} (hi : i ∈ P.elective) {d : δ} (hdDays : d ∈ P.days) (hdd : d ≤ P.dueDate i)
    (hdFrozen : d ∈ frozenDays) (hx₀ : (∑ t ∈ P.startSlots i, x₀ i d t) = 1) : z i = 0 := by
  have hAssign := hFeas.toInt.electiveAssign i hi
  have hDayEq : (∑ t ∈ P.startSlots i, x i d t) = 1 := by
    rw [Finset.sum_congr rfl fun t _ ↦ hFrozen.1 i d hdFrozen t, hx₀]
  have hDayLe : (∑ t ∈ P.startSlots i, x i d t) ≤
      ∑ d' ∈ P.days with d' ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d' t :=
    Finset.single_le_sum (fun d' hd' ↦ Finset.sum_nonneg fun t ht ↦
      (hFeas.toInt.binX i (P.mem_allSurgeries.mpr (.inr hi)) d'
        (Finset.mem_filter.mp hd').1 (Finset.mem_filter.mp hd').2 t ht).nonneg)
      (Finset.mem_filter.mpr ⟨hdDays, hdd⟩)
  linarith [(hFeas.toInt.binZ i hi).nonneg]

end DurationUncertaintyAndRollingHorizon

/-! ### 3. Same-day emergency arrival insertion -/

section EmergencyArrivals

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Same-day emergency arrival instance adjoining exogenous emergency surgeries `emerg` (disjoint
from `P.mandatory` and `P.elective`) to `P.mandatory` and assigning emergency surgeon workloads
`emergSurgeon`, while keeping `elective`, `days`, `rooms`, `availRooms`, `surgeonAvail`, time
slots, and cost parameters unchanged. -/
def insertEmergencyProblem (P : IORPSProblem ι σ δ ρ) (emerg : Finset ι)
    (emergSurgeon : σ → Finset ι) (hDisj : Disjoint P.allSurgeries emerg)
    (hStartSub : ∀ i ∈ emerg, P.startSlots i ⊆ P.allSlots) (hDurPos : ∀ i ∈ emerg, 0 < P.duration i)
    (hSurgSub : ∀ l ∈ P.surgeons,
      P.surgeonSurgeries l ∪ emergSurgeon l ⊆ (P.mandatory ∪ emerg) ∪ P.elective) :
    IORPSProblem ι σ δ ρ :=
  { P with
    mandatory := P.mandatory ∪ emerg
    disjoint_mandatory_elective := Finset.disjoint_union_left.mpr
      ⟨P.disjoint_mandatory_elective, (Finset.disjoint_union_left.mp hDisj).2.symm⟩
    surgeonSurgeries := fun l ↦ P.surgeonSurgeries l ∪ emergSurgeon l
    surgeonSurgeries_subset := hSurgSub
    startSlots_subset := fun i hi ↦ by
      rcases Finset.mem_union.mp hi with hm | he
      · exact (Finset.mem_union.mp hm).elim
          (fun hm0 ↦ P.startSlots_subset i (Finset.mem_union_left _ hm0)) (hStartSub i)
      · exact P.startSlots_subset i (Finset.mem_union_right _ he)
    duration_pos := fun i hi ↦ by
      rcases Finset.mem_union.mp hi with hm | he
      · exact (Finset.mem_union.mp hm).elim
          (fun hm0 ↦ P.duration_pos i (Finset.mem_union_left _ hm0)) (hDurPos i)
      · exact P.duration_pos i (Finset.mem_union_right _ he) }

@[simp] lemma insertEmergencyProblem_allSurgeries (P : IORPSProblem ι σ δ ρ) (emerg : Finset ι)
    (emergSurgeon : σ → Finset ι) (hDisj : Disjoint P.allSurgeries emerg)
    (hStartSub : ∀ i ∈ emerg, P.startSlots i ⊆ P.allSlots) (hDurPos : ∀ i ∈ emerg, 0 < P.duration i)
    (hSurgSub : ∀ l ∈ P.surgeons,
      P.surgeonSurgeries l ∪ emergSurgeon l ⊆ (P.mandatory ∪ emerg) ∪ P.elective) :
    (insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub hDurPos hSurgSub).allSurgeries =
      P.allSurgeries ∪ emerg :=
  Finset.union_right_comm P.mandatory emerg P.elective

/-- Any schedule `(x, y, z)` feasible for `insertEmergencyProblem` is also feasible for the
baseline instance `P`. -/
theorem insertEmergency_feasible_restrict {P : IORPSProblem ι σ δ ρ} {emerg : Finset ι}
    {emergSurgeon : σ → Finset ι} (hDisj : Disjoint P.allSurgeries emerg)
    (hStartSub : ∀ i ∈ emerg, P.startSlots i ⊆ P.allSlots) (hDurPos : ∀ i ∈ emerg, 0 < P.duration i)
    (hSurgSub : ∀ l ∈ P.surgeons,
      P.surgeonSurgeries l ∪ emergSurgeon l ⊆ (P.mandatory ∪ emerg) ∪ P.elective)
    {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ}
    (hFeas : IsPMIORPSFeasible
      (insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub hDurPos hSurgSub) x y z) :
    IsPMIORPSFeasible P x y z := by
  let P' := insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub hDurPos hSurgSub
  have hFeas' : IsPMIORPSFeasible P' x y z := hFeas
  have hAllSub : P.allSurgeries ⊆ P'.allSurgeries := by
    rw [insertEmergencyProblem_allSurgeries]; exact Finset.subset_union_left
  refine ⟨⟨fun i hi d hd hdd t ht ↦ hFeas'.toInt.binX i (hAllSub hi) d hd hdd t ht,
    hFeas'.toInt.binZ, fun i hi ↦ hFeas'.toInt.mandatoryAssign i (Finset.mem_union_left _ hi),
    hFeas'.toInt.electiveAssign, fun d hd t ht ↦ ?_, fun l hl d hd t ht ↦ ?_, fun l hl d hd ↦ ?_,
    hFeas'.toInt.orMaxBound⟩, hFeas'.nonnegY⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hAllSub)
      fun i hi _ ↦ Finset.sum_nonneg fun t' ht' ↦
        (hFeas'.toInt.binX i (Finset.mem_filter.mp hi).1 d hd (Finset.mem_filter.mp hi).2
          t' (Finset.mem_filter.mp ht').1).nonneg).trans (hFeas'.toInt.orCapacity d hd t ht)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ Finset.subset_union_left) fun i hi _ ↦ Finset.sum_nonneg
        fun t' ht' ↦ (hFeas'.toInt.binX i (hSurgSub l hl (Finset.mem_filter.mp hi).1) d hd
          (Finset.mem_filter.mp hi).2 t' (Finset.mem_filter.mp ht').1).nonneg).trans
      (hFeas'.toInt.surgeonNoOverlap l hl d hd t ht)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ Finset.subset_union_left) fun i hi _ ↦ Finset.sum_nonneg
        fun t ht ↦ mul_nonneg (Nat.cast_nonneg _)
          (hFeas'.toInt.binX i (hSurgSub l hl (Finset.mem_filter.mp hi).1) d hd
            (Finset.mem_filter.mp hi).2 t ht).nonneg).trans
      (hFeas'.toInt.surgeonAvailBound l hl d hd)

/-- Exact objective decomposition for `insertEmergencyProblem`: postponement and operating-room
opening terms match `P`, while emergency arrivals contribute their overtime cost. -/
theorem insertEmergency_objective_eq_add (P : IORPSProblem ι σ δ ρ) (emerg : Finset ι)
    (emergSurgeon : σ → Finset ι) (hDisj : Disjoint P.allSurgeries emerg)
    (hStartSub : ∀ i ∈ emerg, P.startSlots i ⊆ P.allSlots) (hDurPos : ∀ i ∈ emerg, 0 < P.duration i)
    (hSurgSub : ∀ l ∈ P.surgeons,
      P.surgeonSurgeries l ∪ emergSurgeon l ⊆ (P.mandatory ∪ emerg) ∪ P.elective)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) (z : ι → ℝ) :
    pmiorpsObjective
      (insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub hDurPos hSurgSub) x y z =
      pmiorpsObjective P x y z +
        ∑ i ∈ emerg, ∑ d ∈ P.days with d ≤ P.dueDate i,
          ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t := by
  let P' := insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub hDurPos hSurgSub
  change pmiorpsObjective P' x y z = _; rw [pmiorpsObjective_def, pmiorpsObjective_def]
  have hAll := insertEmergencyProblem_allSurgeries P emerg emergSurgeon hDisj hStartSub hDurPos
    hSurgSub
  change (∑ i ∈ P.elective, P.postponeCost * z i) + (∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
    (∑ i ∈ P'.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t) = _
  rw [hAll, Finset.sum_union hDisj]; ring

/-- When `0 ≤ P.overtimeRate`, adjoining exogenous emergency surgeries never decreases the
three-index objective value on any feasible schedule of `insertEmergencyProblem`. -/
theorem insertEmergency_objective_le {P : IORPSProblem ι σ δ ρ} {emerg : Finset ι}
    {emergSurgeon : σ → Finset ι} (hDisj : Disjoint P.allSurgeries emerg)
    (hStartSub : ∀ i ∈ emerg, P.startSlots i ⊆ P.allSlots) (hDurPos : ∀ i ∈ emerg, 0 < P.duration i)
    (hSurgSub : ∀ l ∈ P.surgeons,
      P.surgeonSurgeries l ∪ emergSurgeon l ⊆ (P.mandatory ∪ emerg) ∪ P.elective)
    (hOvt : 0 ≤ P.overtimeRate) {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ}
    (hFeas : IsPMIORPSFeasible
      (insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub hDurPos hSurgSub) x y z) :
    pmiorpsObjective P x y z ≤ pmiorpsObjective
      (insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub hDurPos hSurgSub) x y z := by
  rw [insertEmergency_objective_eq_add]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun d hd ↦
    Finset.sum_nonneg fun t ht ↦ mul_nonneg ?_ ?_)
  · rw [IORPSProblem.surgeryCost_def]; exact mul_nonneg hOvt (Nat.cast_nonneg _)
  · have hi' : i ∈ (insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub
        hDurPos hSurgSub).allSurgeries := by
      rw [insertEmergencyProblem_allSurgeries]; exact Finset.mem_union_right _ hi
    exact (hFeas.toInt.binX i hi' d (Finset.mem_filter.mp hd).1
      (Finset.mem_filter.mp hd).2 t ht).nonneg

/-- Under rolling-horizon rescheduling where all days `d < d₀` are frozen to a baseline `x₀` in
which exogenous emergency surgery `i ∈ emerg` is unscheduled, due date `P.dueDate i = d₀` forces
same-day insertion `(∑ t ∈ P.startSlots i, x i d₀ t) = 1` on arrival day `d₀`. -/
theorem insertEmergency_rollingHorizon_sameDay {P : IORPSProblem ι σ δ ρ} {emerg : Finset ι}
    {emergSurgeon : σ → Finset ι} (hDisj : Disjoint P.allSurgeries emerg)
    (hStartSub : ∀ i ∈ emerg, P.startSlots i ⊆ P.allSlots) (hDurPos : ∀ i ∈ emerg, 0 < P.duration i)
    (hSurgSub : ∀ l ∈ P.surgeons,
      P.surgeonSurgeries l ∪ emergSurgeon l ⊆ (P.mandatory ∪ emerg) ∪ P.elective)
    {frozenDays : Finset δ} {x₀ : ι → δ → ℕ → ℝ} {y₀ : δ → ℤ}
    {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ}
    (hFeas : IsPMIORPSFeasible
      (insertEmergencyProblem P emerg emergSurgeon hDisj hStartSub hDurPos hSurgSub) x y z)
    (hFrozen : IsRollingHorizonFrozen frozenDays x₀ y₀ x y) {i : ι} (hi : i ∈ emerg)
    {d₀ : δ} (hd₀ : d₀ ∈ P.days) (hDue : P.dueDate i = d₀)
    (hPriorFrozen : ∀ d ∈ P.days, d < d₀ → d ∈ frozenDays)
    (hx₀Zero : ∀ d ∈ frozenDays, ∀ t ∈ P.startSlots i, x₀ i d t = 0) :
    (∑ t ∈ P.startSlots i, x i d₀ t) = 1 := by
  have hMand := hFeas.toInt.mandatoryAssign i (Finset.mem_union_right _ hi)
  change (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t) = 1 at hMand
  rw [hDue] at hMand; rw [← hMand]; symm
  refine Finset.sum_eq_single d₀ (fun d hd hne ↦ Finset.sum_eq_zero fun t ht ↦ ?_)
    (fun hNot ↦ (hNot (Finset.mem_filter.mpr ⟨hd₀, le_rfl⟩)).elim)
  have hdf := hPriorFrozen d (Finset.mem_filter.mp hd).1
    (lt_of_le_of_ne (Finset.mem_filter.mp hd).2 hne)
  rw [hFrozen.1 i d hdf t, hx₀Zero d hdf t ht]

end EmergencyArrivals

end RobustnessAndDisruption

end Papers.arxiv_2604_22977
