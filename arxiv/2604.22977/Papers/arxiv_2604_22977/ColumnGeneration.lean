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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2604_22977.Formulations

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Column Generation Master Formulation and Full Pattern Pool Equivalence

Formalizes daily schedule patterns (`DailyPattern`, `patternCost`, `PatternCovers`), the master
problem `M-CG` and its LP relaxation (`mcgObjective`, `IsMCGFeasible`, `IsMCGLPFeasible`,
`MCGSchedule`), bidirectional schedule embeddings (`PMIORPSSchedule.toMCGSchedule`,
`MCGSchedule.toPMIORPSSchedule`, `pmiorpsObjective_toPMIORPSSchedule_le`), and optimal-value
equivalence on `allDailyPatterns` (`dailyPattern_mem_allDailyPatterns`,
`exists_mcg_allDailyPatterns_iff_exists_pmiorps`, `sInf_mcgObjective_allDailyPatterns_eq`).

## Main declarations

- `Papers.arxiv_2604_22977.DailyPattern`, `Papers.arxiv_2604_22977.patternCost`,
  `Papers.arxiv_2604_22977.PatternCovers`, `Papers.arxiv_2604_22977.DailyPattern.ofDaySlice`
- `Papers.arxiv_2604_22977.IsMCGFeasible`, `Papers.arxiv_2604_22977.IsMCGLPFeasible`,
  `Papers.arxiv_2604_22977.MCGSchedule`, `Papers.arxiv_2604_22977.PMIORPSSchedule.toMCGSchedule`
- `Papers.arxiv_2604_22977.MCGSchedule.toPMIORPSSchedule`,
  `Papers.arxiv_2604_22977.allDailyPatterns`,
  `Papers.arxiv_2604_22977.sInf_mcgObjective_allDailyPatterns_eq`

## Source correspondence

- `main.tex` (`arXiv:2604.22977v1`), Section 6.1
  (`\label{CG_mathematical_model}`, Table `\ref{tab_3}`, Eqs. `\ref{Eq_34}`–`\ref{Eq_37}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_22977

open Optimization (IsBinary)

private lemma sum_binary_eq_ite_exists {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) (hle : ∑ a ∈ s, f a ≤ 1) :
    (∑ a ∈ s, f a) = if ∃ a ∈ s, f a = 1 then 1 else 0 := by
  classical split_ifs with hex
  · obtain ⟨a₀, ha₀, ha₀_eq⟩ := hex
    exact le_antisymm hle (ha₀_eq ▸ Finset.single_le_sum (fun a ha ↦ (hf a ha).nonneg) ha₀)
  · push Not at hex; exact Finset.sum_eq_zero fun a ha ↦ (hf a ha).eq_zero_of_ne_one (hex a ha)

/-- Interchanging summation over planning days and due-date-filtered surgeries. -/
lemma sum_days_filter_dueDate {ι δ : Type*} [LinearOrder δ]
    (S : Finset ι) (D : Finset δ) (due : ι → δ) (f : ι → δ → ℝ) :
    (∑ d ∈ D, ∑ i ∈ S with d ≤ due i, f i d) = ∑ i ∈ S, ∑ d ∈ D with d ≤ due i, f i d := by
  classical simp_rw [Finset.sum_filter]; exact Finset.sum_comm

/-- Single-day start indicator sum is bounded by the multi-day sum over feasible days. -/
lemma single_day_sum_le_horizon {ι δ : Type*} [LinearOrder δ]
    (D : Finset δ) (S : Finset ℕ) (due : ι → δ) (x : ι → δ → ℕ → ℝ) {i : ι} {d : δ}
    (hd : d ∈ D) (hdd : d ≤ due i) (hbin : ∀ d' ∈ D, d' ≤ due i → ∀ t ∈ S, IsBinary (x i d' t)) :
    (∑ t ∈ S, x i d t) ≤ ∑ d' ∈ D with d' ≤ due i, ∑ t ∈ S, x i d' t := by
  classical
  exact Finset.single_le_sum (fun d' hd' ↦ Finset.sum_nonneg fun t ht ↦
    (hbin d' (Finset.mem_filter.mp hd').1 (Finset.mem_filter.mp hd').2 t ht).nonneg)
    (Finset.mem_filter.mpr ⟨hd, hdd⟩)

/-- Indicator selector returning `a` when `r = 1` and `b` otherwise. -/
noncomputable def selVal {α : Type*} (r : ℝ) (a b : α) : α :=
  @ite α (r = 1) (Classical.propDecidable _) a b
private lemma selVal_one {α : Type*} (a b : α) : selVal 1 a b = a := by
  rw [selVal]; split_ifs with h <;> [rfl; exact absurd rfl h]
private lemma selVal_ne_one {α : Type*} {r : ℝ} (hr : r ≠ 1) (a b : α) : selVal r a b = b := by
  rw [selVal]; split_ifs with h <;> [exact absurd h hr; rfl]

/-- Indicator of a finite surgery-slot support `supp : Finset (ι × ℕ)`. -/
def patternSupportInd {ι : Type*} [DecidableEq ι] (supp : Finset (ι × ℕ)) (i : ι) (t : ℕ) : ℝ :=
  if (i, t) ∈ supp then 1 else 0
lemma isBinary_patternSupportInd {ι : Type*} [DecidableEq ι]
    (supp : Finset (ι × ℕ)) (i : ι) (t : ℕ) : IsBinary (patternSupportInd supp i t) := by
  rw [patternSupportInd]
  split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]

section Models
variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-! ### Daily schedule patterns -/

/-- A valid single-day operating-room schedule pattern `j ∈ J_d` on day `day ∈ P.days`. -/
@[ext]
structure DailyPattern (P : IORPSProblem ι σ δ ρ) where
  /-- Planning horizon day `d` to which this schedule pattern belongs. -/
  day : δ
  /-- Proof that `day` belongs to `P.days`. -/
  day_mem : day ∈ P.days
  /-- Single-day surgery start indicators `x_{it}` on `day`. -/
  x : ι → ℕ → ℝ
  /-- Number of operating rooms opened on `day`. -/
  y : ℤ
  /-- Surgery start indicators are binary on feasible surgery-slot pairs for `day`. -/
  binX : ∀ i ∈ P.allSurgeries, day ≤ P.dueDate i → ∀ t ∈ P.startSlots i, IsBinary (x i t)
  /-- Number of opened operating rooms is nonnegative. -/
  nonnegY : 0 ≤ y
  /-- Each surgery starts at most once on `day`. -/
  singleStart : ∀ i ∈ P.allSurgeries, day ≤ P.dueDate i → (∑ t ∈ P.startSlots i, x i t) ≤ 1
  /-- Active surgeries at any slot `t` do not exceed opened rooms `y`. -/
  orCapacity : ∀ t ∈ P.allSlots, (∑ i ∈ P.allSurgeries with day ≤ P.dueDate i,
    ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i t') ≤ (y : ℝ)
  /-- Each surgeon performs at most one active surgery at any slot `t` on `day`. -/
  surgeonNoOverlap : ∀ l ∈ P.surgeons, ∀ t ∈ P.allSlots, (∑ i ∈ P.surgeonSurgeries l with
    day ≤ P.dueDate i, ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i t') ≤ 1
  /-- Total duration of surgeries scheduled for surgeon `l` on `day` respects availability. -/
  surgeonAvailBound : ∀ l ∈ P.surgeons, (∑ i ∈ P.surgeonSurgeries l with day ≤ P.dueDate i,
    ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * x i t) ≤ (P.surgeonAvail l day : ℝ)
  /-- Number of opened operating rooms does not exceed rooms available on `day`. -/
  orMaxBound : y ≤ ((P.availRooms day).card : ℤ)

/-- Classical decidable equality instance on `DailyPattern P`. -/
noncomputable instance instDecidableEqDailyPattern (P : IORPSProblem ι σ δ ρ) :
    DecidableEq (DailyPattern P) := Classical.decEq _

/-- Direct cost `c_j` of a daily schedule pattern `p`: OR opening cost plus overtime cost. -/
def patternCost (P : IORPSProblem ι σ δ ρ) (p : DailyPattern P) : ℝ :=
  P.orOpenCost * (p.y : ℝ) + ∑ i ∈ P.allSurgeries with p.day ≤ P.dueDate i,
    ∑ t ∈ P.startSlots i, P.surgeryCost i t * p.x i t
lemma patternCost_def (P : IORPSProblem ι σ δ ρ) (p : DailyPattern P) :
    patternCost P p = P.orOpenCost * (p.y : ℝ) + ∑ i ∈ P.allSurgeries with p.day ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, P.surgeryCost i t * p.x i t := rfl

/-- Membership predicate `j ∈ J'_i` expressing that daily pattern `p` schedules surgery `i`. -/
def PatternCovers (P : IORPSProblem ι σ δ ρ) (p : DailyPattern P) (i : ι) : Prop :=
  i ∈ P.allSurgeries ∧ p.day ≤ P.dueDate i ∧ ∃ t ∈ P.startSlots i, p.x i t = 1
lemma patternCovers_def (P : IORPSProblem ι σ δ ρ) (p : DailyPattern P) (i : ι) :
    PatternCovers P p i ↔
      i ∈ P.allSurgeries ∧ p.day ≤ P.dueDate i ∧ ∃ t ∈ P.startSlots i, p.x i t = 1 := Iff.rfl

/-- Classical decidability instance for `PatternCovers`. -/
noncomputable instance instDecidablePatternCovers (P : IORPSProblem ι σ δ ρ)
    (p : DailyPattern P) (i : ι) : Decidable (PatternCovers P p i) := Classical.propDecidable _
@[simp] lemma patternCovers_of_not_mem {P : IORPSProblem ι σ δ ρ} {p : DailyPattern P} {i : ι}
    (hi : i ∉ P.allSurgeries) : ¬ PatternCovers P p i := fun h ↦ hi h.1
@[simp] lemma patternCovers_of_dueDate_lt {P : IORPSProblem ι σ δ ρ} {p : DailyPattern P} {i : ι}
    (hd : P.dueDate i < p.day) : ¬ PatternCovers P p i := fun h ↦ (not_le_of_gt hd) h.2.1
lemma PatternCovers.mem_allSurgeries {P : IORPSProblem ι σ δ ρ} {p : DailyPattern P} {i : ι}
    (h : PatternCovers P p i) : i ∈ P.allSurgeries := h.1
lemma PatternCovers.day_le_dueDate {P : IORPSProblem ι σ δ ρ} {p : DailyPattern P} {i : ι}
    (h : PatternCovers P p i) : p.day ≤ P.dueDate i := h.2.1

/-- Sum of start indicators over `P.startSlots i` equals the indicator of `PatternCovers`. -/
lemma DailyPattern.sum_startSlots_eq_ite {P : IORPSProblem ι σ δ ρ} (p : DailyPattern P)
    {i : ι} (hi : i ∈ P.allSurgeries) (hdd : p.day ≤ P.dueDate i) :
    (∑ t ∈ P.startSlots i, p.x i t) = if PatternCovers P p i then 1 else 0 := by
  classical
  rw [sum_binary_eq_ite_exists (P.startSlots i) (p.binX i hi hdd) (p.singleStart i hi hdd)]
  exact if_congr ⟨fun hex ↦ ⟨hi, hdd, hex⟩, fun hcov ↦ hcov.2.2⟩ rfl rfl
lemma PatternCovers.sum_startSlots_eq_one {P : IORPSProblem ι σ δ ρ} {p : DailyPattern P}
    {i : ι} (h : PatternCovers P p i) : (∑ t ∈ P.startSlots i, p.x i t) = 1 := by
  rw [p.sum_startSlots_eq_ite h.1 h.2.1]; simp [h]

lemma restrictX_eq {P : IORPSProblem ι σ δ ρ} (x : ι → ℕ → ℝ) {d : δ} {i : ι} {t : ℕ}
    (hi : i ∈ P.allSurgeries) (hdd : d ≤ P.dueDate i) (ht : t ∈ P.startSlots i) :
    (if i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ t ∈ P.startSlots i then x i t else 0) = x i t := by
  simp only [hi, hdd, ht, and_self, ↓reduceIte]
lemma sum_restrictX_active {P : IORPSProblem ι σ δ ρ} (x : ι → ℕ → ℝ) (S : Finset ι)
    (hS : S ⊆ P.allSurgeries) (d : δ) (t : ℕ) :
    (∑ i ∈ S with d ≤ P.dueDate i, ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t',
      if i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ t' ∈ P.startSlots i then x i t' else 0) =
      ∑ i ∈ S with d ≤ P.dueDate i,
        ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i t' :=
  Finset.sum_congr rfl fun _ hi ↦ Finset.sum_congr rfl fun _ ht' ↦ restrictX_eq x
    (hS (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp ht').1
lemma sum_restrictX_slots {P : IORPSProblem ι σ δ ρ} (x : ι → ℕ → ℝ) (S : Finset ι)
    (hS : S ⊆ P.allSurgeries) (d : δ) (w : ι → ℕ → ℝ) :
    (∑ i ∈ S with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, w i t *
      (if i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ t ∈ P.startSlots i then x i t else 0)) =
      ∑ i ∈ S with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, w i t * x i t :=
  Finset.sum_congr rfl fun _ hi ↦ Finset.sum_congr rfl fun _ ht ↦ by
    rw [restrictX_eq x (hS (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2 ht]

/-- Constructing a normalized `DailyPattern P` from a valid single-day slice `(x, y)` on `d`. -/
def DailyPattern.ofDaySlice (P : IORPSProblem ι σ δ ρ) (d : δ) (hd : d ∈ P.days)
    (x : ι → ℕ → ℝ) (y : ℤ)
    (hbin : ∀ i ∈ P.allSurgeries, d ≤ P.dueDate i → ∀ t ∈ P.startSlots i, IsBinary (x i t))
    (hy0 : 0 ≤ y)
    (hsingle : ∀ i ∈ P.allSurgeries, d ≤ P.dueDate i → (∑ t ∈ P.startSlots i, x i t) ≤ 1)
    (hor : ∀ t ∈ P.allSlots, (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i t') ≤ (y : ℝ))
    (hnoov : ∀ l ∈ P.surgeons, ∀ t ∈ P.allSlots, (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i t') ≤ 1)
    (havail : ∀ l ∈ P.surgeons, (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * x i t) ≤ (P.surgeonAvail l d : ℝ))
    (hmax : y ≤ ((P.availRooms d).card : ℤ)) : DailyPattern P where
  day := d; day_mem := hd; y := y; nonnegY := hy0; orMaxBound := hmax
  x i t := if i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ t ∈ P.startSlots i then x i t else 0
  binX i hi hdd t ht := by rw [restrictX_eq x hi hdd ht]; exact hbin i hi hdd t ht
  singleStart i hi hdd := (Finset.sum_congr rfl fun t ht ↦ restrictX_eq x hi hdd ht) ▸
    hsingle i hi hdd
  orCapacity t ht := (sum_restrictX_active x P.allSurgeries Finset.Subset.rfl d t) ▸ hor t ht
  surgeonNoOverlap l hl t ht :=
    (sum_restrictX_active x (P.surgeonSurgeries l) (P.surgeonSurgeries_subset l hl) d t) ▸
      hnoov l hl t ht
  surgeonAvailBound l hl :=
    (sum_restrictX_slots x (P.surgeonSurgeries l) (P.surgeonSurgeries_subset l hl) d
      (fun i _ ↦ (P.duration i : ℝ))) ▸ havail l hl

/-- Normalized canonical single-day pattern extracted from a `PMIORPSSchedule` on day `d`. -/
def PMIORPSSchedule.dailyPattern {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    (d : δ) (hd : d ∈ P.days) : DailyPattern P :=
  DailyPattern.ofDaySlice P d hd (fun i t ↦ s.x i d t) (s.y d)
    (fun i hi hdd t ht ↦ s.feasible.toInt.binX i hi d hd hdd t ht) (s.feasible.nonnegY d hd)
    (fun i hi hdd ↦ by
      have hday := single_day_sum_le_horizon P.days (P.startSlots i) P.dueDate s.x hd hdd
        (fun d' hd' hdd' t ht ↦ s.feasible.toInt.binX i hi d' hd' hdd' t ht)
      rcases P.mem_allSurgeries.mp hi with hi1 | hi2
      · exact hday.trans_eq (s.feasible.toInt.mandatoryAssign i hi1)
      · linarith [hday, s.feasible.toInt.electiveAssign i hi2,
          (s.feasible.toInt.binZ i hi2).nonneg])
    (fun t ht ↦ s.feasible.toInt.orCapacity d hd t ht)
    (fun l hl t ht ↦ s.feasible.toInt.surgeonNoOverlap l hl d hd t ht)
    (fun l hl ↦ s.feasible.toInt.surgeonAvailBound l hl d hd) (s.feasible.toInt.orMaxBound d hd)

@[simp, grind =] lemma PMIORPSSchedule.dailyPattern_day {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) (d : δ) (hd : d ∈ P.days) : (s.dailyPattern d hd).day = d := rfl
@[simp, grind =] lemma PMIORPSSchedule.dailyPattern_y {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) (d : δ) (hd : d ∈ P.days) : (s.dailyPattern d hd).y = s.y d := rfl
@[simp, grind =] lemma PMIORPSSchedule.dailyPattern_x {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) (d : δ) (hd : d ∈ P.days) (i : ι) (t : ℕ) :
    (s.dailyPattern d hd).x i t =
      if i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ t ∈ P.startSlots i then s.x i d t else 0 := rfl
@[simp] lemma patternCovers_dailyPattern {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    (d : δ) (hd : d ∈ P.days) (i : ι) : PatternCovers P (s.dailyPattern d hd) i ↔
      i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ ∃ t ∈ P.startSlots i, s.x i d t = 1 := by
  rw [patternCovers_def, PMIORPSSchedule.dailyPattern_day]
  exact and_congr_right fun hi ↦ and_congr_right fun hdd ↦
    exists_congr fun t ↦ and_congr_right fun ht ↦ by simp [hi, hdd, ht]
@[simp] lemma patternCost_dailyPattern {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    (d : δ) (hd : d ∈ P.days) : patternCost P (s.dailyPattern d hd) = P.orOpenCost * (s.y d : ℝ) +
      ∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
        ∑ t ∈ P.startSlots i, P.surgeryCost i t * s.x i d t := by
  rw [patternCost_def, PMIORPSSchedule.dailyPattern_day, PMIORPSSchedule.dailyPattern_y]
  exact congrArg (P.orOpenCost * (s.y d : ℝ) + ·)
    (sum_restrictX_slots (fun i t ↦ s.x i d t) P.allSurgeries Finset.Subset.rfl d P.surgeryCost)

/-! ### Column-generation master problem and `PMIORPS` correspondence -/

/-- Objective function of the column-generation master problem `M-CG` over pattern pool `J`. -/
def mcgObjective (P : IORPSProblem ι σ δ ρ) (J : Finset (DailyPattern P))
    (x : DailyPattern P → ℝ) (z : ι → ℝ) : ℝ :=
  (∑ j ∈ J, patternCost P j * x j) + (∑ i ∈ P.elective, P.postponeCost * z i)
lemma mcgObjective_def (P : IORPSProblem ι σ δ ρ) (J : Finset (DailyPattern P))
    (x : DailyPattern P → ℝ) (z : ι → ℝ) : mcgObjective P J x z =
      (∑ j ∈ J, patternCost P j * x j) + (∑ i ∈ P.elective, P.postponeCost * z i) := rfl

/-- Integer feasibility predicate for the column-generation master problem `M-CG` over `J`. -/
structure IsMCGFeasible (P : IORPSProblem ι σ δ ρ) (J : Finset (DailyPattern P))
    (x : DailyPattern P → ℝ) (z : ι → ℝ) : Prop where
  /-- Column selection indicators `x_j` are binary across `J`. -/
  binX : ∀ j ∈ J, IsBinary (x j)
  /-- Elective postponement indicators `z_i` are binary. -/
  binZ : ∀ i ∈ P.elective, IsBinary (z i)
  /-- Every mandatory surgery is covered by at least one selected column. -/
  mandatoryCover : ∀ i ∈ P.mandatory, 1 ≤ ∑ j ∈ J with PatternCovers P j i, x j
  /-- Every elective surgery is either covered by a selected column or postponed. -/
  electiveCover : ∀ i ∈ P.elective, 1 ≤ (∑ j ∈ J with PatternCovers P j i, x j) + z i
  /-- At most one daily schedule pattern is selected on each day `d ∈ P.days`. -/
  daySelect : ∀ d ∈ P.days, (∑ j ∈ J with j.day = d, x j) ≤ 1

/-- Linear programming relaxation feasibility predicate for `M-CG` over column pool `J`. -/
structure IsMCGLPFeasible (P : IORPSProblem ι σ δ ρ) (J : Finset (DailyPattern P))
    (x : DailyPattern P → ℝ) (z : ι → ℝ) : Prop where
  /-- Relaxed column selection weights `x_j` are nonnegative. -/
  nonnegX : ∀ j ∈ J, 0 ≤ x j
  /-- Relaxed column selection weights `x_j` do not exceed `1`. -/
  leOneX : ∀ j ∈ J, x j ≤ 1
  /-- Relaxed elective postponement weights `z_i` are nonnegative. -/
  nonnegZ : ∀ i ∈ P.elective, 0 ≤ z i
  /-- Relaxed elective postponement weights `z_i` do not exceed `1`. -/
  leOneZ : ∀ i ∈ P.elective, z i ≤ 1
  /-- Fractional coverage of each mandatory surgery is at least `1`. -/
  mandatoryCover : ∀ i ∈ P.mandatory, 1 ≤ ∑ j ∈ J with PatternCovers P j i, x j
  /-- Fractional coverage plus postponement of each elective surgery is at least `1`. -/
  electiveCover : ∀ i ∈ P.elective, 1 ≤ (∑ j ∈ J with PatternCovers P j i, x j) + z i
  /-- Total fractional weight of patterns selected on day `d` does not exceed `1`. -/
  daySelect : ∀ d ∈ P.days, (∑ j ∈ J with j.day = d, x j) ≤ 1

/-- Every integer-feasible `M-CG` solution is feasible for the LP relaxation of `M-CG`. -/
theorem IsMCGFeasible.isMCGLPFeasible {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} {x : DailyPattern P → ℝ} {z : ι → ℝ}
    (h : IsMCGFeasible P J x z) : IsMCGLPFeasible P J x z :=
  ⟨fun j hj ↦ (h.binX j hj).nonneg, fun j hj ↦ (h.binX j hj).le_one,
    fun i hi ↦ (h.binZ i hi).nonneg, fun i hi ↦ (h.binZ i hi).le_one,
    h.mandatoryCover, h.electiveCover, h.daySelect⟩

/-- Bundled feasible integer solution to `M-CG` over column pool `J`. -/
structure MCGSchedule (P : IORPSProblem ι σ δ ρ) (J : Finset (DailyPattern P)) where
  /-- Column selection indicator vector `x_j`. -/
  x : DailyPattern P → ℝ
  /-- Elective surgery postponement indicator vector `z_i`. -/
  z : ι → ℝ
  /-- Proof that `(x, z)` satisfies the integer `M-CG` constraints on `J`. -/
  feasible : IsMCGFeasible P J x z

/-- Objective value of a bundled `MCGSchedule`. -/
def MCGSchedule.objective {P : IORPSProblem ι σ δ ρ} {J : Finset (DailyPattern P)}
    (s : MCGSchedule P J) : ℝ := mcgObjective P J s.x s.z
lemma MCGSchedule.objective_def {P : IORPSProblem ι σ δ ρ} {J : Finset (DailyPattern P)}
    (s : MCGSchedule P J) : s.objective = mcgObjective P J s.x s.z := rfl

/-- Zero-extension of a column vector `x` from a restricted pool `J₀` to all patterns. -/
noncomputable def extendByZero {P : IORPSProblem ι σ δ ρ} (J₀ : Finset (DailyPattern P))
    (x : DailyPattern P → ℝ) (j : DailyPattern P) : ℝ := if j ∈ J₀ then x j else 0
@[simp, grind =] lemma extendByZero_apply {P : IORPSProblem ι σ δ ρ}
    (J₀ : Finset (DailyPattern P)) (x : DailyPattern P → ℝ) (j : DailyPattern P) :
    extendByZero J₀ x j = if j ∈ J₀ then x j else 0 := rfl
private lemma sum_filter_extendByZero {P : IORPSProblem ι σ δ ρ}
    {J₀ J : Finset (DailyPattern P)} (hsub : J₀ ⊆ J) (x : DailyPattern P → ℝ)
    (q : DailyPattern P → Prop) [DecidablePred q] :
    (∑ j ∈ J with q j, extendByZero J₀ x j) = ∑ j ∈ J₀ with q j, x j := by
  classical simp_rw [Finset.sum_filter, extendByZero_apply]
  rw [← Finset.sum_subset hsub fun j _ hj₀ ↦ by simp [hj₀]]
  exact Finset.sum_congr rfl fun j hj₀ ↦ by simp [hj₀]

/-- Extending an LP-feasible `M-CG` solution by zero outside `J₀` preserves LP feasibility. -/
theorem IsMCGLPFeasible.extendByZero {P : IORPSProblem ι σ δ ρ}
    {J₀ J : Finset (DailyPattern P)} (hsub : J₀ ⊆ J)
    {x : DailyPattern P → ℝ} {z : ι → ℝ} (hx : IsMCGLPFeasible P J₀ x z) :
    IsMCGLPFeasible P J (Papers.arxiv_2604_22977.extendByZero J₀ x) z where
  nonnegX j _ := by rw [extendByZero_apply]; split_ifs with hj₀; exacts [hx.nonnegX j hj₀, le_rfl]
  leOneX j _ := by
    rw [extendByZero_apply]; split_ifs with hj₀; exacts [hx.leOneX j hj₀, zero_le_one]
  nonnegZ := hx.nonnegZ; leOneZ := hx.leOneZ
  mandatoryCover i hi :=
    (sum_filter_extendByZero hsub x (fun j ↦ PatternCovers P j i)).symm ▸ hx.mandatoryCover i hi
  electiveCover i hi :=
    (sum_filter_extendByZero hsub x (fun j ↦ PatternCovers P j i)).symm ▸ hx.electiveCover i hi
  daySelect d hd := (sum_filter_extendByZero hsub x (fun j ↦ j.day = d)).symm ▸ hx.daySelect d hd

/-- Zero-extension onto a superset pool `J ⊇ J₀` preserves the `M-CG` objective value. -/
@[simp] theorem mcgObjective_extendByZero {P : IORPSProblem ι σ δ ρ}
    {J₀ J : Finset (DailyPattern P)} (hsub : J₀ ⊆ J) (x : DailyPattern P → ℝ) (z : ι → ℝ) :
    mcgObjective P J (extendByZero J₀ x) z = mcgObjective P J₀ x z := by
  classical rw [mcgObjective_def, mcgObjective_def]; congr 1
  rw [← Finset.sum_subset hsub fun j _ hj₀ ↦ by simp [hj₀]]
  exact Finset.sum_congr rfl fun j hj₀ ↦ by simp [hj₀]

/-- Extending a bundled `MCGSchedule` from `J₀` onto any superset pool `J ⊇ J₀`. -/
noncomputable def MCGSchedule.extendPool {P : IORPSProblem ι σ δ ρ}
    {J₀ J : Finset (DailyPattern P)} (hsub : J₀ ⊆ J) (s : MCGSchedule P J₀) : MCGSchedule P J where
  x := extendByZero J₀ s.x; z := s.z
  feasible := by
    have hlp := s.feasible.isMCGLPFeasible.extendByZero hsub
    refine ⟨fun j _ ↦ ?_, s.feasible.binZ, hlp.mandatoryCover, hlp.electiveCover, hlp.daySelect⟩
    rw [extendByZero_apply]
    split_ifs with hj₀ <;> [exact s.feasible.binX j hj₀; exact Optimization.isBinary_zero]

private lemma exists_day_of_sum_eq_one {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {i : ι} (hi : i ∈ P.allSurgeries)
    (hsum : (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, s.x i d t) = 1) :
    ∃ d ∈ P.days, ∃ hd : d ∈ P.days, PatternCovers P (s.dailyPattern d hd) i := by
  by_contra hnone; push Not at hnone
  linarith [show (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, s.x i d t) = 0 from
    Finset.sum_eq_zero fun d hd ↦ by
      rw [Finset.mem_filter] at hd; have hncov := hnone d hd.1 hd.1
      rw [patternCovers_dailyPattern] at hncov; push Not at hncov
      exact Finset.sum_eq_zero fun t ht ↦
        (s.feasible.toInt.binX i hi d hd.1 hd.2 t ht).eq_zero_of_ne_one (hncov hi hd.2 t ht)]

/-- Embedding a feasible `PMIORPSSchedule` into `M-CG` over its induced daily pattern pool. -/
noncomputable def PMIORPSSchedule.toMCGSchedule {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) :
    MCGSchedule P (P.days.attach.image (fun d ↦ s.dailyPattern d.1 d.2)) where
  x _ := 1; z := s.z
  feasible := by
    classical
    let J := P.days.attach.image (fun d ↦ s.dailyPattern d.1 d.2)
    refine ⟨fun _ _ ↦ Optimization.isBinary_one, s.feasible.toInt.binZ, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨d, _, hd, hcov⟩ := exists_day_of_sum_eq_one s
        (P.mem_allSurgeries.mpr (Or.inl hi)) (s.feasible.toInt.mandatoryAssign i hi)
      exact Finset.single_le_sum (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩, hcov⟩)
    · intro i hi; rcases s.feasible.toInt.binZ i hi with hz0 | hz1
      · obtain ⟨d, _, hd, hcov⟩ := exists_day_of_sum_eq_one s
          (P.mem_allSurgeries.mpr (Or.inr hi)) (by linarith [s.feasible.toInt.electiveAssign i hi])
        rw [hz0, add_zero]
        exact Finset.single_le_sum (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩, hcov⟩)
      · rw [hz1]; linarith [show (0 : ℝ) ≤ ∑ j ∈ J with PatternCovers P j i, 1 from
          Finset.sum_nonneg fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)]
    · intro d hd
      have hsub : J.filter (fun j ↦ j.day = d) ⊆ {s.dailyPattern d hd} := fun j hj ↦ by
        rcases (Finset.mem_image.mp (Finset.mem_filter.mp hj).1) with ⟨⟨d', hd'⟩, _, rfl⟩
        have hday : d' = d := (Finset.mem_filter.mp hj).2
        subst hday; exact Finset.mem_singleton_self _
      simpa using Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)

@[simp, grind =] lemma PMIORPSSchedule.toMCGSchedule_x {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) (p : DailyPattern P) : s.toMCGSchedule.x p = 1 := rfl
@[simp, grind =] lemma PMIORPSSchedule.toMCGSchedule_z {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) : s.toMCGSchedule.z = s.z := rfl

/-- The embedding `PMIORPSSchedule.toMCGSchedule` preserves the exact objective value. -/
@[simp] theorem mcgObjective_toMCGSchedule {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) :
    s.toMCGSchedule.objective = s.objective := by
  classical rw [MCGSchedule.objective_def, PMIORPSSchedule.objective_def, mcgObjective_def,
    pmiorpsObjective_def]
  have hinj : Function.Injective (fun d : {d : δ // d ∈ P.days} ↦ s.dailyPattern d.1 d.2) :=
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg DailyPattern.day h)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  simp only [PMIORPSSchedule.toMCGSchedule_x, mul_one, patternCost_dailyPattern,
    PMIORPSSchedule.toMCGSchedule_z]
  rw [Finset.sum_attach P.days (fun d ↦ P.orOpenCost * (s.y d : ℝ) +
    ∑ i ∈ P.allSurgeries with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, P.surgeryCost i t * s.x i d t),
    Finset.sum_add_distrib, sum_days_filter_dueDate]; ring

private lemma unique_selected_pattern_on_day {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} (s : MCGSchedule P J) {j₁ j₂ : DailyPattern P}
    (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J) (hday : j₁.day = j₂.day)
    (hx₁ : s.x j₁ = 1) (hx₂ : s.x j₂ = 1) : j₁ = j₂ := by
  by_contra hne
  have hsub : ({j₁, j₂} : Finset (DailyPattern P)) ⊆ J.filter (fun j ↦ j.day = j₁.day) := by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Finset.mem_filter.mpr ⟨hj₁, rfl⟩
    · rw [Finset.mem_singleton.mp hj']; exact Finset.mem_filter.mpr ⟨hj₂, hday.symm⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j hj _ ↦ (s.feasible.binX j (Finset.mem_filter.mp hj).1).nonneg)
  rw [Finset.sum_pair hne, hx₁, hx₂] at hsum; linarith [s.feasible.daySelect j₁.day j₁.day_mem]

/-- Set of planning horizon days on which at least one selected pattern in `J` covers `i`. -/
noncomputable def coveredDays {P : IORPSProblem ι σ δ ρ}
    (J : Finset (DailyPattern P)) (x : DailyPattern P → ℝ) (i : ι) : Finset δ :=
  @Finset.filter δ (fun d ↦ ∃ j ∈ J, j.day = d ∧ x j = 1 ∧ PatternCovers P j i)
    (Classical.decPred _) P.days
@[simp] lemma mem_coveredDays {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} {x : DailyPattern P → ℝ} {i : ι} {d : δ} :
    d ∈ coveredDays J x i ↔ d ∈ P.days ∧ ∃ j ∈ J, j.day = d ∧ x j = 1 ∧ PatternCovers P j i :=
  @Finset.mem_filter δ (fun d ↦ ∃ j ∈ J, j.day = d ∧ x j = 1 ∧ PatternCovers P j i)
    (Classical.decPred _) P.days d
private lemma nonempty_coveredDays_of_one_le {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} (s : MCGSchedule P J) {i : ι}
    (hle : 1 ≤ ∑ j ∈ J with PatternCovers P j i, s.x j) : (coveredDays J s.x i).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  linarith [show (∑ j ∈ J with PatternCovers P j i, s.x j) = 0 from Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    refine (s.feasible.binX j hj.1).eq_zero_of_ne_one fun hx1 ↦ ?_
    have hd := mem_coveredDays.mpr ⟨j.day_mem, j, hj.1, rfl, hx1, hj.2⟩
    rw [hemp] at hd; exact Finset.notMem_empty _ hd]

/-- Surgery start indicator `x_{idt}` extracted from an integer `M-CG` solution. -/
noncomputable def mcgScheduleX {P : IORPSProblem ι σ δ ρ}
    (J : Finset (DailyPattern P)) (x : DailyPattern P → ℝ) (i : ι) (d : δ) (t : ℕ) : ℝ :=
  if hcov : (coveredDays J x i).Nonempty then
    if d = (coveredDays J x i).min' hcov ∧
        i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ t ∈ P.startSlots i then
      ∑ j ∈ J with j.day = d, selVal (x j) (j.x i t) 0 else 0 else 0
/-- Opened operating-room count `y_d` extracted from an integer `M-CG` solution. -/
noncomputable def mcgScheduleY {P : IORPSProblem ι σ δ ρ}
    (J : Finset (DailyPattern P)) (x : DailyPattern P → ℝ) (d : δ) : ℤ :=
  ∑ j ∈ J with j.day = d, selVal (x j) j.y 0
/-- Postponement indicator `z_i` extracted from an integer `M-CG` solution. -/
noncomputable def mcgScheduleZ {P : IORPSProblem ι σ δ ρ}
    (J : Finset (DailyPattern P)) (x : DailyPattern P → ℝ) (i : ι) : ℝ :=
  if (coveredDays J x i).Nonempty then 0 else 1

private lemma sum_selVal_selected_day {P : IORPSProblem ι σ δ ρ} {α : Type*} [AddCommMonoid α]
    {J : Finset (DailyPattern P)} (s : MCGSchedule P J) {d : δ} {j₀ : DailyPattern P}
    (hj₀ : j₀ ∈ J) (hday : j₀.day = d) (hx : s.x j₀ = 1) (f : DailyPattern P → α) :
    (∑ j ∈ J with j.day = d, selVal (s.x j) (f j) 0) = f j₀ := by
  subst hday
  refine (Finset.sum_eq_single_of_mem j₀
    ((Finset.mem_filter (p := fun j ↦ j.day = j₀.day)).mpr ⟨hj₀, rfl⟩)
    (f := fun j ↦ selVal (s.x j) (f j) 0) fun j hj hne ↦
    selVal_ne_one (fun hx1 ↦ hne (unique_selected_pattern_on_day s (Finset.mem_filter.mp hj).1
      hj₀ (Finset.mem_filter.mp hj).2 hx1 hx)) _ _).trans (by rw [hx, selVal_one])
private lemma sum_selVal_none {P : IORPSProblem ι σ δ ρ} {α : Type*} [AddCommMonoid α]
    {J : Finset (DailyPattern P)} (x : DailyPattern P → ℝ) (d : δ)
    (hnone : ¬ ∃ j ∈ J, j.day = d ∧ x j = 1) (f : DailyPattern P → α) :
    (∑ j ∈ J with j.day = d, selVal (x j) (f j) 0) = 0 :=
  Finset.sum_eq_zero fun j hj ↦ selVal_ne_one
    (fun hx1 ↦ hnone ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, hx1⟩) _ _
private lemma mcgScheduleX_bounds {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} (s : MCGSchedule P J) {j₀ : DailyPattern P}
    (hj₀ : j₀ ∈ J) (hx : s.x j₀ = 1) {i : ι} (hi : i ∈ P.allSurgeries)
    (hdd : j₀.day ≤ P.dueDate i) {t : ℕ} (ht : t ∈ P.startSlots i) :
    mcgScheduleX J s.x i j₀.day t ≤ j₀.x i t ∧ IsBinary (mcgScheduleX J s.x i j₀.day t) := by
  have hj₀_bin : IsBinary (j₀.x i t) := j₀.binX i hi hdd t ht
  rw [mcgScheduleX]; split_ifs
  · rw [sum_selVal_selected_day s hj₀ rfl hx (fun j ↦ j.x i t)]; exact ⟨le_rfl, hj₀_bin⟩
  · exact ⟨hj₀_bin.nonneg, Optimization.isBinary_zero⟩
  · exact ⟨hj₀_bin.nonneg, Optimization.isBinary_zero⟩
private lemma mcgScheduleX_none {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} (x : DailyPattern P → ℝ) (i : ι) (d : δ) (t : ℕ)
    (hnone : ¬ ∃ j ∈ J, j.day = d ∧ x j = 1) : mcgScheduleX J x i d t = 0 := by
  rw [mcgScheduleX]; split_ifs <;> [exact sum_selVal_none x d hnone (fun j ↦ j.x i t); rfl; rfl]
private lemma sum_weighted_mcgScheduleX_le {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} (s : MCGSchedule P J) {j₀ : DailyPattern P}
    (hj₀ : j₀ ∈ J) (hx : s.x j₀ = 1) (S : Finset ι) (hS : S ⊆ P.allSurgeries)
    (w : ι → ℕ → ℝ) (hw : ∀ i ∈ S, ∀ t ∈ P.startSlots i, 0 ≤ w i t) :
    (∑ i ∈ S with j₀.day ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, w i t * mcgScheduleX J s.x i j₀.day t) ≤
    ∑ i ∈ S with j₀.day ≤ P.dueDate i, ∑ t ∈ P.startSlots i, w i t * j₀.x i t :=
  Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
    (mcgScheduleX_bounds s hj₀ hx (hS (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2 ht).1
    (hw i (Finset.mem_filter.mp hi).1 t ht)
private lemma day_selected_or_zero {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} (s : MCGSchedule P J) (d : δ) :
    (∃ j₀ ∈ J, j₀.day = d ∧ s.x j₀ = 1 ∧ mcgScheduleY J s.x d = j₀.y) ∨
      ((∀ i t, mcgScheduleX J s.x i d t = 0) ∧ mcgScheduleY J s.x d = 0 ∧
        ¬ ∃ j ∈ J, j.day = d ∧ s.x j = 1) := by
  by_cases hex : ∃ j₀ ∈ J, j₀.day = d ∧ s.x j₀ = 1
  · obtain ⟨j₀, hj₀, hday, hx⟩ := hex
    exact Or.inl ⟨j₀, hj₀, hday, hx, sum_selVal_selected_day s hj₀ hday hx DailyPattern.y⟩
  · exact Or.inr ⟨fun i t ↦ mcgScheduleX_none s.x i d t hex,
      sum_selVal_none s.x d hex DailyPattern.y, hex⟩

/-- Extracting a feasible `PMIORPSSchedule` from an integer `MCGSchedule` by retaining each covered
surgery on its earliest covered day in `P.days`. -/
noncomputable def MCGSchedule.toPMIORPSSchedule {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} (s : MCGSchedule P J) : PMIORPSSchedule P where
  x := mcgScheduleX J s.x; y := mcgScheduleY J s.x; z := mcgScheduleZ J s.x
  feasible := by
    have hassign : ∀ i : ι, ∀ hcov : (coveredDays J s.x i).Nonempty,
        (∑ d ∈ P.days with d ≤ P.dueDate i,
          ∑ t ∈ P.startSlots i, mcgScheduleX J s.x i d t) = 1 := fun i hcov ↦ by
      set d₀ := (coveredDays J s.x i).min' hcov
      obtain ⟨hd₀_days, j₀, hj₀, hday₀, hx₀, hcov₀⟩ :=
        mem_coveredDays.mp ((coveredDays J s.x i).min'_mem hcov)
      have hdd₀ : d₀ ≤ P.dueDate i := by dsimp only [d₀]; rw [← hday₀]; exact hcov₀.day_le_dueDate
      refine (Finset.sum_eq_single_of_mem d₀ (Finset.mem_filter.mpr ⟨hd₀_days, hdd₀⟩)
        fun d _ hne ↦ Finset.sum_eq_zero fun t _ ↦ by
          rw [mcgScheduleX]; split_ifs with hcond <;> [exact absurd hcond.1 hne; rfl]).trans ?_
      refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans hcov₀.sum_startSlots_eq_one
      rw [mcgScheduleX]; split_ifs with hcond
      · exact sum_selVal_selected_day s hj₀ hday₀ hx₀ (fun j ↦ j.x i t)
      · exact absurd ⟨rfl, hcov₀.mem_allSurgeries, hdd₀, ht⟩ hcond
    have hact : ∀ {j₀ : DailyPattern P}, j₀ ∈ J → s.x j₀ = 1 → ∀ S ⊆ P.allSurgeries, ∀ t,
        (∑ i ∈ S with j₀.day ≤ P.dueDate i, ∑ t' ∈ P.startSlots i with
          IsActiveSlot (P.duration i) t t', mcgScheduleX J s.x i j₀.day t') ≤
        ∑ i ∈ S with j₀.day ≤ P.dueDate i,
          ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', j₀.x i t' :=
      fun hj₀ hx _ hS _ ↦ Finset.sum_le_sum fun _ hi ↦ Finset.sum_le_sum fun _ ht' ↦
        (mcgScheduleX_bounds s hj₀ hx (hS (Finset.mem_filter.mp hi).1)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp ht').1).1
    refine ⟨⟨?_, fun i _ ↦ by
        rw [mcgScheduleZ]; split_ifs <;> [exact Optimization.isBinary_zero;
          exact Optimization.isBinary_one],
      fun i hi ↦ hassign i (nonempty_coveredDays_of_one_le s (s.feasible.mandatoryCover i hi)),
      ?_, ?_, ?_, ?_, ?_⟩, fun d _ ↦ Finset.sum_nonneg fun j _ ↦ by
        rw [selVal]; split_ifs <;> [exact j.nonnegY; exact le_rfl]⟩
    · intro i hi d _ hdd t ht; rcases day_selected_or_zero s d with ⟨j₀, hj₀, rfl, hx, _⟩ | ⟨h0, _⟩
      · exact (mcgScheduleX_bounds s hj₀ hx hi hdd ht).2
      · rw [h0 i t]; exact Optimization.isBinary_zero
    · intro i _; rw [mcgScheduleZ]; by_cases hcov : (coveredDays J s.x i).Nonempty
      · simp only [hcov, ↓reduceIte]; rw [hassign i hcov, add_zero]
      · simp only [hcov, ↓reduceIte]
        rw [Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun t _ ↦ by
          rw [mcgScheduleX]; split_ifs; rfl, zero_add]
    · intro d _ t ht; rcases day_selected_or_zero s d with ⟨j₀, hj₀, rfl, hx, hy⟩ | ⟨h0, hy, _⟩
      · rw [hy]; exact (hact hj₀ hx P.allSurgeries Finset.Subset.rfl t).trans (j₀.orCapacity t ht)
      · simp [hy, h0]
    · intro l hl d _ t ht; rcases day_selected_or_zero s d with ⟨j₀, hj₀, rfl, hx, _⟩ | ⟨h0, _⟩
      · exact (hact hj₀ hx (P.surgeonSurgeries l) (P.surgeonSurgeries_subset l hl) t).trans
          (j₀.surgeonNoOverlap l hl t ht)
      · simp [h0]
    · intro l hl d _; rcases day_selected_or_zero s d with ⟨j₀, hj₀, rfl, hx, _⟩ | ⟨h0, _⟩
      · exact (sum_weighted_mcgScheduleX_le s hj₀ hx (P.surgeonSurgeries l)
          (P.surgeonSurgeries_subset l hl) (fun i _ ↦ (P.duration i : ℝ))
          (fun _ _ _ _ ↦ Nat.cast_nonneg _)).trans (j₀.surgeonAvailBound l hl)
      · simp [h0]
    · intro d _; rcases day_selected_or_zero s d with ⟨j₀, hj₀, rfl, _, hy⟩ | ⟨_, hy, _⟩
      · rw [hy]; exact j₀.orMaxBound
      · rw [hy]; exact Nat.cast_nonneg _

/-- Under nonnegative cost parameters, `MCGSchedule.toPMIORPSSchedule` does not increase cost. -/
theorem pmiorpsObjective_toPMIORPSSchedule_le {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} (s : MCGSchedule P J)
    (hPos : 0 ≤ P.postponeCost) (hOR : 0 ≤ P.orOpenCost) (hOvt : 0 ≤ P.overtimeRate) :
    s.toPMIORPSSchedule.objective ≤ s.objective := by
  rw [PMIORPSSchedule.objective_def, MCGSchedule.objective_def, pmiorpsObjective_def,
    mcgObjective_def]
  dsimp only [MCGSchedule.toPMIORPSSchedule]
  have hpos_le : (∑ i ∈ P.elective, P.postponeCost * mcgScheduleZ J s.x i) ≤
      ∑ i ∈ P.elective, P.postponeCost * s.z i := Finset.sum_le_sum fun i hi ↦ by
    rw [mcgScheduleZ]; by_cases hcov : (coveredDays J s.x i).Nonempty
    · simp only [hcov, ↓reduceIte, mul_zero]; exact mul_nonneg hPos (s.feasible.binZ i hi).nonneg
    · simp only [hcov, ↓reduceIte]
      have hsum : (∑ j ∈ J with PatternCovers P j i, s.x j) = 0 := Finset.sum_eq_zero fun j hj ↦
        (s.feasible.binX j (Finset.mem_filter.mp hj).1).eq_zero_of_ne_one fun hx1 ↦
          hcov ⟨j.day, mem_coveredDays.mpr
            ⟨j.day_mem, j, (Finset.mem_filter.mp hj).1, rfl, hx1, (Finset.mem_filter.mp hj).2⟩⟩
      rw [show s.z i = 1 by linarith [s.feasible.electiveCover i hi, (s.feasible.binZ i hi).le_one]]
  have hday_le : (∑ d ∈ P.days, P.orOpenCost * (mcgScheduleY J s.x d : ℝ)) +
      (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
        ∑ t ∈ P.startSlots i, P.surgeryCost i t * mcgScheduleX J s.x i d t) ≤
      ∑ j ∈ J, patternCost P j * s.x j := by
    rw [← sum_days_filter_dueDate, ← Finset.sum_add_distrib,
      ← Finset.sum_fiberwise_of_maps_to (s := J) (t := P.days) (g := DailyPattern.day)
        (fun j _ ↦ j.day_mem) (fun j ↦ patternCost P j * s.x j)]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rcases day_selected_or_zero s d with ⟨j₀, hj₀, rfl, hx, hy⟩ | ⟨hx0, hy0, _⟩
    · have hrhs : (∑ j ∈ J with j.day = j₀.day, patternCost P j * s.x j) = patternCost P j₀ :=
        (Finset.sum_eq_single_of_mem j₀
          ((Finset.mem_filter (p := fun j ↦ j.day = j₀.day)).mpr ⟨hj₀, rfl⟩)
          (f := fun j ↦ patternCost P j * s.x j) fun j hj hne ↦ by
            rw [(s.feasible.binX j (Finset.mem_filter.mp hj).1).eq_zero_of_ne_one fun hx1 ↦
              hne (unique_selected_pattern_on_day s (Finset.mem_filter.mp hj).1 hj₀
                (Finset.mem_filter.mp hj).2 hx1 hx), mul_zero]).trans (by rw [hx, mul_one])
      rw [hy, hrhs, patternCost_def]
      exact add_le_add le_rfl (sum_weighted_mcgScheduleX_le s hj₀ hx P.allSurgeries
        Finset.Subset.rfl P.surgeryCost fun i _ t _ ↦ by
          rw [IORPSProblem.surgeryCost_def]; exact mul_nonneg hOvt (Nat.cast_nonneg _))
    · simp only [hy0, Int.cast_zero, mul_zero, zero_add, hx0, Finset.sum_const_zero]
      refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_
        (s.feasible.binX j (Finset.mem_filter.mp hj).1).nonneg
      rw [patternCost_def]; exact add_nonneg (mul_nonneg hOR (by exact_mod_cast j.nonnegY))
        (Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun t ht ↦ by
          rw [IORPSProblem.surgeryCost_def]; exact mul_nonneg (mul_nonneg hOvt (Nat.cast_nonneg _))
            (j.binX i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 t ht).nonneg)
  linarith

/-! ### Full finite pattern pool and `M-CG` / `PMIORPS` optimal-value equivalence -/

/-- Single-day feasibility of an integer room count `y` and surgery-slot support `supp` on `d`. -/
def IsValidDaySupport (P : IORPSProblem ι σ δ ρ) (d : δ) (y : ℤ)
    (supp : Finset (ι × ℕ)) : Prop :=
  0 ≤ y ∧ y ≤ ((P.availRooms d).card : ℤ) ∧
  (∀ i ∈ P.allSurgeries, d ≤ P.dueDate i → (∑ t ∈ P.startSlots i, patternSupportInd supp i t) ≤ 1) ∧
  (∀ t ∈ P.allSlots, (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
    ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t',
      patternSupportInd supp i t') ≤ (y : ℝ)) ∧
  (∀ l ∈ P.surgeons, ∀ t ∈ P.allSlots, (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
    ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t',
      patternSupportInd supp i t') ≤ 1) ∧
  (∀ l ∈ P.surgeons, (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
    ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * patternSupportInd supp i t) ≤
      (P.surgeonAvail l d : ℝ))

/-- Normalized `DailyPattern P` built from a valid `(y, supp)` support on day `d`. -/
def DailyPattern.ofValidDaySupport {P : IORPSProblem ι σ δ ρ} (d : δ) (hd : d ∈ P.days)
    (y : ℤ) (supp : Finset (ι × ℕ)) (h : IsValidDaySupport P d y supp) : DailyPattern P :=
  DailyPattern.ofDaySlice P d hd (patternSupportInd supp) y
    (fun i _ _ t _ ↦ isBinary_patternSupportInd supp i t)
    h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 h.2.1

/-- Finite set of valid `(y, supp)` pairs on day `d`. -/
noncomputable def validDaySupports (P : IORPSProblem ι σ δ ρ) (d : δ) :
    Finset (ℤ × Finset (ι × ℕ)) :=
  @Finset.filter (ℤ × Finset (ι × ℕ)) (fun c ↦ IsValidDaySupport P d c.1 c.2)
    (Classical.decPred _) (((Finset.range ((P.availRooms d).card + 1)).image (fun n : ℕ ↦ (n : ℤ)))
      ×ˢ (P.allSurgeries ×ˢ P.allSlots).powerset)
lemma valid_of_mem_validDaySupports {P : IORPSProblem ι σ δ ρ} {d : δ}
    {c : ℤ × Finset (ι × ℕ)} (hc : c ∈ validDaySupports P d) : IsValidDaySupport P d c.1 c.2 :=
  (@Finset.mem_filter (ℤ × Finset (ι × ℕ)) (fun q ↦ IsValidDaySupport P d q.1 q.2)
    (Classical.decPred _) _ c).mp hc |>.2

/-- Finite full pool `J = ⋃_{d ∈ D} J_d` of all normalized valid daily schedule patterns for `P`. -/
noncomputable def allDailyPatterns (P : IORPSProblem ι σ δ ρ) : Finset (DailyPattern P) :=
  P.days.attach.biUnion fun d ↦ (validDaySupports P d.1).attach.image fun c ↦
    DailyPattern.ofValidDaySupport d.1 d.2 c.1.1 c.1.2 (valid_of_mem_validDaySupports c.2)

/-- Every canonical daily pattern extracted from a `PMIORPSSchedule` lies in `allDailyPatterns`. -/
theorem dailyPattern_mem_allDailyPatterns {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    {d : δ} (hd : d ∈ P.days) : s.dailyPattern d hd ∈ allDailyPatterns P := by
  classical
  let p := s.dailyPattern d hd
  let supp : Finset (ι × ℕ) := (P.allSurgeries ×ˢ P.allSlots).filter fun q ↦
    d ≤ P.dueDate q.1 ∧ q.2 ∈ P.startSlots q.1 ∧ s.x q.1 d q.2 = 1
  have hEq : ∀ i ∈ P.allSurgeries, d ≤ P.dueDate i → ∀ t ∈ P.startSlots i,
      patternSupportInd supp i t = s.x i d t := fun i hi hdd t ht ↦ by
    have hmem : (i, t) ∈ supp ↔ s.x i d t = 1 := by
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨⟨hi, P.startSlots_subset i hi ht⟩, hdd, ht, h⟩⟩
    rcases s.feasible.toInt.binX i hi d hd hdd t ht with h0 | h1
    · have hnot : (i, t) ∉ supp := by rw [hmem, h0]; norm_num
      simp [patternSupportInd, hnot, h0]
    · simp [patternSupportInd, hmem.mpr h1, h1]
  have hval : IsValidDaySupport P d (s.y d) supp :=
    ⟨s.feasible.nonnegY d hd, s.feasible.toInt.orMaxBound d hd,
      fun i hi hdd ↦ (Finset.sum_congr rfl fun t ht ↦ by
        rw [hEq i hi hdd t ht]; simp [p, hi, hdd, ht]).trans_le (p.singleStart i hi hdd),
      fun t ht ↦ (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun t' ht' ↦
        hEq i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
          t' (Finset.mem_filter.mp ht').1).trans_le (s.feasible.toInt.orCapacity d hd t ht),
      fun l hl t ht ↦ (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun t' ht' ↦
        hEq i (P.surgeonSurgeries_subset l hl (Finset.mem_filter.mp hi).1)
          (Finset.mem_filter.mp hi).2 t' (Finset.mem_filter.mp ht').1).trans_le
        (s.feasible.toInt.surgeonNoOverlap l hl d hd t ht),
      fun l hl ↦ (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun t ht ↦ by
        rw [hEq i (P.surgeonSurgeries_subset l hl (Finset.mem_filter.mp hi).1)
          (Finset.mem_filter.mp hi).2 t ht]).trans_le
        (s.feasible.toInt.surgeonAvailBound l hl d hd)⟩
  have hyMem : s.y d ∈ (Finset.range ((P.availRooms d).card + 1)).image (fun n : ℕ ↦ (n : ℤ)) := by
    have hy0 := s.feasible.nonnegY d hd; have hymax := s.feasible.toInt.orMaxBound d hd
    exact Finset.mem_image.mpr ⟨(s.y d).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hc_mem : (s.y d, supp) ∈ validDaySupports P d :=
    (@Finset.mem_filter (ℤ × Finset (ι × ℕ)) (fun c ↦ IsValidDaySupport P d c.1 c.2)
      (Classical.decPred _) _ (s.y d, supp)).mpr
      ⟨Finset.mem_product.mpr ⟨hyMem, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, hval⟩
  rw [allDailyPatterns, Finset.mem_biUnion]
  refine ⟨⟨d, hd⟩, Finset.mem_attach _ _, Finset.mem_image.mpr
    ⟨⟨(s.y d, supp), hc_mem⟩, Finset.mem_attach _ _, ?_⟩⟩
  ext i t <;> try rfl
  simp only [DailyPattern.ofValidDaySupport, DailyPattern.ofDaySlice,
    PMIORPSSchedule.dailyPattern_x]
  split_ifs with hcond <;> [exact hEq i hcond.1 hcond.2.1 t hcond.2.2; rfl]

private lemma inducedPool_subset_allDailyPatterns {P : IORPSProblem ι σ δ ρ}
    (s : PMIORPSSchedule P) :
    P.days.attach.image (fun d ↦ s.dailyPattern d.1 d.2) ⊆ allDailyPatterns P := fun _ hp ↦ by
  rcases Finset.mem_image.mp hp with ⟨d, _, rfl⟩; exact dailyPattern_mem_allDailyPatterns s d.2

/-- Integer `M-CG` over `allDailyPatterns P` is feasible if and only if `PMIORPS` is feasible. -/
theorem exists_mcg_allDailyPatterns_iff_exists_pmiorps (P : IORPSProblem ι σ δ ρ) :
    Nonempty (MCGSchedule P (allDailyPatterns P)) ↔ Nonempty (PMIORPSSchedule P) :=
  ⟨fun ⟨s⟩ ↦ ⟨s.toPMIORPSSchedule⟩,
    fun ⟨s⟩ ↦ ⟨s.toMCGSchedule.extendPool (inducedPool_subset_allDailyPatterns s)⟩⟩

private lemma pmiorpsObjective_nonneg {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P)
    (hPos : 0 ≤ P.postponeCost) (hOR : 0 ≤ P.orOpenCost) (hOvt : 0 ≤ P.overtimeRate) :
    0 ≤ s.objective := by
  rw [PMIORPSSchedule.objective_def, pmiorpsObjective_def]
  exact add_nonneg (add_nonneg
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg hPos (s.feasible.toInt.binZ i hi).nonneg)
    (Finset.sum_nonneg fun d hd ↦ mul_nonneg hOR (by exact_mod_cast s.feasible.nonnegY d hd)))
    (Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun d hd ↦ Finset.sum_nonneg fun t ht ↦ by
      rw [IORPSProblem.surgeryCost_def]
      exact mul_nonneg (mul_nonneg hOvt (Nat.cast_nonneg _))
        (s.feasible.toInt.binX i hi d (Finset.mem_filter.mp hd).1
          (Finset.mem_filter.mp hd).2 t ht).nonneg)

/-- Under nonnegative cost parameters, integer `M-CG` over `allDailyPatterns P` and `PMIORPS`
have identical infimal objective values. -/
theorem sInf_mcgObjective_allDailyPatterns_eq {P : IORPSProblem ι σ δ ρ}
    (hPos : 0 ≤ P.postponeCost) (hOR : 0 ≤ P.orOpenCost) (hOvt : 0 ≤ P.overtimeRate) :
    sInf { v : ℝ | ∃ s : MCGSchedule P (allDailyPatterns P), s.objective = v } =
      sInf { v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v } := by
  set Smcg : Set ℝ := { v : ℝ | ∃ s : MCGSchedule P (allDailyPatterns P), s.objective = v }
  set Spm : Set ℝ := { v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v }
  by_cases hne : Nonempty (PMIORPSSchedule P)
  · obtain ⟨s₀⟩ := hne; obtain ⟨m₀⟩ := (exists_mcg_allDailyPatterns_iff_exists_pmiorps P).mpr ⟨s₀⟩
    have hBddPm : BddBelow Spm :=
      ⟨0, by rintro _ ⟨s, rfl⟩; exact pmiorpsObjective_nonneg s hPos hOR hOvt⟩
    have hBddMcg : BddBelow Smcg := ⟨0, by
      rintro _ ⟨m, rfl⟩; exact (pmiorpsObjective_nonneg m.toPMIORPSSchedule hPos hOR hOvt).trans
        (pmiorpsObjective_toPMIORPSSchedule_le m hPos hOR hOvt)⟩
    refine le_antisymm (le_csInf ⟨s₀.objective, s₀, rfl⟩ ?_) (le_csInf ⟨m₀.objective, m₀, rfl⟩ ?_)
    · rintro _ ⟨s, rfl⟩
      let m := s.toMCGSchedule.extendPool (inducedPool_subset_allDailyPatterns s)
      refine csInf_le hBddMcg ⟨m, ?_⟩
      rw [MCGSchedule.objective_def]; dsimp only [m, MCGSchedule.extendPool]
      rw [mcgObjective_extendByZero (inducedPool_subset_allDailyPatterns s),
        ← MCGSchedule.objective_def, mcgObjective_toMCGSchedule]
    · rintro _ ⟨m, rfl⟩; exact (csInf_le hBddPm ⟨m.toPMIORPSSchedule, rfl⟩).trans
        (pmiorpsObjective_toPMIORPSSchedule_le m hPos hOR hOvt)
  · have hneMcg := mt (exists_mcg_allDailyPatterns_iff_exists_pmiorps P).mp hne
    have hEmpPm : Spm = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨s, _⟩ ↦ hne ⟨s⟩
    have hEmpMcg : Smcg = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨m, _⟩ ↦ hneMcg ⟨m⟩
    rw [hEmpMcg, hEmpPm]

end Models

end Papers.arxiv_2604_22977
