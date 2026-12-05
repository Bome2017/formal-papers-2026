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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated Operating Room Planning and Scheduling Formulations

This module formalizes the deterministic Integrated Operating Room Planning and Scheduling (IORPS)
problem and its two mixed-integer linear programming (MILP) formulations:

1. **Problem instance and overtime cost (`IORPSProblem`, `overtimeUnits`, `surgeryCost`)**:
   Mandatory surgeries `I₁`, elective surgeries `I₂` (`I = I₁ ∪ I₂`), surgeons `L` with eligible
   surgery sets `I'_l`, planning horizon days `D`, operating rooms `K` with daily available subsets
   `K_d ⊆ K`, normal-shift and overtime time slots `T = T₁ ∪ T₂`, surgery-specific feasible start
   slots `T_i ⊆ T`, positive durations `t_i`, due dates `d_i`, surgeon daily capacities `a_{ld}`,
   and postponement, OR-opening, and overtime cost parameters (`c^{Pos}`, `c^{OR}`, `c^{Ovt}`).
2. **Four-index formulation (`IsMIORPSFeasible`, `miorpsObjective`, `MIORPSSchedule`)**:
   Binary surgery-day-room-slot variables `x_{idkt}`, room-opening indicators `y_{dk}`, and
   elective postponement indicators `z_i`.
3. **Three-index reduced formulation (`IsPMIORPSFeasible`, `IsPMIORPSFeasibleInt`,
   `pmiorpsObjective`, `PMIORPSSchedule`)**:
   Binary surgery-day-slot variables `x_{idt}`, integer daily opened-OR counts `y_d`, and
   postponement indicators `z_i`, together with equivalence between integer and nonnegative `y_d`
   when `T` is nonempty and the forward objective-preserving projection from `MIORPSSchedule` to
   `PMIORPSSchedule`.

## Main declarations

- `Papers.arxiv_2604_22977.IORPSProblem`, `Papers.arxiv_2604_22977.overtimeUnits`,
  `Papers.arxiv_2604_22977.IORPSProblem.surgeryCost`, `Papers.arxiv_2604_22977.IsActiveSlot`
- `Papers.arxiv_2604_22977.IsMIORPSFeasible`, `Papers.arxiv_2604_22977.miorpsObjective`,
  `Papers.arxiv_2604_22977.MIORPSSchedule`
- `Papers.arxiv_2604_22977.IsPMIORPSFeasible`, `Papers.arxiv_2604_22977.IsPMIORPSFeasibleInt`,
  `Papers.arxiv_2604_22977.pmiorpsObjective`, `Papers.arxiv_2604_22977.PMIORPSSchedule`
- `Papers.arxiv_2604_22977.isPMIORPSFeasibleInt_iff_of_allSlots_nonempty`,
  `Papers.arxiv_2604_22977.MIORPSSchedule.toPMIORPSSchedule`,
  `Papers.arxiv_2604_22977.pmiorpsObjective_toPMIORPSSchedule`

## Source correspondence

- `main.tex` (`arXiv:2604.22977v1`):
  - Section 3 and Section 4 (`\label{Existing_mathematical_model}`,
    Table `\ref{tab_1}`, Eqs. `\ref{Eq_1}`–`\ref{Eq_7}`): `IORPSProblem`, `overtimeUnits`,
    `IORPSProblem.surgeryCost`, `IsMIORPSFeasible`, `miorpsObjective`, `MIORPSSchedule`.
  - Section 5 (`\label{Proposed_Model}`, Table `\ref{tab_2}`, Eqs. `\ref{Eq_27}`–`\ref{Eq_33}`):
    `IsPMIORPSFeasible`, `IsPMIORPSFeasibleInt`, `pmiorpsObjective`, `PMIORPSSchedule`, and the
    forward direction of Theorem `\ref{Tr_1}` (`MIORPSSchedule.toPMIORPSSchedule`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_22977

open Optimization (IsBinary)

/-! ### Problem parameters and overtime slot cost -/

/-- An instance of the deterministic Integrated Operating Room Planning and Scheduling (IORPS)
problem over surgery index type `ι`, surgeon index type `σ`, ordered day index type `δ`, and
operating room index type `ρ`. -/
@[ext]
structure IORPSProblem (ι σ δ ρ : Type*) [DecidableEq ι] [LinearOrder δ] where
  /-- Set of mandatory surgeries `I₁` that must be scheduled within the planning horizon. -/
  mandatory : Finset ι
  /-- Set of elective surgeries `I₂` that may be scheduled or postponed. -/
  elective : Finset ι
  /-- Mandatory and elective surgeries are disjoint. -/
  disjoint_mandatory_elective : Disjoint mandatory elective
  /-- Set of surgeons `L`. -/
  surgeons : Finset σ
  /-- Set of surgeries `I'_l` preassigned to surgeon `l`. -/
  surgeonSurgeries : σ → Finset ι
  /-- Every surgeon's assigned surgeries belong to `I₁ ∪ I₂`. -/
  surgeonSurgeries_subset : ∀ l ∈ surgeons, surgeonSurgeries l ⊆ mandatory ∪ elective
  /-- Set of days `D` in the planning horizon. -/
  days : Finset δ
  /-- Set of all operating rooms `K`. -/
  rooms : Finset ρ
  /-- Set of available operating rooms `K_d ⊆ K` on day `d`. -/
  availRooms : δ → Finset ρ
  /-- Daily available rooms are subsets of `K`. -/
  availRooms_subset : ∀ d ∈ days, availRooms d ⊆ rooms
  /-- Set of normal-shift time slots `T₁`. -/
  normalSlots : Finset ℕ
  /-- Set of overtime time slots `T₂`. -/
  overtimeSlots : Finset ℕ
  /-- Feasible start time slots `T_i ⊆ T₁ ∪ T₂` for surgery `i`. -/
  startSlots : ι → Finset ℕ
  /-- Every surgery's feasible start slots lie in `T₁ ∪ T₂`. -/
  startSlots_subset : ∀ i ∈ mandatory ∪ elective, startSlots i ⊆ normalSlots ∪ overtimeSlots
  /-- Time slots are 1-based positive integers. -/
  allSlots_pos : ∀ t ∈ normalSlots ∪ overtimeSlots, 0 < t
  /-- Duration `t_i` of surgery `i` in time slots. -/
  duration : ι → ℕ
  /-- Every surgery has strictly positive duration. -/
  duration_pos : ∀ i ∈ mandatory ∪ elective, 0 < duration i
  /-- Due date `d_i` of surgery `i`. -/
  dueDate : ι → δ
  /-- Daily available surgical time `a_{ld}` for surgeon `l` on day `d`. -/
  surgeonAvail : σ → δ → ℕ
  /-- Cost `c^{Pos}` of postponing an elective surgery. -/
  postponeCost : ℝ
  /-- Fixed cost `c^{OR}` of opening an operating room on a day. -/
  orOpenCost : ℝ
  /-- Per-slot overtime cost `c^{Ovt}`. -/
  overtimeRate : ℝ

section ProblemHelpers

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Total set of surgeries `I = I₁ ∪ I₂`. -/
def IORPSProblem.allSurgeries (P : IORPSProblem ι σ δ ρ) : Finset ι :=
  P.mandatory ∪ P.elective

lemma IORPSProblem.allSurgeries_def (P : IORPSProblem ι σ δ ρ) :
    P.allSurgeries = P.mandatory ∪ P.elective := rfl

@[simp, grind =]
lemma IORPSProblem.mem_allSurgeries {P : IORPSProblem ι σ δ ρ} {i : ι} :
    i ∈ P.allSurgeries ↔ i ∈ P.mandatory ∨ i ∈ P.elective :=
  Finset.mem_union

/-- Total set of daily time slots `T = T₁ ∪ T₂`. -/
def IORPSProblem.allSlots (P : IORPSProblem ι σ δ ρ) : Finset ℕ :=
  P.normalSlots ∪ P.overtimeSlots

lemma IORPSProblem.allSlots_def (P : IORPSProblem ι σ δ ρ) :
    P.allSlots = P.normalSlots ∪ P.overtimeSlots := rfl

@[simp, grind =]
lemma IORPSProblem.mem_allSlots {P : IORPSProblem ι σ δ ρ} {t : ℕ} :
    t ∈ P.allSlots ↔ t ∈ P.normalSlots ∨ t ∈ P.overtimeSlots :=
  Finset.mem_union

/-- Number of overtime units incurred by a surgery of duration `dur` starting at slot `t` when the
regular shift has `normalLen` slots. -/
def overtimeUnits (normalLen dur t : ℕ) : ℕ :=
  if t + dur < normalLen then 0
  else if normalLen ≤ t then dur
  else t + dur - normalLen

lemma overtimeUnits_def (normalLen dur t : ℕ) :
    overtimeUnits normalLen dur t =
      if t + dur < normalLen then 0
      else if normalLen ≤ t then dur
      else t + dur - normalLen := rfl

@[simp]
lemma overtimeUnits_of_lt {normalLen dur t : ℕ} (h : t + dur < normalLen) :
    overtimeUnits normalLen dur t = 0 := by
  simp [overtimeUnits_def, h]

@[simp]
lemma overtimeUnits_of_le {normalLen dur t : ℕ} (h : normalLen ≤ t) :
    overtimeUnits normalLen dur t = dur := by
  simp only [overtimeUnits_def]
  split_ifs <;> omega

lemma overtimeUnits_of_straddle {normalLen dur t : ℕ} (h1 : normalLen ≤ t + dur)
    (h2 : t < normalLen) :
    overtimeUnits normalLen dur t = t + dur - normalLen := by
  simp only [overtimeUnits_def]
  split_ifs <;> omega

/-- The overtime units incurred never exceed the surgery duration `dur`. -/
theorem overtimeUnits_le (normalLen dur t : ℕ) :
    overtimeUnits normalLen dur t ≤ dur := by
  rw [overtimeUnits_def]
  split_ifs <;> omega

/-- Overtime cost `c_{it}` of starting surgery `i` at the beginning of time slot `t`. -/
def IORPSProblem.surgeryCost (P : IORPSProblem ι σ δ ρ) (i : ι) (t : ℕ) : ℝ :=
  P.overtimeRate * (overtimeUnits P.normalSlots.card (P.duration i) t : ℝ)

lemma IORPSProblem.surgeryCost_def (P : IORPSProblem ι σ δ ρ) (i : ι) (t : ℕ) :
    P.surgeryCost i t =
      P.overtimeRate * (overtimeUnits P.normalSlots.card (P.duration i) t : ℝ) := rfl

/-- Predicate expressing that a surgery of duration `dur` starting at slot `t'` is ongoing during
time slot `t`, written in the MILP index form `max(t - dur, 0) < t' ≤ t`. -/
def IsActiveSlot (dur t t' : ℕ) : Prop :=
  max ((t : ℤ) - (dur : ℤ)) 0 < (t' : ℤ) ∧ (t' : ℤ) ≤ (t : ℤ)

lemma isActiveSlot_def (dur t t' : ℕ) :
    IsActiveSlot dur t t' = (max ((t : ℤ) - (dur : ℤ)) 0 < (t' : ℤ) ∧ (t' : ℤ) ≤ (t : ℤ)) := rfl

/-- Decidability of `IsActiveSlot`. -/
instance instDecidableIsActiveSlot (dur t t' : ℕ) : Decidable (IsActiveSlot dur t t') :=
  inferInstanceAs (Decidable (max ((t : ℤ) - (dur : ℤ)) 0 < (t' : ℤ) ∧ (t' : ℤ) ≤ (t : ℤ)))

/-- For positive start slot `t'` and positive duration `dur`, `IsActiveSlot dur t t'` holds iff `t`
lies in the discrete closed execution interval `[t', t' + dur - 1]`. -/
@[simp, grind =]
theorem isActiveSlot_iff_mem_Icc {dur t t' : ℕ} (ht' : 0 < t') (hdur : 0 < dur) :
    IsActiveSlot dur t t' ↔ t' ≤ t ∧ t ≤ t' + dur - 1 := by
  rw [isActiveSlot_def]
  omega

end ProblemHelpers

/-! ### Four-index MILP formulation (MIORPS) -/

section MIORPS

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Objective function of the four-index MIORPS model: aggregate postponement cost, OR opening
cost, and overtime cost. -/
def miorpsObjective (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ρ → ℕ → ℝ)
    (y : δ → ρ → ℝ) (z : ι → ℝ) : ℝ :=
  (∑ i ∈ P.elective, P.postponeCost * z i) +
    (∑ d ∈ P.days, ∑ k ∈ P.availRooms d, P.orOpenCost * y d k) +
    (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
      ∑ k ∈ P.availRooms d, ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d k t)

lemma miorpsObjective_def (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ρ → ℕ → ℝ)
    (y : δ → ρ → ℝ) (z : ι → ℝ) :
    miorpsObjective P x y z =
      (∑ i ∈ P.elective, P.postponeCost * z i) +
        (∑ d ∈ P.days, ∑ k ∈ P.availRooms d, P.orOpenCost * y d k) +
        (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
          ∑ k ∈ P.availRooms d, ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d k t) := rfl

/-- Feasibility predicate for the four-index MIORPS model. -/
structure IsMIORPSFeasible (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ρ → ℕ → ℝ)
    (y : δ → ρ → ℝ) (z : ι → ℝ) : Prop where
  /-- Surgery start indicators `x_{idkt}` are binary. -/
  binX : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
    ∀ k ∈ P.availRooms d, ∀ t ∈ P.startSlots i, IsBinary (x i d k t)
  /-- Operating room opening indicators `y_{dk}` are binary. -/
  binY : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d, IsBinary (y d k)
  /-- Elective postponement indicators `z_i` are binary. -/
  binZ : ∀ i ∈ P.elective, IsBinary (z i)
  /-- Every mandatory surgery is scheduled exactly once on or before its due date. -/
  mandatoryAssign : ∀ i ∈ P.mandatory,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d,
      ∑ t ∈ P.startSlots i, x i d k t) = 1
  /-- Every elective surgery is either scheduled once on or before its due date or postponed. -/
  electiveAssign : ∀ i ∈ P.elective,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d,
      ∑ t ∈ P.startSlots i, x i d k t) + z i = 1
  /-- Each operating room performs at most one surgery at any time slot. -/
  roomCapacity : ∀ d ∈ P.days, ∀ k ∈ P.availRooms d, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d k t') ≤ 1
  /-- Each surgeon performs at most one surgery at any time slot. -/
  surgeonNoOverlap : ∀ l ∈ P.surgeons, ∀ d ∈ P.days, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d k t') ≤ 1
  /-- Total surgical duration of surgeon `l` on day `d` respects daily availability `a_{ld}`. -/
  surgeonAvailBound : ∀ l ∈ P.surgeons, ∀ d ∈ P.days,
    (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d,
      ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * x i d k t) ≤ (P.surgeonAvail l d : ℝ)
  /-- A surgery can only be scheduled in an operating room that is opened on that day. -/
  roomOpened : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
    ∀ k ∈ P.availRooms d, ∀ t ∈ P.startSlots i, x i d k t ≤ y d k

/-- Bundled feasible solution to the four-index MIORPS model. -/
structure MIORPSSchedule (P : IORPSProblem ι σ δ ρ) where
  /-- Surgery start indicator `x_{idkt}`. -/
  x : ι → δ → ρ → ℕ → ℝ
  /-- Room opening indicator `y_{dk}`. -/
  y : δ → ρ → ℝ
  /-- Elective postponement indicator `z_i`. -/
  z : ι → ℝ
  /-- Feasibility certificate for MIORPS constraints. -/
  feasible : IsMIORPSFeasible P x y z

/-- Objective value of a bundled `MIORPSSchedule`. -/
def MIORPSSchedule.objective {P : IORPSProblem ι σ δ ρ} (s : MIORPSSchedule P) : ℝ :=
  miorpsObjective P s.x s.y s.z

lemma MIORPSSchedule.objective_def {P : IORPSProblem ι σ δ ρ} (s : MIORPSSchedule P) :
    s.objective = miorpsObjective P s.x s.y s.z := rfl

end MIORPS

/-! ### Three-index reduced MILP formulation (PMIORPS) -/

section PMIORPS

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Objective function of the three-index reduced PMIORPS model. -/
def pmiorpsObjective (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ)
    (y : δ → ℤ) (z : ι → ℝ) : ℝ :=
  (∑ i ∈ P.elective, P.postponeCost * z i) +
    (∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
    (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t)

lemma pmiorpsObjective_def (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ)
    (y : δ → ℤ) (z : ι → ℝ) :
    pmiorpsObjective P x y z =
      (∑ i ∈ P.elective, P.postponeCost * z i) +
        (∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
        (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
          ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t) := rfl

/-- Feasibility predicate for the three-index PMIORPS model with integer daily room count
`y_d ∈ ℤ`. -/
structure IsPMIORPSFeasibleInt (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ)
    (y : δ → ℤ) (z : ι → ℝ) : Prop where
  /-- Surgery start indicators `x_{idt}` are binary. -/
  binX : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
    ∀ t ∈ P.startSlots i, IsBinary (x i d t)
  /-- Elective postponement indicators `z_i` are binary. -/
  binZ : ∀ i ∈ P.elective, IsBinary (z i)
  /-- Every mandatory surgery is scheduled once on or before its due date. -/
  mandatoryAssign : ∀ i ∈ P.mandatory,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t) = 1
  /-- Every elective surgery is either scheduled once on or before its due date or postponed. -/
  electiveAssign : ∀ i ∈ P.elective,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t) + z i = 1
  /-- At every slot `t`, the number of ongoing surgeries on day `d` is at most `y_d`. -/
  orCapacity : ∀ d ∈ P.days, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t') ≤ (y d : ℝ)
  /-- Each surgeon performs at most one surgery at any time slot. -/
  surgeonNoOverlap : ∀ l ∈ P.surgeons, ∀ d ∈ P.days, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t') ≤ 1
  /-- Total surgical duration of surgeon `l` on day `d` respects daily availability `a_{ld}`. -/
  surgeonAvailBound : ∀ l ∈ P.surgeons, ∀ d ∈ P.days,
    (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * x i d t) ≤ (P.surgeonAvail l d : ℝ)
  /-- Number of opened operating rooms `y_d` is at most `|K_d|`. -/
  orMaxBound : ∀ d ∈ P.days, y d ≤ ((P.availRooms d).card : ℤ)

/-- Standard feasibility predicate for PMIORPS requiring nonnegative integer opened-OR counts
`0 ≤ y_d`. -/
structure IsPMIORPSFeasible (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ)
    (y : δ → ℤ) (z : ι → ℝ) : Prop where
  /-- Core PMIORPS constraints. -/
  toInt : IsPMIORPSFeasibleInt P x y z
  /-- Number of opened operating rooms on day `d` is nonnegative. -/
  nonnegY : ∀ d ∈ P.days, 0 ≤ y d

/-- Whenever the time-slot horizon `T` is nonempty, `IsPMIORPSFeasibleInt` automatically forces
`0 ≤ y_d` and hence coincides with `IsPMIORPSFeasible`. -/
theorem isPMIORPSFeasibleInt_iff_of_allSlots_nonempty {P : IORPSProblem ι σ δ ρ}
    (hT : P.allSlots.Nonempty) {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ} :
    IsPMIORPSFeasibleInt P x y z ↔ IsPMIORPSFeasible P x y z := by
  refine ⟨fun h ↦ ⟨h, fun d hd ↦ ?_⟩, fun h ↦ h.toInt⟩
  obtain ⟨t, ht⟩ := hT
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t' := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun t' _ ↦ ?_
    exact (h.binX i (Finset.mem_filter.mp hi).1 d hd (Finset.mem_filter.mp hi).2 t'
      (Finset.mem_filter.mp ‹_›).1).nonneg
  have hy_real : (0 : ℝ) ≤ (y d : ℝ) := hnonneg.trans (h.orCapacity d hd t ht)
  exact_mod_cast hy_real

/-- Bundled feasible solution to the three-index PMIORPS model. -/
structure PMIORPSSchedule (P : IORPSProblem ι σ δ ρ) where
  /-- Surgery start indicator `x_{idt}`. -/
  x : ι → δ → ℕ → ℝ
  /-- Number of opened operating rooms `y_d`. -/
  y : δ → ℤ
  /-- Elective postponement indicator `z_i`. -/
  z : ι → ℝ
  /-- Feasibility certificate for PMIORPS constraints. -/
  feasible : IsPMIORPSFeasible P x y z

/-- Objective value of a bundled `PMIORPSSchedule`. -/
def PMIORPSSchedule.objective {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) : ℝ :=
  pmiorpsObjective P s.x s.y s.z

lemma PMIORPSSchedule.objective_def {P : IORPSProblem ι σ δ ρ} (s : PMIORPSSchedule P) :
    s.objective = pmiorpsObjective P s.x s.y s.z := rfl

end PMIORPS

/-! ### Forward projection from MIORPS to PMIORPS -/

section ForwardProjection

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

private lemma sum_binary_eq_one_or_zero {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) (hle : ∑ a ∈ s, f a ≤ 1) :
    IsBinary (∑ a ∈ s, f a) := by
  classical
  have hnonneg : ∀ a ∈ s, 0 ≤ f a := fun a ha ↦ (hf a ha).nonneg
  by_cases hzero : ∀ a ∈ s, f a = 0
  · left; exact Finset.sum_eq_zero hzero
  · push Not at hzero
    obtain ⟨a₀, ha₀, hne⟩ := hzero
    have ha₀_one : f a₀ = 1 := (hf a₀ ha₀).resolve_left hne
    have hge : 1 ≤ ∑ a ∈ s, f a := by
      rw [← ha₀_one]
      exact Finset.single_le_sum hnonneg ha₀
    right; exact le_antisymm hle hge

private lemma sum_binary_rooms_le_one {P : IORPSProblem ι σ δ ρ} {x : ι → δ → ρ → ℕ → ℝ}
    {y : δ → ρ → ℝ} {z : ι → ℝ} (h : IsMIORPSFeasible P x y z)
    {i : ι} (hi : i ∈ P.allSurgeries) {d : δ} (hd : d ∈ P.days) (hdd : d ≤ P.dueDate i)
    {t : ℕ} (ht : t ∈ P.startSlots i) :
    (∑ k ∈ P.availRooms d, x i d k t) ≤ 1 := by
  have hinner : ∀ d' ∈ P.days.filter (· ≤ P.dueDate i),
      0 ≤ ∑ k ∈ P.availRooms d', ∑ t' ∈ P.startSlots i, x i d' k t' := by
    intro d' hd'
    rw [Finset.mem_filter] at hd'
    exact Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun t' ht' ↦
      (h.binX i hi d' hd'.1 hd'.2 k hk t' ht').nonneg
  have hd_mem : d ∈ P.days.filter (· ≤ P.dueDate i) := Finset.mem_filter.mpr ⟨hd, hdd⟩
  have hroom : ∑ k ∈ P.availRooms d, x i d k t ≤
      ∑ k ∈ P.availRooms d, ∑ t' ∈ P.startSlots i, x i d k t' := by
    refine Finset.sum_le_sum fun k hk ↦ Finset.single_le_sum
      (fun t' ht' ↦ (h.binX i hi d hd hdd k hk t' ht').nonneg) ht
  have hday : ∑ k ∈ P.availRooms d, ∑ t' ∈ P.startSlots i, x i d k t' ≤
      ∑ d' ∈ P.days with d' ≤ P.dueDate i, ∑ k ∈ P.availRooms d',
        ∑ t' ∈ P.startSlots i, x i d' k t' :=
    Finset.single_le_sum hinner hd_mem
  rcases P.mem_allSurgeries.mp hi with hi1 | hi2
  · exact (hroom.trans hday).trans_eq (h.mandatoryAssign i hi1)
  · have hz_nonneg : 0 ≤ z i := (h.binZ i hi2).nonneg
    linarith [hroom.trans hday, h.electiveAssign i hi2]

private lemma sum_isBinary_int_cast {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) :
    ((∑ a ∈ s, if f a = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) = ∑ a ∈ s, f a := by
  push_cast
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rcases hf a ha with h0 | h1
  · have hne : f a ≠ 1 := by linarith
    simp [h0]
  · simp [h1]

/-- Projecting a feasible 4-index MIORPS schedule `(x_{idkt}, y_{dk}, z_i)` onto
`x'_{idt} = ∑_{k ∈ K_d} x_{idkt}` and `y'_d = ∑_{k ∈ K_d} y_{dk}` yields a feasible 3-index
PMIORPS schedule with the same objective value. -/
noncomputable def MIORPSSchedule.toPMIORPSSchedule {P : IORPSProblem ι σ δ ρ}
    (s : MIORPSSchedule P) : PMIORPSSchedule P where
  x i d t := ∑ k ∈ P.availRooms d, s.x i d k t
  y d := ∑ k ∈ P.availRooms d, if s.y d k = 1 then (1 : ℤ) else 0
  z := s.z
  feasible := by
    classical
    have hy_eq : ∀ d ∈ P.days,
        ((∑ k ∈ P.availRooms d, if s.y d k = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) =
          ∑ k ∈ P.availRooms d, s.y d k :=
      fun d hd ↦ sum_isBinary_int_cast (P.availRooms d) (fun k hk ↦ s.feasible.binY d hd k hk)
    refine ⟨⟨?_, s.feasible.binZ, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi d hd hdd t ht
      exact sum_binary_eq_one_or_zero (P.availRooms d)
        (fun k hk ↦ s.feasible.binX i hi d hd hdd k hk t ht)
        (sum_binary_rooms_le_one s.feasible hi hd hdd ht)
    · intro i hi
      simpa only [Finset.sum_comm (s := P.availRooms _)] using s.feasible.mandatoryAssign i hi
    · intro i hi
      simpa only [Finset.sum_comm (s := P.availRooms _)] using s.feasible.electiveAssign i hi
    · intro d hd t ht
      rw [hy_eq d hd]
      have hswap : (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
          ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t',
            ∑ k ∈ P.availRooms d, s.x i d k t') =
          ∑ k ∈ P.availRooms d, ∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
            ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', s.x i d k t' := by
        simp_rw [Finset.sum_comm (s := P.availRooms d)]
      rw [hswap]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rcases s.feasible.binY d hd k hk with hy0 | hy1
      · rw [hy0]
        refine Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun t' ht' ↦ ?_
        rw [Finset.mem_filter] at hi ht'
        exact (s.feasible.roomOpened i hi.1 d hd hi.2 k hk t' ht'.1).trans_eq hy0
      · rw [hy1]
        exact s.feasible.roomCapacity d hd k hk t ht
    · intro l hl d hd t ht
      have hswap : (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
          ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t',
            ∑ k ∈ P.availRooms d, s.x i d k t') =
          ∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d,
            ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', s.x i d k t' := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      exact s.feasible.surgeonNoOverlap l hl d hd t ht
    · intro l hl d hd
      have hswap : (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
          ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * ∑ k ∈ P.availRooms d, s.x i d k t) =
          ∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i, ∑ k ∈ P.availRooms d,
            ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * s.x i d k t := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap]
      exact s.feasible.surgeonAvailBound l hl d hd
    · intro d hd
      calc (∑ k ∈ P.availRooms d, if s.y d k = 1 then (1 : ℤ) else 0 : ℤ)
        _ ≤ ∑ _k ∈ P.availRooms d, (1 : ℤ) :=
          Finset.sum_le_sum fun k _ ↦ by split_ifs <;> omega
        _ = ((P.availRooms d).card : ℤ) := by simp
    · intro d hd
      exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> omega

/-- The forward projection `MIORPSSchedule.toPMIORPSSchedule` preserves the exact objective
value. -/
@[simp]
theorem pmiorpsObjective_toPMIORPSSchedule {P : IORPSProblem ι σ δ ρ} (s : MIORPSSchedule P) :
    s.toPMIORPSSchedule.objective = s.objective := by
  rw [PMIORPSSchedule.objective_def, MIORPSSchedule.objective_def,
    pmiorpsObjective_def, miorpsObjective_def]
  have hy_sum : (∑ d ∈ P.days, P.orOpenCost * (s.toPMIORPSSchedule.y d : ℝ)) =
      ∑ d ∈ P.days, ∑ k ∈ P.availRooms d, P.orOpenCost * s.y d k := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hy_eq : (s.toPMIORPSSchedule.y d : ℝ) = ∑ k ∈ P.availRooms d, s.y d k :=
      sum_isBinary_int_cast (P.availRooms d) (fun k hk ↦ s.feasible.binY d hd k hk)
    rw [hy_eq, Finset.mul_sum]
  have hx_sum : (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, P.surgeryCost i t * s.toPMIORPSSchedule.x i d t) =
      ∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
        ∑ k ∈ P.availRooms d, ∑ t ∈ P.startSlots i, P.surgeryCost i t * s.x i d k t := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp [MIORPSSchedule.toPMIORPSSchedule]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hy_sum, hx_sum]
  rfl

end ForwardProjection

end Papers.arxiv_2604_22977
