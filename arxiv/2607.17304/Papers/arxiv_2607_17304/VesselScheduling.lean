module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. J. K. Timp, N. Yorke-Smith, A. R. M
   Wolfert, "Solving Highly Constrained Multi-Objective Decision Problems with the IMAP-IGS
   Preference-Guided Metaheuristic Framework", arXiv:2607.17304 (v1),
   https://arxiv.org/abs/2607.17304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17304.ConstraintViolation
public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HVASP Formulation and Host-Agnostic `IMAP-IGS` (`IMAP-BRKGA` and `IMAP-GA-II`)

Formalization of Section 3.4, Appendix A, and Sections 4.6--4.7 of `arXiv:2607.17304v1` under
standard Lean axioms: HVASP instances, schedules, objectives, all 13 feasibility constraints,
structural nonnegativity/acyclicity/path-endpoint theorems, a concrete non-degenerate feasible
schedule, and host-agnostic `IMAP-IGS` instantiated on `IMAP-BRKGA` and `IMAP-GA-II`.

## Main declarations
- `HvaspInstance`, `hvaspActivityRoles`, `IsWellFormedHvasp`, `HvaspSchedule`, `IsInHvaspDomain`,
  `roleStartLoc`, `roleEndLoc`, `sailingDuration`, `maxVesselSpeed`, `roleTransitionTime`,
  `transitionCost`, `hvaspTotalCost`, `hvaspMakespan`, `hvaspG1`--`hvaspG13`, `IsFeasibleHvasp`.
- `sailingDuration_nonneg`, `hvaspMakespan_nonneg`, `hvaspTotalCost_nonneg`, `not_activeArc_cycle`,
  `card_inDegreeZero_eq_one_of_pos`, `card_outDegreeZero_eq_one_of_pos`, `exampleFeasibleHvasp`.
- `imapIgsStep`, `imapIgsRun`, `imapIgsRun_xDag_mem`, `imapIgsStep_preserves_isSome`,
  `IsRandomKey`, `defaultRhoB`, `biasedCrossover`,
  `brkga_infeasible_mem_elite_imp_card_feasible_lt`, `brkga_elite_subset_feasible_of_le_card`,
  `imapTournamentSelect`.

## Source correspondence
- `sections/3_problem_formulation.tex:151-179`, `appendix/A_HVASP.tex:1-139`: HVASP model.
- `sections/4_methodology.tex:30-67, 133-222`, `sections/5_experimental_setup.tex:101-102`:
  Algorithm 1 (`imapIgsStep`, `imapIgsRun`), Algorithm 2 (`IMAP-BRKGA`), and `IMAP-GA-II`.

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_17304

open ProbabilityTheory Multiobjective Optimization

/-! ### Section 3.4 & Appendix A: Heterogeneous Vessel Allocation and Scheduling Problem (HVASP) -/

section HVASP

/-- Exogenous HVASP parameters $\mathbf{y} = (y_1, \dots, y_{15})$. -/
@[ext] structure HvaspInstance (V A R L : Type*) where
  /-- Activity type: `true` for towing ($A^{\mathrm{tow}}$), `false` for maintenance. -/
  isTow : A → Bool
  /-- Activity duration $y_1[a]$ in days. -/ duration : A → ℝ
  /-- Earliest start time $\underline{T}_a$. -/ winStart : A → ℝ
  /-- Latest start time $\overline{T}_a$. -/ winEnd : A → ℝ
  /-- Start location $y_3[a]$ for towing activity $a$. -/ towStartLoc : A → L
  /-- End location $y_4[a]$ for towing activity $a$. -/ towEndLoc : A → L
  /-- Feasible maintenance location set $y_5[a] \subseteq L$. -/ maintLocs : A → Set L
  /-- Optional predecessor activity $y_6[a] \in A \cup \{\emptyset\}$. -/ predecessor : A → Option A
  /-- Parent activity $y_7[r] \in A$ of role $r$. -/ parentAct : R → A
  /-- Eligible vessel domain $y_8[r] \subseteq V$ for role $r$. -/ vesselDomain : R → Set V
  /-- Sailing distance $y_{10}[\ell, \ell']$. -/ sailDist : L → L → ℝ
  /-- Daily mobilisation rate $y_{11}[v]$ of vessel $v$. -/ mobRate : V → ℝ
  /-- Fuel consumption rate $y_{12}[v](s)$ of vessel $v$ at speed $s$. -/ fuelRate : V → ℝ → ℝ
  /-- Finite set $y_{13}[v]$ of feasible positive speeds for vessel $v$. -/ speeds : V → Finset ℝ
  /-- Fuel price $y_{14}[v]$ for vessel $v$. -/ fuelPrice : V → ℝ
  /-- Standby cost discount factor $y_{15}[v] \in [0, 1]$. -/ standbyDiscount : V → ℝ

/-- Controllable HVASP schedule $\mathbf{x} = (x_1, \dots, x_6)$. -/
@[ext] structure HvaspSchedule (V A R L : Type*) where
  /-- Activity start time $x_1[a]$. -/ startTime : A → ℝ
  /-- Maintenance location choice $x_2[a]$ for activity $a$. -/ maintLoc : A → L
  /-- Assigned vessel $x_3[r]$ for role $r$. -/ vessel : R → V
  /-- Binary role-sequencing variable $x_4[r, r'] \in \{0, 1\}$. -/ seq : R → R → ℝ
  /-- Binary sequence-start indicator $x_5[r] \in \{0, 1\}$. -/ seqStart : R → ℝ
  /-- Average sailing speed $x_6[r, r']$ on sub-route $(r, r')$. -/ speed : R → R → ℝ

section ModelAndTheorems
variable {V A R L : Type*}

/-- Roles $y_9[a] = \{r \in R \mid y_7[r] = a\}$ belonging to activity `a`. -/
def hvaspActivityRoles (inst : HvaspInstance V A R L) (a : A) : Set R := {r | inst.parentAct r = a}
lemma hvaspActivityRoles_def (inst : HvaspInstance V A R L) (a : A) :
    hvaspActivityRoles inst a = {r | inst.parentAct r = a} := rfl
@[simp, grind =] lemma mem_hvaspActivityRoles_iff {inst : HvaspInstance V A R L} {a : A} {r : R} :
    r ∈ hvaspActivityRoles inst a ↔ inst.parentAct r = a := Iff.rfl

/-- Exogenous parameter-domain well-formedness $g_f^{(0)}(\mathbf{y})$. -/
def IsWellFormedHvasp (inst : HvaspInstance V A R L) : Prop :=
  (∀ a, 0 ≤ inst.duration a) ∧ (∀ a, 0 ≤ inst.winStart a ∧ inst.winStart a ≤ inst.winEnd a) ∧
    (∀ l l', 0 ≤ inst.sailDist l l') ∧ (∀ v, 0 ≤ inst.mobRate v) ∧
    (∀ v, (inst.speeds v).Nonempty) ∧ (∀ v, ∀ s ∈ inst.speeds v, 0 < s ∧ 0 ≤ inst.fuelRate v s) ∧
    (∀ v, 0 ≤ inst.fuelPrice v) ∧ (∀ v, inst.standbyDiscount v ∈ Set.Icc 0 1)
lemma isWellFormedHvasp_def (inst : HvaspInstance V A R L) : IsWellFormedHvasp inst =
    ((∀ a, 0 ≤ inst.duration a) ∧ (∀ a, 0 ≤ inst.winStart a ∧ inst.winStart a ≤ inst.winEnd a) ∧
      (∀ l l', 0 ≤ inst.sailDist l l') ∧ (∀ v, 0 ≤ inst.mobRate v) ∧
      (∀ v, (inst.speeds v).Nonempty) ∧ (∀ v, ∀ s ∈ inst.speeds v, 0 < s ∧ 0 ≤ inst.fuelRate v s) ∧
      (∀ v, 0 ≤ inst.fuelPrice v) ∧ (∀ v, inst.standbyDiscount v ∈ Set.Icc 0 1)) := rfl
@[simp, grind =] lemma isWellFormedHvasp_iff {inst : HvaspInstance V A R L} :
    IsWellFormedHvasp inst ↔ (∀ a, 0 ≤ inst.duration a) ∧
      (∀ a, 0 ≤ inst.winStart a ∧ inst.winStart a ≤ inst.winEnd a) ∧
      (∀ l l', 0 ≤ inst.sailDist l l') ∧ (∀ v, 0 ≤ inst.mobRate v) ∧
      (∀ v, (inst.speeds v).Nonempty) ∧ (∀ v, ∀ s ∈ inst.speeds v, 0 < s ∧ 0 ≤ inst.fuelRate v s) ∧
      (∀ v, 0 ≤ inst.fuelPrice v) ∧ (∀ v, inst.standbyDiscount v ∈ Set.Icc 0 1) := Iff.rfl

/-- Decision-vector domain constraints $g_f^{(0)}(\mathbf{x})$. -/
def IsInHvaspDomain (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) : Prop :=
  (∀ a, x.startTime a ∈ Set.Icc (inst.winStart a) (inst.winEnd a)) ∧
    (∀ a, inst.isTow a = false → x.maintLoc a ∈ inst.maintLocs a) ∧
    (∀ r, x.vessel r ∈ inst.vesselDomain r) ∧
    (∀ r r', IsBinary (x.seq r r')) ∧ (∀ r, IsBinary (x.seqStart r))
lemma isInHvaspDomain_def (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) :
    IsInHvaspDomain inst x = ((∀ a, x.startTime a ∈ Set.Icc (inst.winStart a) (inst.winEnd a)) ∧
      (∀ a, inst.isTow a = false → x.maintLoc a ∈ inst.maintLocs a) ∧
      (∀ r, x.vessel r ∈ inst.vesselDomain r) ∧
      (∀ r r', IsBinary (x.seq r r')) ∧ (∀ r, IsBinary (x.seqStart r))) := rfl
@[simp, grind =] lemma isInHvaspDomain_iff {inst : HvaspInstance V A R L}
    {x : HvaspSchedule V A R L} : IsInHvaspDomain inst x ↔
      (∀ a, x.startTime a ∈ Set.Icc (inst.winStart a) (inst.winEnd a)) ∧
      (∀ a, inst.isTow a = false → x.maintLoc a ∈ inst.maintLocs a) ∧
      (∀ r, x.vessel r ∈ inst.vesselDomain r) ∧
      (∀ r r', IsBinary (x.seq r r')) ∧ (∀ r, IsBinary (x.seqStart r)) := Iff.rfl

/-- Role start location $\ell^{\mathrm{start}}(r)$ determined by towing vs. maintenance type. -/
def roleStartLoc (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) (r : R) : L :=
  if inst.isTow (inst.parentAct r) then inst.towStartLoc (inst.parentAct r)
  else x.maintLoc (inst.parentAct r)
lemma roleStartLoc_def (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) (r : R) :
    roleStartLoc inst x r = if inst.isTow (inst.parentAct r) then
      inst.towStartLoc (inst.parentAct r) else x.maintLoc (inst.parentAct r) := rfl
/-- Role end location $\ell^{\mathrm{end}}(r)$ determined by towing vs. maintenance type. -/
def roleEndLoc (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) (r : R) : L :=
  if inst.isTow (inst.parentAct r) then inst.towEndLoc (inst.parentAct r)
  else x.maintLoc (inst.parentAct r)
lemma roleEndLoc_def (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) (r : R) :
    roleEndLoc inst x r = if inst.isTow (inst.parentAct r) then
      inst.towEndLoc (inst.parentAct r) else x.maintLoc (inst.parentAct r) := rfl
/-- Ceiling sailing duration $\theta = \lceil y_{10}[\ell, \ell']/(24 s) \rceil$ in days. -/
noncomputable def sailingDuration (inst : HvaspInstance V A R L) (l l' : L) (s : ℝ) : ℝ :=
  (⌈inst.sailDist l l' / (24 * s)⌉ : ℤ)
lemma sailingDuration_def (inst : HvaspInstance V A R L) (l l' : L) (s : ℝ) :
    sailingDuration inst l l' s = (⌈inst.sailDist l l' / (24 * s)⌉ : ℤ) := rfl
/-- Maximum feasible sailing speed $y_{13}[v]^{\max}$ (`0` if `speeds v` is empty). -/
noncomputable def maxVesselSpeed (inst : HvaspInstance V A R L) (v : V) : ℝ :=
  if h : (inst.speeds v).Nonempty then (inst.speeds v).max' h else 0
lemma maxVesselSpeed_def (inst : HvaspInstance V A R L) (v : V) :
    maxVesselSpeed inst v = if h : (inst.speeds v).Nonempty then (inst.speeds v).max' h else 0 :=
  rfl
lemma maxVesselSpeed_mem {inst : HvaspInstance V A R L} {v : V} (h : (inst.speeds v).Nonempty) :
    maxVesselSpeed inst v ∈ inst.speeds v := by
  rw [maxVesselSpeed_def]; simp only [h, ↓reduceDIte]; exact Finset.max'_mem (inst.speeds v) h
/-- Total inter-role transition time $\delta_{r, r'}$. -/
def roleTransitionTime (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) (r r' : R) : ℝ :=
  x.startTime (inst.parentAct r') -
    (x.startTime (inst.parentAct r) + inst.duration (inst.parentAct r))
lemma roleTransitionTime_def (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L)
    (r r' : R) : roleTransitionTime inst x r r' = x.startTime (inst.parentAct r') -
      (x.startTime (inst.parentAct r) + inst.duration (inst.parentAct r)) := rfl
/-- Inter-role transition cost $\gamma(v, r, r', s, \delta_{r, r'})$. -/
noncomputable def transitionCost (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L)
    (v : V) (r r' : R) (s δ : ℝ) : ℝ :=
  sailingDuration inst (roleEndLoc inst x r) (roleStartLoc inst x r') s *
      (inst.mobRate v + inst.fuelPrice v * inst.fuelRate v s -
        inst.standbyDiscount v * inst.mobRate v) + inst.standbyDiscount v * inst.mobRate v * δ
lemma transitionCost_def (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L)
    (v : V) (r r' : R) (s δ : ℝ) : transitionCost inst x v r r' s δ =
      sailingDuration inst (roleEndLoc inst x r) (roleStartLoc inst x r') s *
          (inst.mobRate v + inst.fuelPrice v * inst.fuelRate v s -
            inst.standbyDiscount v * inst.mobRate v) +
        inst.standbyDiscount v * inst.mobRate v * δ := rfl
/-- First HVASP objective $f_1(\mathbf{x}, \mathbf{y})$: total fleet mobilisation, fuel, and
standby cost. -/
noncomputable def hvaspTotalCost [Fintype R] (inst : HvaspInstance V A R L)
    (x : HvaspSchedule V A R L) : ℝ :=
  ∑ r : R, ∑ r' : R, x.seq r r' *
    transitionCost inst x (x.vessel r) r r' (x.speed r r') (roleTransitionTime inst x r r')
lemma hvaspTotalCost_def [Fintype R] (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) :
    hvaspTotalCost inst x = ∑ r : R, ∑ r' : R, x.seq r r' *
      transitionCost inst x (x.vessel r) r r' (x.speed r r') (roleTransitionTime inst x r r') := rfl
/-- Second HVASP objective $f_2(\mathbf{x}, \mathbf{y})$: portfolio makespan. -/
noncomputable def hvaspMakespan [Fintype A] [Nonempty A] (inst : HvaspInstance V A R L)
    (x : HvaspSchedule V A R L) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ x.startTime a + inst.duration a) -
    Finset.univ.inf' Finset.univ_nonempty x.startTime
lemma hvaspMakespan_def [Fintype A] [Nonempty A] (inst : HvaspInstance V A R L)
    (x : HvaspSchedule V A R L) : hvaspMakespan inst x =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ x.startTime a + inst.duration a) -
        Finset.univ.inf' Finset.univ_nonempty x.startTime := rfl

/-- Constraint $g_f^{(1)}$: distinct roles of the same activity use distinct vessels. -/
def hvaspG1 (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) : Prop :=
  ∀ r r' : R, r ≠ r' → inst.parentAct r = inst.parentAct r' → x.vessel r ≠ x.vessel r'
@[simp, grind =] lemma hvaspG1_iff {inst : HvaspInstance V A R L} {x : HvaspSchedule V A R L} :
    hvaspG1 inst x ↔
      ∀ r r', r ≠ r' → inst.parentAct r = inst.parentAct r' → x.vessel r ≠ x.vessel r' := Iff.rfl
/-- Constraint $g_f^{(2)}$: activity precedence $x_1[a] - (x_1[y_6[a]] + y_1[y_6[a]]) \ge 0$. -/
def hvaspG2 (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) : Prop :=
  ∀ a pred : A, inst.predecessor a = some pred →
    0 ≤ x.startTime a - (x.startTime pred + inst.duration pred)
@[simp, grind =] lemma hvaspG2_iff {inst : HvaspInstance V A R L} {x : HvaspSchedule V A R L} :
    hvaspG2 inst x ↔ ∀ a pred, inst.predecessor a = some pred →
      0 ≤ x.startTime a - (x.startTime pred + inst.duration pred) := Iff.rfl
/-- Constraint $g_f^{(3)}$: at most one successor per role. -/
def hvaspG3 [Fintype R] (x : HvaspSchedule V A R L) : Prop := ∀ r : R, ∑ r' : R, x.seq r r' ≤ 1
@[simp, grind =] lemma hvaspG3_iff [Fintype R] {x : HvaspSchedule V A R L} :
    hvaspG3 x ↔ ∀ r : R, ∑ r' : R, x.seq r r' ≤ 1 := Iff.rfl
/-- Constraint $g_f^{(4)}$: at most one predecessor per role. -/
def hvaspG4 [Fintype R] (x : HvaspSchedule V A R L) : Prop := ∀ r' : R, ∑ r : R, x.seq r r' ≤ 1
@[simp, grind =] lemma hvaspG4_iff [Fintype R] {x : HvaspSchedule V A R L} :
    hvaspG4 x ↔ ∀ r' : R, ∑ r : R, x.seq r r' ≤ 1 := Iff.rfl
/-- Constraint $g_f^{(5)}$: no sequencing self-loops. -/
def hvaspG5 (x : HvaspSchedule V A R L) : Prop := ∀ r : R, x.seq r r ≤ 0
@[simp, grind =] lemma hvaspG5_iff {x : HvaspSchedule V A R L} :
    hvaspG5 x ↔ ∀ r : R, x.seq r r ≤ 0 := Iff.rfl
/-- Constraint $g_f^{(6)}$: consecutive sequenced roles share the same vessel. -/
def hvaspG6 (x : HvaspSchedule V A R L) : Prop :=
  ∀ r r' : R, x.seq r r' = 1 → x.vessel r = x.vessel r'
@[simp, grind =] lemma hvaspG6_iff {x : HvaspSchedule V A R L} :
    hvaspG6 x ↔ ∀ r r' : R, x.seq r r' = 1 → x.vessel r = x.vessel r' := Iff.rfl
/-- Constraint $g_f^{(7)}$: no intra-activity role sequencing. -/
def hvaspG7 (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) : Prop :=
  ∀ r r' : R, inst.parentAct r = inst.parentAct r' → x.seq r r' ≤ 0
@[simp, grind =] lemma hvaspG7_iff {inst : HvaspInstance V A R L} {x : HvaspSchedule V A R L} :
    hvaspG7 inst x ↔ ∀ r r' : R, inst.parentAct r = inst.parentAct r' → x.seq r r' ≤ 0 := Iff.rfl
/-- Constraint $g_f^{(8)}$: strict temporal ordering across active transitions. -/
def hvaspG8 (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) : Prop :=
  ∀ r r' : R, x.seq r r' = 1 → x.startTime (inst.parentAct r) - x.startTime (inst.parentAct r') < 0
@[simp, grind =] lemma hvaspG8_iff {inst : HvaspInstance V A R L} {x : HvaspSchedule V A R L} :
    hvaspG8 inst x ↔ ∀ r r' : R, x.seq r r' = 1 →
      x.startTime (inst.parentAct r) - x.startTime (inst.parentAct r') < 0 := Iff.rfl
/-- Constraint $g_f^{(9)}$: sufficient travel time at maximum vessel speed. -/
noncomputable def hvaspG9 (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) : Prop :=
  ∀ r r' : R, x.seq r r' = 1 → x.vessel r = x.vessel r' →
    0 ≤ x.startTime (inst.parentAct r') - (x.startTime (inst.parentAct r) +
      inst.duration (inst.parentAct r) + sailingDuration inst (roleEndLoc inst x r)
        (roleStartLoc inst x r') (maxVesselSpeed inst (x.vessel r)))
@[simp, grind =] lemma hvaspG9_iff {inst : HvaspInstance V A R L} {x : HvaspSchedule V A R L} :
    hvaspG9 inst x ↔ ∀ r r', x.seq r r' = 1 → x.vessel r = x.vessel r' →
      0 ≤ x.startTime (inst.parentAct r') - (x.startTime (inst.parentAct r) +
        inst.duration (inst.parentAct r) + sailingDuration inst (roleEndLoc inst x r)
          (roleStartLoc inst x r') (maxVesselSpeed inst (x.vessel r))) := Iff.rfl
/-- Constraint $g_f^{(10)}$: unique sequence start per vessel. -/
noncomputable def hvaspG10 [Fintype R] (x : HvaspSchedule V A R L) : Prop :=
  ∀ v : V, (∑ r : R, {r' | x.vessel r' = v}.indicator 1 r *
    (if ∑ r' : R, x.seq r' r = 0 then (1 : ℝ) else 0)) = 1
@[simp, grind =] lemma hvaspG10_iff [Fintype R] {x : HvaspSchedule V A R L} :
    hvaspG10 x ↔ ∀ v : V, (∑ r : R, {r' | x.vessel r' = v}.indicator 1 r *
      (if ∑ r' : R, x.seq r' r = 0 then (1 : ℝ) else 0)) = 1 := Iff.rfl
/-- Constraint $g_f^{(11)}$: unique sequence end per vessel. -/
noncomputable def hvaspG11 [Fintype R] (x : HvaspSchedule V A R L) : Prop :=
  ∀ v : V, (∑ r : R, {r' | x.vessel r' = v}.indicator 1 r *
    (if ∑ r' : R, x.seq r r' = 0 then (1 : ℝ) else 0)) = 1
@[simp, grind =] lemma hvaspG11_iff [Fintype R] {x : HvaspSchedule V A R L} :
    hvaspG11 x ↔ ∀ v : V, (∑ r : R, {r' | x.vessel r' = v}.indicator 1 r *
      (if ∑ r' : R, x.seq r r' = 0 then (1 : ℝ) else 0)) = 1 := Iff.rfl
/-- Constraint $g_f^{(12)}$: active-arc path cardinality per vessel. -/
noncomputable def hvaspG12 [Fintype R] (x : HvaspSchedule V A R L) : Prop :=
  ∀ v : V, (∑ r : R, ∑ r' : R, x.seq r r' * {r'' | x.vessel r'' = v}.indicator 1 r) =
    max 0 ((∑ r : R, {r' | x.vessel r' = v}.indicator 1 r) - 1)
@[simp, grind =] lemma hvaspG12_iff [Fintype R] {x : HvaspSchedule V A R L} :
    hvaspG12 x ↔ ∀ v : V, (∑ r : R, ∑ r' : R, x.seq r r' * {r'' | x.vessel r'' = v}.indicator 1 r) =
      max 0 ((∑ r : R, {r' | x.vessel r' = v}.indicator 1 r) - 1) := Iff.rfl
/-- Constraint $g_f^{(13)}$: feasible sailing speeds on active transitions. -/
def hvaspG13 (inst : HvaspInstance V A R L) (x : HvaspSchedule V A R L) : Prop :=
  ∀ (v : V) (r r' : R), x.seq r r' = 1 ∧ x.vessel r = v → x.speed r r' ∈ inst.speeds v
@[simp, grind =] lemma hvaspG13_iff {inst : HvaspInstance V A R L} {x : HvaspSchedule V A R L} :
    hvaspG13 inst x ↔
      ∀ (v : V) (r r' : R), x.seq r r' = 1 ∧ x.vessel r = v → x.speed r r' ∈ inst.speeds v :=
  Iff.rfl
/-- Complete HVASP schedule feasibility combining domain bounds with $g_f^{(1)}$--$g_f^{(13)}$. -/
noncomputable def IsFeasibleHvasp [Fintype R] (inst : HvaspInstance V A R L)
    (x : HvaspSchedule V A R L) : Prop :=
  IsInHvaspDomain inst x ∧ hvaspG1 inst x ∧ hvaspG2 inst x ∧ hvaspG3 x ∧ hvaspG4 x ∧
    hvaspG5 x ∧ hvaspG6 x ∧ hvaspG7 inst x ∧ hvaspG8 inst x ∧ hvaspG9 inst x ∧
    hvaspG10 x ∧ hvaspG11 x ∧ hvaspG12 x ∧ hvaspG13 inst x
@[simp, grind =] lemma isFeasibleHvasp_iff [Fintype R] {inst : HvaspInstance V A R L}
    {x : HvaspSchedule V A R L} : IsFeasibleHvasp inst x ↔
      IsInHvaspDomain inst x ∧ hvaspG1 inst x ∧ hvaspG2 inst x ∧ hvaspG3 x ∧ hvaspG4 x ∧
      hvaspG5 x ∧ hvaspG6 x ∧ hvaspG7 inst x ∧ hvaspG8 inst x ∧ hvaspG9 inst x ∧
      hvaspG10 x ∧ hvaspG11 x ∧ hvaspG12 x ∧ hvaspG13 inst x := Iff.rfl

/-- Sailing duration $\theta(v, \ell, \ell', s)$ is nonnegative for $y_{10} \ge 0$ and $s > 0$. -/
theorem sailingDuration_nonneg {inst : HvaspInstance V A R L} {l l' : L} {s : ℝ}
    (hd : 0 ≤ inst.sailDist l l') (hs : 0 < s) : 0 ≤ sailingDuration inst l l' s := by
  rw [sailingDuration_def]; exact_mod_cast Int.ceil_nonneg (div_nonneg hd (by positivity))

/-- Portfolio makespan $f_2(\mathbf{x}, \mathbf{y})$ is nonnegative when durations are $\ge 0$. -/
theorem hvaspMakespan_nonneg [Fintype A] [Nonempty A] {inst : HvaspInstance V A R L}
    (hdur : ∀ a, 0 ≤ inst.duration a) (x : HvaspSchedule V A R L) :
    0 ≤ hvaspMakespan inst x := by
  obtain ⟨a₀⟩ := ‹Nonempty A›; rw [hvaspMakespan_def, sub_nonneg]
  linarith [Finset.inf'_le x.startTime (Finset.mem_univ a₀),
    Finset.le_sup' (fun a ↦ x.startTime a + inst.duration a) (Finset.mem_univ a₀), hdur a₀]

/-- Total fleet cost $f_1(\mathbf{x}, \mathbf{y})$ is nonnegative on every feasible schedule of a
well-formed HVASP instance. -/
theorem hvaspTotalCost_nonneg [Fintype R] {inst : HvaspInstance V A R L}
    {x : HvaspSchedule V A R L} (hwf : IsWellFormedHvasp inst) (hfeas : IsFeasibleHvasp inst x) :
    0 ≤ hvaspTotalCost inst x := by
  rcases isWellFormedHvasp_iff.mp hwf with ⟨_, _, hdist, hmob, hsp_ne, hsp_pos, hfp, hdisc⟩
  rcases isFeasibleHvasp_iff.mp hfeas with ⟨hdom, _, _, _, _, _, hg6, _, _, hg9, _, _, _, hg13⟩
  rcases isInHvaspDomain_iff.mp hdom with ⟨_, _, _, hbinSeq, _⟩
  rw [hvaspTotalCost_def]; refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun r' _ ↦ ?_
  rcases (isBinary_iff (x.seq r r')).mp (hbinSeq r r') with h0 | h1
  · rw [h0, zero_mul]
  · rw [h1, one_mul, transitionCost_def]
    obtain ⟨hs_pos, hfr⟩ := hsp_pos _ _ (hvaspG13_iff.mp hg13 (x.vessel r) r r' ⟨h1, rfl⟩)
    have hθ_max := sailingDuration_nonneg (l := roleEndLoc inst x r)
      (l' := roleStartLoc inst x r') (hdist _ _)
      (hsp_pos _ _ (maxVesselSpeed_mem (hsp_ne (x.vessel r)))).1
    have hδ_ge : sailingDuration inst (roleEndLoc inst x r) (roleStartLoc inst x r')
        (maxVesselSpeed inst (x.vessel r)) ≤ roleTransitionTime inst x r r' := by
      linarith [hvaspG9_iff.mp hg9 r r' h1 (hvaspG6_iff.mp hg6 r r' h1),
        roleTransitionTime_def inst x r r']
    have hrate : 0 ≤ inst.mobRate (x.vessel r) +
        inst.fuelPrice (x.vessel r) * inst.fuelRate (x.vessel r) (x.speed r r') -
        inst.standbyDiscount (x.vessel r) * inst.mobRate (x.vessel r) := by
      nlinarith [hmob (x.vessel r), (hdisc (x.vessel r)).2, mul_nonneg (hfp (x.vessel r)) hfr]
    exact add_nonneg (mul_nonneg (sailingDuration_nonneg (hdist _ _) hs_pos) hrate)
      (mul_nonneg (mul_nonneg (hdisc (x.vessel r)).1 (hmob (x.vessel r))) (hθ_max.trans hδ_ge))

/-- Strict temporal acyclicity under $g_f^{(8)}$: no nonempty closed walk of roles can consist
entirely of active sequencing arcs $x_4[r_k, r_{k+1}] = 1$. -/
theorem not_activeArc_cycle {inst : HvaspInstance V A R L} {x : HvaspSchedule V A R L}
    (hg8 : hvaspG8 inst x) {n : ℕ} (hn : 0 < n) (c : ℕ → R)
    (hstep : ∀ k < n, x.seq (c k) (c (k + 1)) = 1) (hclosed : c n = c 0) : False := by
  have hlt : ∀ m, 1 ≤ m → m ≤ n →
      x.startTime (inst.parentAct (c 0)) < x.startTime (inst.parentAct (c m)) := by
    intro m hm1 hmn; induction m with
    | zero => omega
    | succ k ih =>
      have hk := Nat.lt_of_succ_le hmn
      have hs : x.startTime (inst.parentAct (c k)) < x.startTime (inst.parentAct (c (k + 1))) := by
        linarith [hvaspG8_iff.mp hg8 (c k) (c (k + 1)) (hstep k hk)]
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
      · exact hs
      · exact (ih hpos hk.le).trans hs
  exact lt_irrefl _ (hclosed ▸ hlt n hn le_rfl)

/-- Finite set of roles assigned to vessel `v` under schedule `x`. -/
noncomputable def vesselRoles [Fintype R] (x : HvaspSchedule V A R L) (v : V) : Finset R :=
  @Finset.filter R (fun r ↦ x.vessel r = v) (Classical.decPred _) Finset.univ
@[simp, grind =] lemma mem_vesselRoles_iff [Fintype R] {x : HvaspSchedule V A R L} {v : V} {r : R} :
    r ∈ vesselRoles x v ↔ x.vessel r = v := by rw [vesselRoles, @Finset.mem_filter]; simp
/-- Roles on vessel `v` with zero incoming active arcs ($\sum_{r'} x_4[r', r] = 0$). -/
noncomputable def inDegreeZeroRoles [Fintype R] (x : HvaspSchedule V A R L) (v : V) : Finset R :=
  @Finset.filter R (fun r ↦ ∑ r' : R, x.seq r' r = 0) (Classical.decPred _) (vesselRoles x v)
/-- Roles on vessel `v` with zero outgoing active arcs ($\sum_{r'} x_4[r, r'] = 0$). -/
noncomputable def outDegreeZeroRoles [Fintype R] (x : HvaspSchedule V A R L) (v : V) : Finset R :=
  @Finset.filter R (fun r ↦ ∑ r' : R, x.seq r r' = 0) (Classical.decPred _) (vesselRoles x v)

private lemma card_filter_vesselRoles_eq [Fintype R] (x : HvaspSchedule V A R L) (v : V)
    (P : R → Prop) [DecidablePred P] :
    ((@Finset.filter R P (Classical.decPred _) (vesselRoles x v)).card : ℝ) =
      ∑ r : R, {r' | x.vessel r' = v}.indicator 1 r * (if P r then (1 : ℝ) else 0) := by
  classical
  have hflt : @Finset.filter R P (Classical.decPred _) (vesselRoles x v) =
      (Finset.univ.filter fun r ↦ x.vessel r = v).filter P := by ext r; simp
  rw [hflt, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    by_cases hv : x.vessel r = v <;> by_cases hp : P r <;> simp [hv, hp]

private lemma degreeZero_sum_eq_one [Fintype R] {S : R → R → ℝ} {x : HvaspSchedule V A R L} {v : V}
    (hbin : ∀ r r', IsBinary (S r r')) (hdeg : ∀ r, ∑ r' : R, S r r' ≤ 1)
    (hv : 1 ≤ (vesselRoles x v).card)
    (harc : (∑ r : R, ∑ r' : R, S r r' * {r'' | x.vessel r'' = v}.indicator 1 r) =
      max 0 ((∑ r : R, {r' | x.vessel r' = v}.indicator 1 r) - 1)) :
    (∑ r : R, {r' | x.vessel r' = v}.indicator 1 r *
      (if ∑ r' : R, S r r' = 0 then (1 : ℝ) else 0)) = 1 := by
  have hcard : (1 : ℝ) ≤ ∑ r : R, {r' | x.vessel r' = v}.indicator 1 r := by
    have hcast := card_filter_vesselRoles_eq x v (fun _ ↦ True)
    have htr : @Finset.filter R (fun _ ↦ True) (Classical.decPred _) (vesselRoles x v) =
        vesselRoles x v := by ext; simp
    simp only [htr, ↓reduceIte, mul_one] at hcast; rw [← hcast]; exact_mod_cast hv
  have hind : ∀ r : R, (if ∑ r' : R, S r r' = 0 then (1 : ℝ) else 0) = 1 - ∑ r' : R, S r r' := by
    intro r; by_cases hex : ∃ r', S r r' = 1
    · obtain ⟨r₀, hr₀⟩ := hex
      simp [le_antisymm (hdeg r)
        (hr₀ ▸ Finset.single_le_sum (fun r' _ ↦ (hbin r r').nonneg) (Finset.mem_univ r₀))]
    · simp [Finset.sum_eq_zero fun r' _ ↦
        ((isBinary_iff _).mp (hbin r r')).resolve_right fun h1 ↦ hex ⟨r', h1⟩]
  calc (∑ r : R, {r' | x.vessel r' = v}.indicator 1 r *
          (if ∑ r' : R, S r r' = 0 then (1 : ℝ) else 0))
      = ∑ r : R, {r' | x.vessel r' = v}.indicator 1 r * (1 - ∑ r' : R, S r r') :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hind r]
    _ = (∑ r : R, {r' | x.vessel r' = v}.indicator 1 r) -
          ∑ r : R, ∑ r' : R, S r r' * {r'' | x.vessel r'' = v}.indicator 1 r := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = 1 := by rw [harc, max_eq_right (by linarith)]; ring

private lemma g10_at_vessel [Fintype R] {inst : HvaspInstance V A R L} {x : HvaspSchedule V A R L}
    (hdom : IsInHvaspDomain inst x) (hg4 : hvaspG4 x) (hg6 : hvaspG6 x) (hg12 : hvaspG12 x)
    {v : V} (hv : 1 ≤ (vesselRoles x v).card) :
    (∑ r : R, {r' | x.vessel r' = v}.indicator 1 r *
      (if ∑ r' : R, x.seq r' r = 0 then (1 : ℝ) else 0)) = 1 := by
  classical
  have hbin := (isInHvaspDomain_iff.mp hdom).2.2.2.1
  refine degreeZero_sum_eq_one (S := fun r r' ↦ x.seq r' r)
    (fun r r' ↦ hbin r' r) (hvaspG4_iff.mp hg4) hv ?_
  rw [Finset.sum_comm, ← hvaspG12_iff.mp hg12 v]
  refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rcases (isBinary_iff _).mp (hbin r' r) with h0 | h1
  · simp [h0]
  · simp [h1, Set.indicator_apply, hvaspG6_iff.mp hg6 r' r h1]

/-- Active-vessel start uniqueness: on any vessel `v` with `1 ≤ (vesselRoles x v).card`,
`IsInHvaspDomain`, $g_f^{(4)}$, $g_f^{(6)}$, and $g_f^{(12)}$ force `(inDegreeZeroRoles x v).card`
to equal `1`. -/
theorem card_inDegreeZero_eq_one_of_pos [Fintype R] {inst : HvaspInstance V A R L}
    {x : HvaspSchedule V A R L} (hdom : IsInHvaspDomain inst x) (hg4 : hvaspG4 x)
    (hg6 : hvaspG6 x) (hg12 : hvaspG12 x) {v : V} (hv : 1 ≤ (vesselRoles x v).card) :
    (inDegreeZeroRoles x v).card = 1 := by
  exact_mod_cast (card_filter_vesselRoles_eq x v _).trans (g10_at_vessel hdom hg4 hg6 hg12 hv)

/-- Active-vessel end uniqueness: on any vessel `v` with `1 ≤ (vesselRoles x v).card`,
`IsInHvaspDomain`, $g_f^{(3)}$, and $g_f^{(12)}$ force `(outDegreeZeroRoles x v).card = 1`. -/
theorem card_outDegreeZero_eq_one_of_pos [Fintype R] {inst : HvaspInstance V A R L}
    {x : HvaspSchedule V A R L} (hdom : IsInHvaspDomain inst x) (hg3 : hvaspG3 x)
    (hg12 : hvaspG12 x) {v : V} (hv : 1 ≤ (vesselRoles x v).card) :
    (outDegreeZeroRoles x v).card = 1 := by
  exact_mod_cast (card_filter_vesselRoles_eq x v _).trans
    (degreeZero_sum_eq_one (isInHvaspDomain_iff.mp hdom).2.2.2.1 (hvaspG3_iff.mp hg3) hv
      (hvaspG12_iff.mp hg12 v))

/-- Whenever every vessel in `V` is assigned at least one role, `IsInHvaspDomain`, $g_f^{(3)}$,
$g_f^{(4)}$, $g_f^{(6)}$, and $g_f^{(12)}$ imply $g_f^{(10)}$ and $g_f^{(11)}$. -/
theorem hvaspG10_and_hvaspG11_of_vesselRoles_pos [Fintype R] {inst : HvaspInstance V A R L}
    {x : HvaspSchedule V A R L} (hdom : IsInHvaspDomain inst x) (hg3 : hvaspG3 x)
    (hg4 : hvaspG4 x) (hg6 : hvaspG6 x) (hg12 : hvaspG12 x)
    (hpos : ∀ v : V, 1 ≤ (vesselRoles x v).card) : hvaspG10 x ∧ hvaspG11 x :=
  ⟨hvaspG10_iff.mpr fun v ↦ g10_at_vessel hdom hg4 hg6 hg12 (hpos v),
    hvaspG11_iff.mpr fun v ↦ degreeZero_sum_eq_one (isInHvaspDomain_iff.mp hdom).2.2.2.1
      (hvaspG3_iff.mp hg3) (hpos v) (hvaspG12_iff.mp hg12 v)⟩

end ModelAndTheorems

/-- Concrete 2-vessel, 3-activity (towing `0, 2` and maintenance `1` with precedence `0 → 1 → 2`),
3-role, 2-location HVASP instance. -/
noncomputable def exampleHvaspInstance : HvaspInstance (Fin 2) (Fin 3) (Fin 3) (Fin 2) where
  isTow := ![true, false, true]; duration := ![2, 3, 2]; winStart := ![0, 4, 7]
  winEnd := ![2, 6, 10]; towStartLoc := ![1, 0, 1]; towEndLoc := ![0, 0, 0]
  maintLocs := fun _ ↦ {1}; predecessor := ![none, some 0, some 1]; parentAct := ![0, 1, 0]
  vesselDomain := ![{0, 1}, {0}, {1}]; sailDist := fun l l' ↦ if l = l' then 0 else 288
  mobRate := ![100, 120]; fuelRate := fun _ s ↦ s; speeds := fun _ ↦ {12}
  fuelPrice := ![2, 2]; standbyDiscount := ![1 / 2, 1 / 2]

/-- Concrete feasible schedule routing vessel `0` along `role 0 → role 1` (288 nm at 12 knots =
1 day sailing + 1 day standby) and vessel `1` on co-towing `role 2`. -/
def exampleHvaspSchedule : HvaspSchedule (Fin 2) (Fin 3) (Fin 3) (Fin 2) where
  startTime := ![1, 5, 8]; maintLoc := fun _ ↦ 1; vessel := ![0, 0, 1]
  seq := fun r r' ↦ if r = 0 ∧ r' = 1 then 1 else 0; seqStart := ![1, 0, 1]; speed := fun _ _ ↦ 12

/-- Joint non-vacuity check: `exampleHvaspInstance` and `exampleHvaspSchedule` satisfy
`IsWellFormedHvasp`, `IsFeasibleHvasp`, and strictly positive total cost and makespan. -/
theorem exampleFeasibleHvasp :
    IsWellFormedHvasp exampleHvaspInstance ∧
      IsFeasibleHvasp exampleHvaspInstance exampleHvaspSchedule ∧
      0 < hvaspTotalCost exampleHvaspInstance exampleHvaspSchedule ∧
      0 < hvaspMakespan exampleHvaspInstance exampleHvaspSchedule := by
  have hwf : IsWellFormedHvasp exampleHvaspInstance := isWellFormedHvasp_iff.mpr
    ⟨fun a ↦ by fin_cases a <;> norm_num [exampleHvaspInstance],
      fun a ↦ by fin_cases a <;> norm_num [exampleHvaspInstance],
      fun l l' ↦ by fin_cases l <;> fin_cases l' <;> norm_num [exampleHvaspInstance],
      fun v ↦ by fin_cases v <;> norm_num [exampleHvaspInstance],
      fun _ ↦ by simp [exampleHvaspInstance],
      fun _ s hs ↦ by
        simp only [exampleHvaspInstance, Finset.mem_singleton] at hs
        subst hs; norm_num [exampleHvaspInstance],
      fun v ↦ by fin_cases v <;> norm_num [exampleHvaspInstance],
      fun v ↦ by fin_cases v <;> norm_num [exampleHvaspInstance]⟩
  have hdom : IsInHvaspDomain exampleHvaspInstance exampleHvaspSchedule := isInHvaspDomain_iff.mpr
    ⟨fun a ↦ by fin_cases a <;> norm_num [exampleHvaspInstance, exampleHvaspSchedule],
      fun _ _ ↦ by simp [exampleHvaspInstance, exampleHvaspSchedule],
      fun r ↦ by fin_cases r <;> simp [exampleHvaspInstance, exampleHvaspSchedule],
      fun r r' ↦ by fin_cases r <;> fin_cases r' <;> simp [exampleHvaspSchedule],
      fun r ↦ by fin_cases r <;> simp [exampleHvaspSchedule]⟩
  have hg3 : hvaspG3 exampleHvaspSchedule :=
    hvaspG3_iff.mpr fun r ↦ by fin_cases r <;> norm_num [Fin.sum_univ_three, exampleHvaspSchedule]
  have hg4 : hvaspG4 exampleHvaspSchedule :=
    hvaspG4_iff.mpr fun r' ↦ by fin_cases r' <;> norm_num [Fin.sum_univ_three, exampleHvaspSchedule]
  have hg6 : hvaspG6 exampleHvaspSchedule := hvaspG6_iff.mpr fun r r' hseq ↦ by
    fin_cases r <;> fin_cases r' <;> try (norm_num [exampleHvaspSchedule] at hseq; done)
    simp [exampleHvaspSchedule]
  have hg12 : hvaspG12 exampleHvaspSchedule := hvaspG12_iff.mpr fun v ↦ by
    classical simp only [Fin.sum_univ_three]; fin_cases v <;>
      simp [Set.indicator_apply, exampleHvaspSchedule]
  have hv_pos : ∀ v : Fin 2, 1 ≤ (vesselRoles exampleHvaspSchedule v).card := fun v ↦ by
    fin_cases v <;> first
      | exact Finset.card_pos.mpr ⟨0, mem_vesselRoles_iff.mpr rfl⟩
      | exact Finset.card_pos.mpr ⟨2, mem_vesselRoles_iff.mpr rfl⟩
  obtain ⟨hg10, hg11⟩ := hvaspG10_and_hvaspG11_of_vesselRoles_pos hdom hg3 hg4 hg6 hg12 hv_pos
  have hg9 : hvaspG9 exampleHvaspInstance exampleHvaspSchedule :=
    hvaspG9_iff.mpr fun r r' hseq _ ↦ by
      fin_cases r <;> fin_cases r' <;> try (norm_num [exampleHvaspSchedule] at hseq; done)
      have hmax : ∀ v, maxVesselSpeed exampleHvaspInstance v = 12 := fun _ ↦ by
        rw [maxVesselSpeed_def]; simp [exampleHvaspInstance]
      rw [hmax]; norm_num [sailingDuration_def, roleEndLoc_def, roleStartLoc_def,
        exampleHvaspInstance, exampleHvaspSchedule]
  refine ⟨hwf, isFeasibleHvasp_iff.mpr ⟨hdom,
    hvaspG1_iff.mpr fun r r' hne hp ↦ by
      fin_cases r <;> fin_cases r' <;>
        simp [exampleHvaspInstance, exampleHvaspSchedule] at hne hp ⊢,
    hvaspG2_iff.mpr fun a pred hp ↦ by
      fin_cases a <;> fin_cases pred <;>
        simp [exampleHvaspInstance] at hp <;> norm_num [exampleHvaspInstance, exampleHvaspSchedule],
    hg3, hg4, hvaspG5_iff.mpr fun r ↦ by fin_cases r <;> norm_num [exampleHvaspSchedule], hg6,
    hvaspG7_iff.mpr fun r r' hp ↦ by
      fin_cases r <;> fin_cases r' <;>
        simp [exampleHvaspInstance] at hp <;> norm_num [exampleHvaspSchedule],
    hvaspG8_iff.mpr fun r r' hseq ↦ by
      fin_cases r <;> fin_cases r' <;> try (norm_num [exampleHvaspSchedule] at hseq; done)
      norm_num [exampleHvaspInstance, exampleHvaspSchedule],
    hg9, hg10, hg11, hg12,
    hvaspG13_iff.mpr fun _ _ _ _ ↦ by simp [exampleHvaspInstance, exampleHvaspSchedule]⟩, ?_, ?_⟩
  · rw [hvaspTotalCost_def]; simp only [Fin.sum_univ_three]
    norm_num [transitionCost_def, sailingDuration_def, roleEndLoc_def, roleStartLoc_def,
      roleTransitionTime_def, exampleHvaspInstance, exampleHvaspSchedule]
  · rw [hvaspMakespan_def]
    have hsup := (by norm_num [exampleHvaspInstance, exampleHvaspSchedule] : (10 : ℝ) ≤
      exampleHvaspSchedule.startTime 2 + exampleHvaspInstance.duration 2).trans
        (Finset.le_sup' (fun a ↦ exampleHvaspSchedule.startTime a + exampleHvaspInstance.duration a)
          (Finset.mem_univ (2 : Fin 3)))
    have hinf := (Finset.inf'_le exampleHvaspSchedule.startTime (Finset.mem_univ (0 : Fin 3))).trans
      (by norm_num [exampleHvaspSchedule] : exampleHvaspSchedule.startTime 0 ≤ 1)
    linarith

end HVASP

/-! ### Sections 4.3, 4.6 & 4.7: Host-Agnostic `IMAP-IGS`, `IMAP-BRKGA`, and `IMAP-GA-II` -/

section HostAgnosticImapIgs
variable {X Chrom κ ι : Type*} [Fintype κ] [Fintype ι] {nPop : ℕ} [NeZero nPop]
  (δ wCv ε k p τ : ℝ) (nScarce : ℕ) (Sf : Set X) (w : κ → ι → ℝ) (pref : κ → ι → ℝ → ℝ)
  (F : X → ι → ℝ) (vBar : X → ℝ) (decode : Chrom → X)
  (evolvePop : (Fin nPop → Chrom) → (Fin nPop → ℝ) → Fin nPop → Chrom)

/-- Single host-agnostic `IMAP-IGS` generation step driven by second-pass `searchAggregate`
scores. -/
noncomputable def imapIgsStep (pop : Fin nPop → Chrom) (xDag : Option X) :
    (Fin nPop → Chrom) × Option X :=
  let popX : Fin nPop → X := fun i ↦ decode (pop i)
  match xDag with
  | none =>
    let s₁ := searchAggregate δ wCv ε k p w pref F vBar popX
    let ret := retainedFinset τ nPop nScarce Sf popX s₁ none
    let poolR : {a : Fin nPop // a ∈ ret} → X := fun r ↦ popX r.1
    let s₂ := searchAggregate δ wCv ε k p w pref F vBar poolR
    let fit : Fin nPop → ℝ := fun i ↦
      @dite ℝ (i ∈ ret) (Classical.propDecidable _) (fun hi ↦ s₂ ⟨i, hi⟩) fun _ ↦
        @dite ℝ (Finset.univ : Finset {a : Fin nPop // a ∈ ret}).Nonempty
          (Classical.propDecidable _) (fun hne ↦ Finset.univ.inf' hne s₂ - 1) fun _ ↦ s₁ i
    (evolvePop pop fit, updateCurrentBest Sf poolR s₂ none none)
  | some d =>
    let poolEv := reinsertedPool popX d
    let s₁ := searchAggregate δ wCv ε k p w pref F vBar poolEv
    let ret := retainedFinset τ nPop nScarce Sf poolEv s₁ (some none)
    let hnone : (none : Option (Fin nPop)) ∈ ret :=
      mem_retainedFinset_of_aDag τ nPop nScarce Sf poolEv s₁ rfl
    let poolR : {o : Option (Fin nPop) // o ∈ ret} → X := fun r ↦ poolEv r.1
    let s₂ := searchAggregate δ wCv ε k p w pref F vBar poolR
    let fit : Fin nPop → ℝ := fun i ↦
      @dite ℝ (some i ∈ ret) (Classical.propDecidable _) (fun hi ↦ s₂ ⟨some i, hi⟩) fun _ ↦
        Finset.univ.inf' ⟨⟨none, hnone⟩, Finset.mem_univ _⟩ s₂ - 1
    (evolvePop pop fit, updateCurrentBest Sf poolR s₂ (some d) (some ⟨none, hnone⟩))

/-- Multi-generation host-agnostic `IMAP-IGS` loop over `T` generations. -/
noncomputable def imapIgsRun (pop₀ : Fin nPop → Chrom) (xDag₀ : Option X) (T : ℕ) :
    (Fin nPop → Chrom) × Option X :=
  Nat.rec (pop₀, xDag₀)
    (fun _ prev ↦ imapIgsStep δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop prev.1 prev.2)
    T
@[simp] lemma imapIgsRun_zero (pop₀ : Fin nPop → Chrom) (xDag₀ : Option X) :
    imapIgsRun δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop pop₀ xDag₀ 0 =
      (pop₀, xDag₀) := rfl
@[simp] lemma imapIgsRun_succ (pop₀ : Fin nPop → Chrom) (xDag₀ : Option X) (t : ℕ) :
    imapIgsRun δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop pop₀ xDag₀ (t + 1) =
      let prev := imapIgsRun δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop pop₀ xDag₀ t
      imapIgsStep δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop prev.1 prev.2 := rfl

/-- Feasibility invariant of `imapIgsStep`: no infeasible candidate can ever enter `xDag`. -/
theorem imapIgsStep_xDag_mem (pop : Fin nPop → Chrom) {xDag : Option X}
    (hxDag : ∀ x, xDag = some x → x ∈ Sf) :
    ∀ x', (imapIgsStep δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop pop xDag).2 =
      some x' → x' ∈ Sf := by
  cases xDag <;> dsimp only [imapIgsStep]
  · exact updateCurrentBest_mem_of_mem fun _ h ↦ by cases h
  · exact updateCurrentBest_mem_of_mem hxDag

/-- Feasibility invariant of `imapIgsRun` across arbitrary horizon `T` for any host GA. -/
theorem imapIgsRun_xDag_mem (pop₀ : Fin nPop → Chrom) {xDag₀ : Option X}
    (hxDag₀ : ∀ x, xDag₀ = some x → x ∈ Sf) (T : ℕ) :
    ∀ x, (imapIgsRun δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop pop₀ xDag₀ T).2 =
      some x → x ∈ Sf := by
  induction T with
  | zero => exact hxDag₀
  | succ t ih =>
    exact imapIgsStep_xDag_mem δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop _ ih

/-- Once `xDag = some d` (`d ∈ Sf`), `imapIgsStep` preserves `isSome` via re-insertion at `none`. -/
theorem imapIgsStep_preserves_isSome (pop : Fin nPop → Chrom) {d : X} (hd : d ∈ Sf) :
    (imapIgsStep δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop pop (some d)).2.isSome :=
  by
  dsimp only [imapIgsStep]
  exact updateCurrentBest_isSome_of_exists_mem _ _
    ⟨⟨none, mem_retainedFinset_of_aDag _ _ _ _ _ _ rfl⟩, hd⟩

/-- Persistence of feasible incumbent across all subsequent generations `T` of `imapIgsRun`. -/
theorem imapIgsRun_preserves_isSome (pop₀ : Fin nPop → Chrom) {d : X} (hd : d ∈ Sf) (T : ℕ) :
    (imapIgsRun δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop pop₀ (some d) T).2.isSome :=
  by
  induction T with
  | zero => rfl
  | succ t ih =>
    have hmem := imapIgsRun_xDag_mem δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop pop₀
      (xDag₀ := some d) (fun x hx ↦ by injection hx with h; subst h; exact hd) t
    obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp ih
    simp only [imapIgsRun_succ, hd']
    exact imapIgsStep_preserves_isSome δ wCv ε k p τ nScarce Sf w pref F vBar decode evolvePop _
      (hmem d' hd')

end HostAgnosticImapIgs

/-! ### Section 4.6: Instantiation I — `IMAP-BRKGA` -/

section ImapBrkga

/-- Random-key chromosome predicate $r \in [0, 1)^D$. -/
def IsRandomKey {D : ℕ} (r : Fin D → ℝ) : Prop := ∀ i, r i ∈ Set.Ico 0 1
lemma isRandomKey_def {D : ℕ} (r : Fin D → ℝ) : IsRandomKey r = ∀ i, r i ∈ Set.Ico 0 1 := rfl
@[simp, grind =] lemma isRandomKey_iff {D : ℕ} {r : Fin D → ℝ} :
    IsRandomKey r ↔ ∀ i, r i ∈ Set.Ico 0 1 := Iff.rfl
/-- Default BRKGA crossover bias $\rho_b = 0.70$. -/
noncomputable def defaultRhoB : ℝ := 7 / 10
lemma defaultRhoB_def : defaultRhoB = 7 / 10 := rfl
theorem defaultRhoB_mem_Ioo : defaultRhoB ∈ Set.Ioo (1 / 2) 1 := by
  rw [defaultRhoB_def]; constructor <;> norm_num
theorem one_sub_defaultRhoB_lt : 1 - defaultRhoB < defaultRhoB := by rw [defaultRhoB_def]; norm_num
/-- Parameterised BRKGA biased crossover drawing each gene from `elite` when `coin i < ρb`. -/
noncomputable def biasedCrossover {D : ℕ} (ρb : ℝ) (elite nonElite coin : Fin D → ℝ) : Fin D → ℝ :=
  fun i ↦ if coin i < ρb then elite i else nonElite i
lemma biasedCrossover_def {D : ℕ} (ρb : ℝ) (elite nonElite coin : Fin D → ℝ) :
    biasedCrossover ρb elite nonElite coin =
      fun i ↦ if coin i < ρb then elite i else nonElite i := rfl
@[simp, grind =] lemma biasedCrossover_apply {D : ℕ} (ρb : ℝ) (elite nonElite coin : Fin D → ℝ)
    (i : Fin D) :
    biasedCrossover ρb elite nonElite coin i = if coin i < ρb then elite i else nonElite i := rfl
/-- `[0, 1)^D` closure of `biasedCrossover` for all bias parameters `ρb` and coin draws `coin`. -/
theorem IsRandomKey.biasedCrossover {D : ℕ} {elite nonElite : Fin D → ℝ}
    (he : IsRandomKey elite) (hn : IsRandomKey nonElite) (ρb : ℝ) (coin : Fin D → ℝ) :
    IsRandomKey (Papers.arxiv_2607_17304.biasedCrossover ρb elite nonElite coin) := by
  rw [isRandomKey_iff]; intro i; rw [biasedCrossover_apply]
  split_ifs <;> [exact isRandomKey_iff.mp he i; exact isRandomKey_iff.mp hn i]

/-- Elite-selection feasibility guarantee: an infeasible individual can enter an elite set `E` of
size `nElite` under `feasibilityFirstLe` only when strictly fewer than `nElite` pool candidates are
feasible. -/
theorem brkga_infeasible_mem_elite_imp_card_feasible_lt {X α : Type*} [Fintype α]
    {Sf : Set X} {pool : α → X} {score₂ : α → ℝ} {E : Finset α} {nElite : ℕ}
    (hcard : E.card = nElite) (hdom : ∀ e ∈ E, ∀ b ∉ E, feasibilityFirstLe Sf pool score₂ b e)
    (hinfeas : ∃ e ∈ E, pool e ∉ Sf) : (feasibleFinset Sf pool).card < nElite := by
  obtain ⟨e₀, he₀E, he₀_not⟩ := hinfeas; rw [← hcard]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb ↦ ?_, fun heq ↦ ?_⟩)
  · by_contra hbE; exact he₀_not ((feasibilityFirstLe_iff.mp (hdom e₀ he₀E b hbE)).1
      (mem_feasibleFinset_iff.mp hb)).1
  · exact he₀_not (mem_feasibleFinset_iff.mp (heq ▸ he₀E))

/-- Contrapositive elite-purity corollary: whenever `nElite ≤ (feasibleFinset Sf pool).card`, every
member of the elite set `E` is feasible. -/
theorem brkga_elite_subset_feasible_of_le_card {X α : Type*} [Fintype α]
    {Sf : Set X} {pool : α → X} {score₂ : α → ℝ} {E : Finset α} {nElite : ℕ}
    (hcard : E.card = nElite) (hdom : ∀ e ∈ E, ∀ b ∉ E, feasibilityFirstLe Sf pool score₂ b e)
    (hle : nElite ≤ (feasibleFinset Sf pool).card) : ∀ e ∈ E, pool e ∈ Sf := fun e he ↦ by
  by_contra hnot
  exact not_lt_of_ge hle (brkga_infeasible_mem_elite_imp_card_feasible_lt hcard hdom ⟨e, he, hnot⟩)

end ImapBrkga

/-! ### Section 4.7: Instantiation II — `IMAP-GA-II` -/

section ImapGaII

/-- Binary tournament selection for `IMAP-GA-II` driven solely by `feasibilityFirstLe` and
second-pass IMAP score `score₂`. -/
noncomputable def imapTournamentSelect {X α : Type*} (Sf : Set X) (pool : α → X)
    (score₂ : α → ℝ) (a b : α) : α :=
  @ite α (feasibilityFirstLe Sf pool score₂ a b) (Classical.propDecidable _) b a
lemma imapTournamentSelect_def {X α : Type*} (Sf : Set X) (pool : α → X)
    (score₂ : α → ℝ) (a b : α) : imapTournamentSelect Sf pool score₂ a b =
      @ite α (feasibilityFirstLe Sf pool score₂ a b) (Classical.propDecidable _) b a := rfl

/-- The tournament winner dominates both entrants under `feasibilityFirstLe`. -/
theorem imapTournamentSelect_dominates_both {X α : Type*} (Sf : Set X) (pool : α → X)
    (score₂ : α → ℝ) (a b : α) :
    let w := imapTournamentSelect Sf pool score₂ a b
    feasibilityFirstLe Sf pool score₂ a w ∧ feasibilityFirstLe Sf pool score₂ b w := by
  dsimp only; rw [imapTournamentSelect_def]; split_ifs with hab
  · exact ⟨hab, feasibilityFirstLe_refl Sf pool score₂ b⟩
  · exact ⟨feasibilityFirstLe_refl Sf pool score₂ a,
      (feasibilityFirstLe_total Sf pool score₂ a b).resolve_left hab⟩

/-- `imapTournamentSelect` strictly selects a feasible left entrant over an infeasible right one. -/
theorem imapTournamentSelect_of_mem_of_notMem {X α : Type*} {Sf : Set X} {pool : α → X}
    (score₂ : α → ℝ) {a b : α} (ha : pool a ∈ Sf) (hb : pool b ∉ Sf) :
    imapTournamentSelect Sf pool score₂ a b = a := by
  have hnot : ¬ feasibilityFirstLe Sf pool score₂ a b := fun hab ↦
    hb ((feasibilityFirstLe_iff.mp hab).1 ha).1
  rw [imapTournamentSelect_def]; simp only [hnot, ↓reduceIte]

/-- `imapTournamentSelect` strictly selects a feasible right entrant over an infeasible left one. -/
theorem imapTournamentSelect_of_notMem_of_mem {X α : Type*} {Sf : Set X} {pool : α → X}
    (score₂ : α → ℝ) {a b : α} (ha : pool a ∉ Sf) (hb : pool b ∈ Sf) :
    imapTournamentSelect Sf pool score₂ a b = b := by
  have hab : feasibilityFirstLe Sf pool score₂ a b :=
    (feasibilityFirstLt_iff.mp (feasibilityFirstLt_of_mem_of_notMem ha hb)).1
  rw [imapTournamentSelect_def]; simp only [hab, ↓reduceIte]

/-- Between two feasible entrants, `imapTournamentSelect` selects the higher second-pass score. -/
theorem imapTournamentSelect_of_mem_of_le {X α : Type*} {Sf : Set X} {pool : α → X}
    {score₂ : α → ℝ} {a b : α} (ha : pool a ∈ Sf) (hb : pool b ∈ Sf) :
    (score₂ a ≤ score₂ b → imapTournamentSelect Sf pool score₂ a b = b) ∧
      (score₂ b < score₂ a → imapTournamentSelect Sf pool score₂ a b = a) := by
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hab := (feasibilityFirstLe_iff_of_mem ha hb).mpr hle
    rw [imapTournamentSelect_def]; simp only [hab, ↓reduceIte]
  · have hnot := mt (feasibilityFirstLe_iff_of_mem ha hb).mp (not_le.mpr hlt)
    rw [imapTournamentSelect_def]; simp only [hnot, ↓reduceIte]

/-- Pareto-sorting and crowding-distance independence: `imapTournamentSelect` depends solely on
feasibility status and scalar second-pass IMAP scores. -/
theorem imapTournamentSelect_congr {X Y α : Type*} {Sf : Set X} {Sf' : Set Y}
    {pool : α → X} {pool' : α → Y} {score₂ score₂' : α → ℝ} {a b : α}
    (hfeas_a : pool a ∈ Sf ↔ pool' a ∈ Sf') (hfeas_b : pool b ∈ Sf ↔ pool' b ∈ Sf')
    (hscore_a : score₂ a = score₂' a) (hscore_b : score₂ b = score₂' b) :
    imapTournamentSelect Sf pool score₂ a b = imapTournamentSelect Sf' pool' score₂' a b := by
  rw [imapTournamentSelect_def, imapTournamentSelect_def]
  have hiff : feasibilityFirstLe Sf pool score₂ a b ↔ feasibilityFirstLe Sf' pool' score₂' a b := by
    simp only [feasibilityFirstLe_iff, hfeas_a, hfeas_b, hscore_a, hscore_b]
  by_cases h : feasibilityFirstLe Sf pool score₂ a b
  · have h' := hiff.mp h; simp only [h, h', ↓reduceIte]
  · have h' := mt hiff.mpr h; simp only [h, h', ↓reduceIte]

end ImapGaII
end Papers.arxiv_2607_17304
