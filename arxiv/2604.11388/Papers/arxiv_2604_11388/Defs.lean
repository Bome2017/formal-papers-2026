module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Min-Sum Set Cover on
   Parallel Machines", arXiv:2604.11388, https://arxiv.org/abs/2604.11388. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Min-Sum Set Cover on Parallel Machines: Core Definitions

Core mathematical definitions and basic API for the formalization of
Michał Szyfelbein, *Min-Sum Set Cover on Parallel Machines* (`arXiv:2604.11388`,
`main.tex`, Section 2, lines 151–176).

## Main definitions

* `PMSSCInstance`: an instance of Parallel Min-Sum Set Cover (`PMSSC`) on a finite universe
  `elems`, finite family of sets `family`, `m` machines, and positive cost function
  `cost : S → Fin m → ℝ`.
* `IsUnitCost`, `IsIdenticalMachines`, `IsRelatedMachines`, `IsIntCost`: the machine cost regimes
  (unit cost, identical, related via machine speeds, integer costs, and general unrelated).
* `Schedule`, `prefixCost`, `coveringTime`, `scheduleCost`, `IsFeasibleSchedule`: parallel
  schedules, set finish times, element covering times, and min-sum objective.
* `Assignment`, `machineCost`, `assignmentCost`, `assignmentCoverage`, `density`: parallel set
  assignments, makespan cost `|F|`, coverage `cov(F, U')`, and density `Δ(F, U')` for Parallel
  Densest Subfamily (`PDS`).
* `PMCInstance`, `IsFeasiblePMC`, `pmcOpt`: Parallel Maximum Coverage (`PMC`) with per-machine
  budgets `B_j`.
* `PMCLPSol`, `PMCLPSol.obj`: LP relaxation of `PMC` (Section 5.1, lines 309–318).
* `chernoffF`: the multiplicative Chernoff base `f(x) = exp(x) / (1 + x) ^ (1 + x)`.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset

/-! ## Core Problem Instances and Cost Regimes -/

/-- An instance of Parallel Min-Sum Set Cover (`PMSSC`) or Parallel Densest Subfamily (`PDS`)
with universe `elems`, set index type `S`, `m` parallel machines, covering map `sets`, and
positive real processing costs `cost : S → Fin m → ℝ`.

Using `ℝ` costs accommodates integer costs (by casting `ℕ → ℝ`), rational related-machine costs
`c(S) / s(j)`, and normalized costs in `[0, 1]` uniformly. -/
@[ext]
structure PMSSCInstance (U S : Type*) (m : ℕ) where
  /-- The universe `U` of elements to be covered. -/
  elems : Finset U
  /-- The available collection `S` of set indices. -/
  family : Finset S
  /-- The subset of elements covered by each set index. -/
  sets : S → Finset U
  /-- Processing cost `c(s, j)` of executing set `s` on machine `j`. -/
  cost : S → Fin m → ℝ
  /-- Every set index covers a subset of the universe. -/
  sets_subset : ∀ s ∈ family, sets s ⊆ elems
  /-- Processing costs are strictly positive on all sets in the family. -/
  cost_pos : ∀ s ∈ family, ∀ j : Fin m, 0 < cost s j

/-- Unit-cost regime: `c(s, j) = 1` for all sets `s` in the family and machines `j`. -/
def PMSSCInstance.IsUnitCost {U S : Type*} {m : ℕ} (inst : PMSSCInstance U S m) : Prop :=
  ∀ s ∈ inst.family, ∀ j : Fin m, inst.cost s j = 1

/-- Identical-machines regime: `c(s, j) = baseCost s` independent of machine `j`. -/
def PMSSCInstance.IsIdenticalMachines {U S : Type*} {m : ℕ} (inst : PMSSCInstance U S m)
    (baseCost : S → ℝ) : Prop :=
  ∀ s ∈ inst.family, ∀ j : Fin m, inst.cost s j = baseCost s

/-- Related-machines regime: `c(s, j) = baseCost s / speed j` for positive machine speeds
`speed : Fin m → ℝ`.

Note: Section 4.2 (`main.tex:270-283`) uses `f(j)` for the quantity maximized by the fastest
machine (`f(j') = 1`, slow machines `f(j) ≤ κ / m`, rounding down increases cost), i.e., machine
speed `s(j)` (correcting the inverted `f(j) = 1/s(j)` notation on `main.tex:158`). -/
def PMSSCInstance.IsRelatedMachines {U S : Type*} {m : ℕ} (inst : PMSSCInstance U S m)
    (baseCost : S → ℝ) (speed : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 < speed j) ∧
    (∀ s ∈ inst.family, 0 < baseCost s) ∧
    (∀ s ∈ inst.family, ∀ j : Fin m, inst.cost s j = baseCost s / speed j)

/-- Integer-cost regime: every cost `c(s, j)` is a positive integer `≥ 1`. -/
def PMSSCInstance.IsIntCost {U S : Type*} {m : ℕ} (inst : PMSSCInstance U S m) : Prop :=
  ∀ s ∈ inst.family, ∀ j : Fin m, ∃ k : ℕ, 0 < k ∧ inst.cost s j = (k : ℝ)

/-! ## Parallel Assignments and Coverage -/

/-- An assignment of sets from `S` to `m` parallel machines: `F j` is the finite set of sets
assigned to machine `j`. -/
abbrev Assignment (S : Type*) (m : ℕ) := Fin m → Finset S

/-- An assignment `F` is valid for `inst` if every assigned set belongs to `inst.family`. -/
def IsValidAssignment {U S : Type*} {m : ℕ} (inst : PMSSCInstance U S m)
    (F : Assignment S m) : Prop :=
  ∀ j : Fin m, F j ⊆ inst.family

/-- Total processing cost assigned to machine `j` under assignment `F`. -/
def machineCost {S : Type*} {m : ℕ} (cost : S → Fin m → ℝ) (F : Assignment S m) (j : Fin m) : ℝ :=
  ∑ s ∈ F j, cost s j

/-- Makespan cost `|F| = max_{j ∈ [m]} ∑_{s ∈ F(j)} c(s, j)` of an assignment `F` (or `0` if
`m = 0`). -/
noncomputable def assignmentCost {S : Type*} {m : ℕ} (cost : S → Fin m → ℝ)
    (F : Assignment S m) : ℝ :=
  if h : 0 < m then
    (Finset.univ : Finset (Fin m)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (machineCost cost F)
  else 0

/-- Coverage `cov(C, U') = (⋃_{s ∈ C} sets s) ∩ U'` of a collection of sets `C` within `U'`. -/
def familyCoverage {U S : Type*} [DecidableEq U] (sets : S → Finset U) (C : Finset S)
    (U' : Finset U) : Finset U :=
  (C.biUnion sets) ∩ U'

/-- Coverage `cov(F, U') = ⋃_{j ∈ [m]} cov(F(j), U')` of a parallel assignment `F` within `U'`. -/
def assignmentCoverage {U S : Type*} [DecidableEq U] {m : ℕ} (sets : S → Finset U)
    (F : Assignment S m) (U' : Finset U) : Finset U :=
  ((Finset.univ : Finset (Fin m)).biUnion fun j ↦ (F j).biUnion sets) ∩ U'

/-- Density `Δ(F, U') = |cov(F, U')| / |F|` of an assignment `F` with respect to `U'`
(taking value `0` if `|F| = 0`). -/
noncomputable def density {U S : Type*} [DecidableEq U] {m : ℕ} (sets : S → Finset U)
    (cost : S → Fin m → ℝ) (F : Assignment S m) (U' : Finset U) : ℝ :=
  ((assignmentCoverage sets F U').card : ℝ) / assignmentCost cost F

/-- A parallel assignment `F` is nonempty if at least one machine receives a set. -/
def Assignment.Nonempty {S : Type*} {m : ℕ} (F : Assignment S m) : Prop :=
  ∃ j : Fin m, (F j).Nonempty

/-! ## Parallel Schedules and Min-Sum Objective -/

/-- A parallel schedule `σ` assigns to each machine `j : Fin m` an ordered list of sets. -/
abbrev Schedule (S : Type*) (m : ℕ) := Fin m → List S

/-- A schedule is valid for `inst` if every scheduled set belongs to `inst.family`. -/
def IsValidSchedule {U S : Type*} {m : ℕ} (inst : PMSSCInstance U S m)
    (σ : Schedule S m) : Prop :=
  ∀ j : Fin m, ∀ s ∈ σ j, s ∈ inst.family

/-- Prefix cost on machine `j` of the first `pos + 1` sets in `σ j`:
`∑_{r ≤ pos} c((σ j)[r], j)`. -/
def prefixCost {S : Type*} {m : ℕ} (cost : S → Fin m → ℝ) (σ : Schedule S m) (j : Fin m)
    (pos : ℕ) : ℝ :=
  (((σ j).take (pos + 1)).map (fun s ↦ cost s j)).sum

/-- Union of `sets s` over all `s` appearing in a list `l`. -/
def listCoverage {U S : Type*} [DecidableEq U] (sets : S → Finset U) (l : List S) : Finset U :=
  l.foldr (fun s acc ↦ sets s ∪ acc) ∅

/-- Coverage of a schedule `σ` within `U'`: all elements of `U'` covered by some set scheduled
on some machine. -/
def scheduleCoverage {U S : Type*} [DecidableEq U] {m : ℕ} (sets : S → Finset U)
    (σ : Schedule S m) (U' : Finset U) : Finset U :=
  ((Finset.univ : Finset (Fin m)).biUnion fun j ↦ listCoverage sets (σ j)) ∩ U'

/-- A schedule `σ` is feasible for `inst` if it is valid and covers the entire universe. -/
def IsFeasibleSchedule {U S : Type*} [DecidableEq U] {m : ℕ} (inst : PMSSCInstance U S m)
    (σ : Schedule S m) : Prop :=
  IsValidSchedule inst σ ∧ scheduleCoverage inst.sets σ inst.elems = inst.elems

/-- The set of all finish times of occurrences of sets covering element `u` in schedule `σ`. -/
noncomputable def coveringFinishTimes {U S : Type*} [DecidableEq U] {m : ℕ}
    (sets : S → Finset U) (cost : S → Fin m → ℝ) (σ : Schedule S m) (u : U) : Finset ℝ :=
  (Finset.univ : Finset (Fin m)).biUnion fun j ↦
    (Finset.range (σ j).length).biUnion fun pos ↦
      if h : pos < (σ j).length then
        if u ∈ sets ((σ j)[pos]'h) then {prefixCost cost σ j pos} else ∅
      else ∅

/-- Covering time `ct(u)` of element `u` in schedule `σ`: the minimum finish time among all
scheduled sets containing `u` (or `0` if `u` is not covered by `σ`). -/
noncomputable def coveringTime {U S : Type*} [DecidableEq U] {m : ℕ}
    (sets : S → Finset U) (cost : S → Fin m → ℝ) (σ : Schedule S m) (u : U) : ℝ :=
  if h : (coveringFinishTimes sets cost σ u).Nonempty then
    (coveringFinishTimes sets cost σ u).min' h
  else 0

/-- Total cost `cost(σ) = ∑_{u ∈ U} ct(u)` of a schedule `σ`. -/
noncomputable def scheduleCost {U S : Type*} [DecidableEq U] {m : ℕ}
    (inst : PMSSCInstance U S m) (σ : Schedule S m) : ℝ :=
  ∑ u ∈ inst.elems, coveringTime inst.sets inst.cost σ u

/-- The assignment of all sets in schedule `σ` whose finish time is at most `t` (`σ[... t]`). -/
noncomputable def schedulePrefixLe {S : Type*} [DecidableEq S] {m : ℕ}
    (cost : S → Fin m → ℝ) (σ : Schedule S m) (t : ℝ) : Assignment S m :=
  fun j ↦
    ((Finset.range (σ j).length).filter fun pos ↦ prefixCost cost σ j pos ≤ t).biUnion fun pos ↦
      if h : pos < (σ j).length then {(σ j)[pos]'h} else ∅

/-- The assignment of all sets in schedule `σ` whose finish time is strictly less than `t`
(`σ[... < t]`). -/
noncomputable def schedulePrefixLt {S : Type*} [DecidableEq S] {m : ℕ}
    (cost : S → Fin m → ℝ) (σ : Schedule S m) (t : ℝ) : Assignment S m :=
  fun j ↦
    ((Finset.range (σ j).length).filter fun pos ↦ prefixCost cost σ j pos < t).biUnion fun pos ↦
      if h : pos < (σ j).length then {(σ j)[pos]'h} else ∅

/-! ## Parallel Maximum Coverage (PMC) and LP Relaxation -/

/-- An instance of Parallel Maximum Coverage (`PMC`, `main.tex:163`): universe `elems`, family
`family`, `m` machines, nonnegative costs `cost : S → Fin m → ℝ`, and positive per-machine budgets
`budget : Fin m → ℝ`. -/
@[ext]
structure PMCInstance (U S : Type*) (m : ℕ) where
  /-- The universe of elements. -/
  elems : Finset U
  /-- The collection of available set indices. -/
  family : Finset S
  /-- Elements covered by each set index. -/
  sets : S → Finset U
  /-- Cost `c(s, j)` of assigning set `s` to machine `j`. -/
  cost : S → Fin m → ℝ
  /-- Budget `B_j` of machine `j`. -/
  budget : Fin m → ℝ
  /-- Every set index covers a subset of the universe. -/
  sets_subset : ∀ s ∈ family, sets s ⊆ elems
  /-- Costs are nonnegative. -/
  cost_nonneg : ∀ s ∈ family, ∀ j : Fin m, 0 ≤ cost s j
  /-- Budgets are strictly positive. -/
  budget_pos : ∀ j : Fin m, 0 < budget j

/-- An assignment `F` is feasible for a `PMC` instance with budget slack factor `β` if every set
comes from `inst.family` and `∑_{s ∈ F(j)} c(s, j) ≤ β * B_j` for every machine `j`. -/
def IsFeasiblePMC {U S : Type*} {m : ℕ} (inst : PMCInstance U S m) (β : ℝ)
    (F : Assignment S m) : Prop :=
  (∀ j : Fin m, F j ⊆ inst.family) ∧
    (∀ j : Fin m, machineCost inst.cost F j ≤ β * inst.budget j)

/-- Exact (`β = 1`) optimal coverage value `OPT` of a `PMC` instance. -/
noncomputable def pmcOpt {U S : Type*} [DecidableEq U] {m : ℕ}
    (inst : PMCInstance U S m) : ℕ :=
  sSup { k : ℕ | ∃ F : Assignment S m, IsFeasiblePMC inst 1 F ∧
    k = (assignmentCoverage inst.sets F inst.elems).card }

/-- A feasible solution `(x, y)` to the LP relaxation of `PMC` (`main.tex:312-318`). -/
@[ext]
structure PMCLPSol {U S : Type*} [DecidableEq U] {m : ℕ} (inst : PMCInstance U S m) where
  /-- Fractional assignment variable `x_{s, j} ∈ [0, 1]`. -/
  x : S → Fin m → ℝ
  /-- Fractional coverage variable `y_u ∈ [0, 1]`. -/
  y : U → ℝ
  /-- `0 ≤ x_{s, j}` for all `s, j`. -/
  x_nonneg : ∀ s j, 0 ≤ x s j
  /-- `x_{s, j} ≤ 1` for all `s, j`. -/
  x_le_one : ∀ s j, x s j ≤ 1
  /-- `x_{s, j} = 0` outside `inst.family`. -/
  x_zero_outside : ∀ s ∉ inst.family, ∀ j, x s j = 0
  /-- `0 ≤ y_u` for all `u`. -/
  y_nonneg : ∀ u, 0 ≤ y u
  /-- `y_u ≤ 1` for all `u`. -/
  y_le_one : ∀ u, y u ≤ 1
  /-- Coverage constraint: `y_u ≤ ∑_{s ∈ family, u ∈ sets s} ∑_j x_{s, j}`. -/
  cov_le : ∀ u ∈ inst.elems,
    y u ≤ ∑ s ∈ inst.family.filter (fun s ↦ u ∈ inst.sets s), ∑ j : Fin m, x s j
  /-- Budget constraint: `∑_{s ∈ family} c(s, j) * x_{s, j} ≤ B_j`. -/
  budget_le : ∀ j : Fin m, ∑ s ∈ inst.family, inst.cost s j * x s j ≤ inst.budget j

/-- A `PMCLPSol` is preprocessed if no fractional weight is placed on sets exceeding a machine's
budget (`c(s, j) > B_j → x_{s, j} = 0`), a lossless constraint for the integral problem. -/
def PMCLPSol.IsPreprocessed {U S : Type*} [DecidableEq U] {m : ℕ} {inst : PMCInstance U S m}
    (sol : PMCLPSol inst) : Prop :=
  ∀ s ∈ inst.family, ∀ j : Fin m, inst.budget j < inst.cost s j → sol.x s j = 0

/-- Objective value `∑_{u ∈ U} y_u` of a `PMC` LP relaxation solution. -/
def PMCLPSol.obj {U S : Type*} [DecidableEq U] {m : ℕ} {inst : PMCInstance U S m}
    (sol : PMCLPSol inst) : ℝ :=
  ∑ u ∈ inst.elems, sol.y u

/-- The multiplicative Chernoff base function `f(x) = exp(x) / (1 + x)^(1 + x)` (`main.tex:323`). -/
noncomputable def chernoffF (x : ℝ) : ℝ :=
  Real.exp x / (1 + x) ^ (1 + x)

/-! ## Basic API Lemmas -/

section BasicAPI

variable {U S : Type*} {m : ℕ}

theorem isValidAssignment_iff {inst : PMSSCInstance U S m} {F : Assignment S m} :
    IsValidAssignment inst F ↔ ∀ j : Fin m, F j ⊆ inst.family := by rfl

theorem isUnitCost_iff {inst : PMSSCInstance U S m} :
    inst.IsUnitCost ↔ ∀ s ∈ inst.family, ∀ j : Fin m, inst.cost s j = 1 := by rfl

theorem isIdenticalMachines_iff {inst : PMSSCInstance U S m} {baseCost : S → ℝ} :
    inst.IsIdenticalMachines baseCost ↔
      ∀ s ∈ inst.family, ∀ j : Fin m, inst.cost s j = baseCost s := by rfl

theorem isRelatedMachines_iff {inst : PMSSCInstance U S m} {baseCost : S → ℝ}
    {speed : Fin m → ℝ} :
    inst.IsRelatedMachines baseCost speed ↔
      (∀ j : Fin m, 0 < speed j) ∧
        (∀ s ∈ inst.family, 0 < baseCost s) ∧
        (∀ s ∈ inst.family, ∀ j : Fin m, inst.cost s j = baseCost s / speed j) := by rfl

theorem isIntCost_iff {inst : PMSSCInstance U S m} :
    inst.IsIntCost ↔
      ∀ s ∈ inst.family, ∀ j : Fin m, ∃ k : ℕ, 0 < k ∧ inst.cost s j = (k : ℝ) := by rfl

theorem familyCoverage_empty [DecidableEq U] (sets : S → Finset U) (U' : Finset U) :
    familyCoverage sets ∅ U' = ∅ := by
  ext u
  simp [familyCoverage]

theorem sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a :=
        Finset.sum_nonneg fun a ha ↦ hf i (Finset.mem_insert_self i s) a (Finset.mem_inter.mp ha).1
      linarith
    have ih' := ih fun j hj a ha ↦ hf j (Finset.mem_insert_of_mem hj) a ha
    linarith

theorem assignment_nonempty_iff {F : Assignment S m} :
    F.Nonempty ↔ ∃ j : Fin m, (F j).Nonempty := by rfl

theorem isValidSchedule_iff {inst : PMSSCInstance U S m} {σ : Schedule S m} :
    IsValidSchedule inst σ ↔ ∀ j : Fin m, ∀ s ∈ σ j, s ∈ inst.family := by rfl

theorem isFeasibleSchedule_iff [DecidableEq U] {inst : PMSSCInstance U S m} {σ : Schedule S m} :
    IsFeasibleSchedule inst σ ↔
      IsValidSchedule inst σ ∧ scheduleCoverage inst.sets σ inst.elems = inst.elems := by rfl

theorem isFeasiblePMC_iff {inst : PMCInstance U S m} {β : ℝ} {F : Assignment S m} :
    IsFeasiblePMC inst β F ↔
      (∀ j : Fin m, F j ⊆ inst.family) ∧
        (∀ j : Fin m, machineCost inst.cost F j ≤ β * inst.budget j) := by rfl

theorem machineCost_eq_sum (cost : S → Fin m → ℝ) (F : Assignment S m) (j : Fin m) :
    machineCost cost F j = ∑ s ∈ F j, cost s j := by rfl

theorem density_eq_div [DecidableEq U] (sets : S → Finset U) (cost : S → Fin m → ℝ)
    (F : Assignment S m) (U' : Finset U) :
    density sets cost F U' =
      ((assignmentCoverage sets F U').card : ℝ) / assignmentCost cost F := by rfl

theorem scheduleCost_eq_sum [DecidableEq U] (inst : PMSSCInstance U S m) (σ : Schedule S m) :
    scheduleCost inst σ = ∑ u ∈ inst.elems, coveringTime inst.sets inst.cost σ u := by rfl

theorem prefixCost_eq_sum (cost : S → Fin m → ℝ) (σ : Schedule S m) (j : Fin m) (pos : ℕ) :
    prefixCost cost σ j pos = (((σ j).take (pos + 1)).map (fun s ↦ cost s j)).sum := by rfl

theorem chernoffF_eq_div (x : ℝ) :
    chernoffF x = Real.exp x / (1 + x) ^ (1 + x) := by rfl

theorem lpObj_eq_sum [DecidableEq U] {inst : PMCInstance U S m} (sol : PMCLPSol inst) :
    sol.obj = ∑ u ∈ inst.elems, sol.y u := by rfl

theorem isPreprocessed_iff [DecidableEq U] {inst : PMCInstance U S m} {sol : PMCLPSol inst} :
    sol.IsPreprocessed ↔
      ∀ s ∈ inst.family, ∀ j : Fin m, inst.budget j < inst.cost s j → sol.x s j = 0 := by rfl

theorem mem_coveringFinishTimes [DecidableEq U] {sets : S → Finset U} {cost : S → Fin m → ℝ}
    {σ : Schedule S m} {u : U} {t : ℝ} :
    t ∈ coveringFinishTimes sets cost σ u ↔
      ∃ (j : Fin m) (pos : ℕ) (h : pos < (σ j).length),
        u ∈ sets ((σ j)[pos]'h) ∧ t = prefixCost cost σ j pos := by
  unfold coveringFinishTimes
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨j, pos, hpos, hmem⟩
    rw [dite_eq_left hpos] at hmem
    split_ifs at hmem with hu
    · exact ⟨j, pos, hpos, hu, Finset.mem_singleton.mp hmem⟩
    · exact (Finset.notMem_empty _ hmem).elim
  · rintro ⟨j, pos, hpos, hu, rfl⟩
    exact ⟨j, pos, hpos, by simp [hpos, hu]⟩

theorem coveringTime_le_prefixCost [DecidableEq U] {sets : S → Finset U} {cost : S → Fin m → ℝ}
    {σ : Schedule S m} {j : Fin m} {pos : ℕ} (hpos : pos < (σ j).length) {u : U}
    (hu : u ∈ sets ((σ j)[pos]'hpos)) :
    coveringTime sets cost σ u ≤ prefixCost cost σ j pos := by
  have hmem : prefixCost cost σ j pos ∈ coveringFinishTimes sets cost σ u :=
    mem_coveringFinishTimes.mpr ⟨j, pos, hpos, hu, rfl⟩
  have hne : (coveringFinishTimes sets cost σ u).Nonempty := ⟨_, hmem⟩
  unfold coveringTime
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ hmem

theorem coveringTime_mem_finishTimes [DecidableEq U] {sets : S → Finset U}
    {cost : S → Fin m → ℝ} {σ : Schedule S m} {u : U}
    (hne : (coveringFinishTimes sets cost σ u).Nonempty) :
    coveringTime sets cost σ u ∈ coveringFinishTimes sets cost σ u := by
  unfold coveringTime
  rw [dite_eq_left hne]
  exact Finset.min'_mem _ hne

theorem coveringTime_nonneg [DecidableEq U] {sets : S → Finset U} {cost : S → Fin m → ℝ}
    {σ : Schedule S m} (hnonneg : ∀ j, ∀ s ∈ σ j, 0 ≤ cost s j) (u : U) :
    0 ≤ coveringTime sets cost σ u := by
  unfold coveringTime
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    rw [mem_coveringFinishTimes] at hmem
    obtain ⟨j, pos, -, -, hEq⟩ := hmem
    rw [hEq, prefixCost_eq_sum]
    exact List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
      exact hnonneg j s (List.mem_of_mem_take hs)
  · exact le_rfl

theorem mem_schedulePrefixLe [DecidableEq S] {cost : S → Fin m → ℝ} {σ : Schedule S m}
    {t : ℝ} {j : Fin m} {s : S} :
    s ∈ schedulePrefixLe cost σ t j ↔
      ∃ (pos : ℕ) (h : pos < (σ j).length),
        prefixCost cost σ j pos ≤ t ∧ (σ j)[pos]'h = s := by
  unfold schedulePrefixLe
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨pos, ⟨hpos, hle⟩, hs⟩
    rw [dite_eq_left hpos, Finset.mem_singleton] at hs
    exact ⟨pos, hpos, hle, hs.symm⟩
  · rintro ⟨pos, hpos, hle, rfl⟩
    exact ⟨pos, ⟨hpos, hle⟩, by simp [hpos]⟩

theorem mem_schedulePrefixLt [DecidableEq S] {cost : S → Fin m → ℝ} {σ : Schedule S m}
    {t : ℝ} {j : Fin m} {s : S} :
    s ∈ schedulePrefixLt cost σ t j ↔
      ∃ (pos : ℕ) (h : pos < (σ j).length),
        prefixCost cost σ j pos < t ∧ (σ j)[pos]'h = s := by
  unfold schedulePrefixLt
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨pos, ⟨hpos, hlt⟩, hs⟩
    rw [dite_eq_left hpos, Finset.mem_singleton] at hs
    exact ⟨pos, hpos, hlt, hs.symm⟩
  · rintro ⟨pos, hpos, hlt, rfl⟩
    exact ⟨pos, ⟨hpos, hlt⟩, by simp [hpos]⟩

theorem machineCost_nonneg {cost : S → Fin m → ℝ} {F : Assignment S m}
    (hcost : ∀ j, ∀ s ∈ F j, 0 ≤ cost s j) (j : Fin m) :
    0 ≤ machineCost cost F j :=
  Finset.sum_nonneg fun s hs ↦ hcost j s hs

theorem machineCost_le_assignmentCost (cost : S → Fin m → ℝ) (F : Assignment S m) (j : Fin m) :
    machineCost cost F j ≤ assignmentCost cost F := by
  have hm : 0 < m := j.pos
  unfold assignmentCost
  rw [dite_eq_left hm]
  exact Finset.le_sup' (machineCost cost F) (Finset.mem_univ j)

theorem assignmentCost_le_iff {cost : S → Fin m → ℝ} {F : Assignment S m} {B : ℝ}
    (hm : 0 < m) :
    assignmentCost cost F ≤ B ↔ ∀ j : Fin m, machineCost cost F j ≤ B := by
  unfold assignmentCost
  rw [dite_eq_left hm, Finset.sup'_le_iff]
  simp

theorem assignmentCost_nonneg {cost : S → Fin m → ℝ} {F : Assignment S m}
    (hcost : ∀ j, ∀ s ∈ F j, 0 ≤ cost s j) :
    0 ≤ assignmentCost cost F := by
  by_cases hm : 0 < m
  · exact (machineCost_nonneg hcost ⟨0, hm⟩).trans
      (machineCost_le_assignmentCost cost F ⟨0, hm⟩)
  · simp [assignmentCost, hm]

theorem assignmentCost_pos {cost : S → Fin m → ℝ} {F : Assignment S m}
    (hcost : ∀ j, ∀ s ∈ F j, 0 < cost s j) (hne : F.Nonempty) :
    0 < assignmentCost cost F := by
  obtain ⟨j, s, hs⟩ := hne
  have h1 : 0 < machineCost cost F j :=
    Finset.sum_pos (fun s' hs' ↦ hcost j s' hs') ⟨s, hs⟩
  exact h1.trans_le (machineCost_le_assignmentCost cost F j)

theorem exists_machineCost_eq_assignmentCost (cost : S → Fin m → ℝ) (F : Assignment S m)
    (hm : 0 < m) :
    ∃ j : Fin m, machineCost cost F j = assignmentCost cost F := by
  unfold assignmentCost
  rw [dite_eq_left hm]
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin m)))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (machineCost cost F)
  exact ⟨j, hj.symm⟩

theorem assignmentCoverage_subset [DecidableEq U] (sets : S → Finset U) (F : Assignment S m)
    (U' : Finset U) :
    assignmentCoverage sets F U' ⊆ U' :=
  Finset.inter_subset_right

theorem mem_assignmentCoverage [DecidableEq U] {sets : S → Finset U} {F : Assignment S m}
    {U' : Finset U} {u : U} :
    u ∈ assignmentCoverage sets F U' ↔ (∃ j : Fin m, ∃ s ∈ F j, u ∈ sets s) ∧ u ∈ U' := by
  simp [assignmentCoverage]

theorem mem_familyCoverage [DecidableEq U] {sets : S → Finset U} {C : Finset S}
    {U' : Finset U} {u : U} :
    u ∈ familyCoverage sets C U' ↔ (∃ s ∈ C, u ∈ sets s) ∧ u ∈ U' := by
  simp [familyCoverage]

theorem mem_listCoverage [DecidableEq U] {sets : S → Finset U} {l : List S} {u : U} :
    u ∈ listCoverage sets l ↔ ∃ s ∈ l, u ∈ sets s := by
  induction l with
  | nil => simp [listCoverage]
  | cons a tl ih =>
    simp only [listCoverage, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

theorem mem_scheduleCoverage [DecidableEq U] {sets : S → Finset U} {σ : Schedule S m}
    {U' : Finset U} {u : U} :
    u ∈ scheduleCoverage sets σ U' ↔ (∃ j : Fin m, ∃ s ∈ σ j, u ∈ sets s) ∧ u ∈ U' := by
  simp [scheduleCoverage, mem_listCoverage]

theorem density_nonneg [DecidableEq U] {sets : S → Finset U} {cost : S → Fin m → ℝ}
    {F : Assignment S m} {U' : Finset U} (hcost : ∀ j, ∀ s ∈ F j, 0 ≤ cost s j) :
    0 ≤ density sets cost F U' :=
  div_nonneg (Nat.cast_nonneg _) (assignmentCost_nonneg hcost)

theorem assignmentCoverage_eq_empty_of_empty [DecidableEq U] (sets : S → Finset U)
    (F : Assignment S m) (U' : Finset U) (h : ∀ j, F j = ∅) :
    assignmentCoverage sets F U' = ∅ := by
  ext u
  simp [mem_assignmentCoverage, h]

theorem assignmentCost_mono {cost : S → Fin m → ℝ} {F₁ F₂ : Assignment S m}
    (hsub : ∀ j, F₁ j ⊆ F₂ j) (hcost : ∀ j, ∀ s ∈ F₂ j, 0 ≤ cost s j) :
    assignmentCost cost F₁ ≤ assignmentCost cost F₂ := by
  by_cases hm : 0 < m
  · rw [assignmentCost_le_iff hm]
    intro j
    calc machineCost cost F₁ j
        ≤ machineCost cost F₂ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (hsub j) fun s hs _ ↦ hcost j s hs
      _ ≤ assignmentCost cost F₂ := machineCost_le_assignmentCost cost F₂ j
  · simp [assignmentCost, hm]

theorem chernoffF_pos {x : ℝ} (hx : 0 < x) : 0 < chernoffF x := by
  unfold chernoffF
  have h1 : 0 < 1 + x := by linarith
  exact div_pos (Real.exp_pos x) (Real.rpow_pos_of_pos h1 (1 + x))

theorem chernoffF_eq_exp {x : ℝ} (hx : 0 < x) :
    chernoffF x = Real.exp (x - (1 + x) * Real.log (1 + x)) := by
  have h1 : 0 < 1 + x := by linarith
  unfold chernoffF
  rw [Real.rpow_def_of_pos h1, ← Real.exp_sub, mul_comm (Real.log (1 + x)) (1 + x)]

theorem chernoffF_lt_one {x : ℝ} (hx : 0 < x) : chernoffF x < 1 := by
  rw [chernoffF_eq_exp hx, Real.exp_lt_one_iff]
  have h1 : 0 < 1 + x := by linarith
  have hne : (1 : ℝ) / (1 + x) ≠ 1 := by
    intro heq
    have : (1 : ℝ) = 1 + x := by
      have := (div_eq_iff h1.ne').mp heq
      linarith
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (div_pos one_pos h1) hne
  rw [Real.log_div one_ne_zero h1.ne', Real.log_one, zero_sub] at hlog
  have hlog' : x / (1 + x) < Real.log (1 + x) := by
    have : 1 / (1 + x) - 1 = -(x / (1 + x)) := by
      field_simp [h1.ne']
      ring
    linarith
  have hmul := mul_lt_mul_of_pos_left hlog' h1
  rw [mul_div_cancel₀ x h1.ne'] at hmul
  linarith

private theorem bddAbove_pmcCoverages [DecidableEq U] (inst : PMCInstance U S m) :
    BddAbove { k : ℕ | ∃ F : Assignment S m, IsFeasiblePMC inst 1 F ∧
      k = (assignmentCoverage inst.sets F inst.elems).card } := by
  refine ⟨inst.elems.card, ?_⟩
  rintro k ⟨F, -, rfl⟩
  exact Finset.card_le_card (assignmentCoverage_subset inst.sets F inst.elems)

private theorem nonempty_pmcCoverages [DecidableEq U] (inst : PMCInstance U S m) :
    { k : ℕ | ∃ F : Assignment S m, IsFeasiblePMC inst 1 F ∧
      k = (assignmentCoverage inst.sets F inst.elems).card }.Nonempty := by
  refine ⟨0, fun _ ↦ ∅, ⟨fun _ ↦ Finset.empty_subset _, fun j ↦ ?_⟩, ?_⟩
  · simp [machineCost, (inst.budget_pos j).le]
  · simp [assignmentCoverage_eq_empty_of_empty]

theorem le_pmcOpt [DecidableEq U] {inst : PMCInstance U S m}
    {F : Assignment S m} (hF : IsFeasiblePMC inst 1 F) :
    (assignmentCoverage inst.sets F inst.elems).card ≤ pmcOpt inst :=
  le_csSup (bddAbove_pmcCoverages inst) ⟨F, hF, rfl⟩

theorem exists_pmcOpt_assignment [DecidableEq U] (inst : PMCInstance U S m) :
    ∃ F : Assignment S m, IsFeasiblePMC inst 1 F ∧
      (assignmentCoverage inst.sets F inst.elems).card = pmcOpt inst := by
  obtain ⟨F, hF, heq⟩ :=
    Nat.sSup_mem (nonempty_pmcCoverages inst) (bddAbove_pmcCoverages inst)
  exact ⟨F, hF, heq.symm⟩

end BasicAPI

end Papers.arxiv_2604_11388
