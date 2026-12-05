module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Vyacheslav Kungurtsev,
   "Multistage Stochastic Programming for Rare Event Risk Mitigation in Power Systems
   Management", arXiv:2603.04734 (v2), https://arxiv.org/abs/2603.04734v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Process.Filtration

/-!
# Problem Formulation for Multistage Coal-Backup Power System Control

Formalization of the multistage chance-constrained stochastic programming model for power
system management with intermittent wind generation and a backup coal-fired plant.

## Main declarations

- `CoalState`, `CoalState.toIndex`, `CoalState.ofIndex`, `CoalState.equivFin4`,
  `CoalState.indicator`, `CoalState.CanStep`, `IsValidCoalTrajectory`: coal plant operational
  states, one-hot indicators, and stage-to-stage physical transitions.
- `IsBinaryPlan`, `SatisfiesSingleState`, `SatisfiesTemporalConstraints`, `IsFeasiblePlan`,
  `isFeasiblePlan_iff_exists_isValidCoalTrajectory`, `operating_succ_implies_starting_or_operating`,
  `idle_succ_implies_idle_or_stopping`: linear binary formulation of coal plant trajectories and
  one-stage startup/shutdown lead-time properties.
- `coalPower`, `stageCost`, `IsNonAnticipative`, `SatisfiesPowerConstraintAt`,
  `SatisfiesChanceConstraint`, `satisfiesChanceConstraint_iff_isMeasureJCCFeasible`,
  `IsStochasticFeasiblePolicy`, `expectedTotalCost`: dispatch power, stage operational cost,
  non-anticipativity, joint chance constraint, and stochastic feasibility.
- `not_satisfiesChanceConstraint_of_capacity_shortfall`,
  `alwaysOperateFromStart_satisfiesPowerConstraint`, `not_satisfiesChanceConstraint_of_idle_start`:
  capacity necessity, capacity sufficiency, and preemptive-startup necessity.
- `witnessMeasure`, `witnessFiltration`, `witnessDemand`, `witnessWind`, `witnessPolicy`,
  `witnessPolicy_isStochasticFeasible`: explicit 5-stage filtered probability space witness on
  `Fin 5 → Bool`.

## Source correspondence

Anchored to `main_withbib.tex` (`arXiv:2603.04734v2`),
Section 2:
- Eq. (1a)–(1c)
  (`\label{equ:optim_problem_objective}`–`\label{equ:optim_problem_constraint_power}`):
  `expectedTotalCost`, `IsNonAnticipative`, `SatisfiesPowerConstraintAt`,
  `SatisfiesChanceConstraint`, `IsStochasticFeasiblePolicy`.
- Eq. (1d)–(1i): `IsBinaryPlan`, `SatisfiesSingleState`, `SatisfiesTemporalConstraints`,
  `IsFeasiblePlan`, `isFeasiblePlan_iff_exists_isValidCoalTrajectory`.
- Eq. (2): `coalPower`, `stageCost`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_04734

/-! ### Coal plant operational states and indicator vectors -/

/-- Operational state of the backup coal plant at a single stage, corresponding to the four
discrete modes: idle (`0`), starting (`1`), operating (`2`), and stopping (`3`). -/
inductive CoalState
  | idle
  | starting
  | operating
  | stopping
  deriving DecidableEq, Repr

namespace CoalState

/-- Map each `CoalState` to its coordinate index in `Fin 4`. -/
@[expose] def toIndex : CoalState → Fin 4
  | idle => 0
  | starting => 1
  | operating => 2
  | stopping => 3

@[simp] theorem toIndex_idle : toIndex idle = 0 := rfl
@[simp] theorem toIndex_starting : toIndex starting = 1 := rfl
@[simp] theorem toIndex_operating : toIndex operating = 2 := rfl
@[simp] theorem toIndex_stopping : toIndex stopping = 3 := rfl

/-- Recover a `CoalState` from its coordinate index in `Fin 4`. -/
@[expose] def ofIndex : Fin 4 → CoalState
  | ⟨0, _⟩ => idle
  | ⟨1, _⟩ => starting
  | ⟨2, _⟩ => operating
  | ⟨3, _⟩ => stopping

@[simp] theorem ofIndex_zero : ofIndex 0 = idle := rfl
@[simp] theorem ofIndex_one : ofIndex 1 = starting := rfl
@[simp] theorem ofIndex_two : ofIndex 2 = operating := rfl
@[simp] theorem ofIndex_three : ofIndex 3 = stopping := rfl

@[simp] theorem ofIndex_toIndex (s : CoalState) : ofIndex (toIndex s) = s := by
  cases s <;> rfl

@[simp] theorem toIndex_ofIndex (i : Fin 4) : toIndex (ofIndex i) = i := by
  fin_cases i <;> rfl

/-- Equivalence between `CoalState` and `Fin 4`. -/
@[expose] def equivFin4 : CoalState ≃ Fin 4 where
  toFun := toIndex
  invFun := ofIndex
  left_inv := ofIndex_toIndex
  right_inv := toIndex_ofIndex

instance : Fintype CoalState := Fintype.ofEquiv (Fin 4) equivFin4.symm

@[simp] theorem equivFin4_apply (s : CoalState) : equivFin4 s = s.toIndex := rfl
@[simp] theorem equivFin4_symm_apply (i : Fin 4) : equivFin4.symm i = ofIndex i := rfl

theorem toIndex_injective : Function.Injective toIndex := equivFin4.injective

/-- One-hot indicator vector in `Fin 4 → ℝ` associated with a `CoalState`. -/
@[expose] def indicator (s : CoalState) : Fin 4 → ℝ := fun i ↦ if i = s.toIndex then 1 else 0

theorem indicator_def (s : CoalState) :
    s.indicator = fun i ↦ if i = s.toIndex then 1 else 0 := rfl

@[simp, grind =] theorem indicator_apply (s : CoalState) (i : Fin 4) :
    s.indicator i = if i = s.toIndex then 1 else 0 := rfl

/-- `CoalState.indicator` evaluates to `1` at `s.toIndex`. -/
theorem indicator_self (s : CoalState) : s.indicator s.toIndex = 1 := by
  simp [indicator_apply]

theorem indicator_ne {s : CoalState} {i : Fin 4} (h : i ≠ s.toIndex) : s.indicator i = 0 := by
  simp [indicator_apply, h]

/-- `CoalState.indicator` is always nonnegative. -/
theorem indicator_nonneg (s : CoalState) (i : Fin 4) : 0 ≤ s.indicator i := by
  rw [indicator_apply]
  split_ifs <;> norm_num

/-- `CoalState.indicator` is always at most `1`. -/
theorem indicator_le_one (s : CoalState) (i : Fin 4) : s.indicator i ≤ 1 := by
  rw [indicator_apply]
  split_ifs <;> norm_num

/-- Every coordinate of `CoalState.indicator` is `0` or `1`. -/
theorem indicator_binary (s : CoalState) (i : Fin 4) :
    s.indicator i = 0 ∨ s.indicator i = 1 := by
  rw [indicator_apply]
  split_ifs <;> simp

/-- The coordinates of `CoalState.indicator` sum to `1`. -/
theorem sum_indicator_eq_one (s : CoalState) : ∑ i : Fin 4, s.indicator i = 1 := by
  cases s <;> simp [Fin.sum_univ_four]

theorem indicator_eq_one_iff (s : CoalState) (i : Fin 4) :
    s.indicator i = 1 ↔ i = s.toIndex := by
  rw [indicator_apply]
  split_ifs with h <;> simp [h]

theorem indicator_eq_zero_iff (s : CoalState) (i : Fin 4) :
    s.indicator i = 0 ↔ i ≠ s.toIndex := by
  rw [indicator_apply]
  split_ifs with h <;> simp [h]

/-- `CoalState.indicator` is injective on `CoalState`. -/
theorem indicator_injective : Function.Injective indicator := by
  intro s₁ s₂ h
  have h1 : s₁.indicator s₁.toIndex = s₂.indicator s₁.toIndex := congrFun h s₁.toIndex
  symm at h1
  rw [indicator_self, indicator_eq_one_iff] at h1
  exact toIndex_injective h1

/-- Physical one-stage transition relation for the coal plant: `idle` or `stopping` may transition
to `idle` or `starting`; `starting` or `operating` may transition to `operating` or `stopping`. -/
def CanStep : CoalState → CoalState → Prop
  | idle, idle | idle, starting | stopping, idle | stopping, starting => True
  | starting, operating | starting, stopping | operating, operating | operating, stopping => True
  | _, _ => False

theorem canStep_def (s t : CoalState) :
    CanStep s t ↔
      ((s = idle ∨ s = stopping) ∧ (t = idle ∨ t = starting)) ∨
        ((s = starting ∨ s = operating) ∧ (t = operating ∨ t = stopping)) := by
  cases s <;> cases t <;> simp [CanStep]

@[simp, grind =] theorem canStep_iff (s t : CoalState) :
    CanStep s t ↔
      ((s = idle ∨ s = stopping) ∧ (t = idle ∨ t = starting)) ∨
        ((s = starting ∨ s = operating) ∧ (t = operating ∨ t = stopping)) :=
  canStep_def s t

instance (s t : CoalState) : Decidable (CanStep s t) :=
  decidable_of_iff _ (canStep_iff s t).symm

end CoalState

/-- A coal-state trajectory `κ : Fin H → CoalState` is physically valid if every consecutive
pair of stages satisfies `CoalState.CanStep`. -/
def IsValidCoalTrajectory {H : ℕ} (κ : Fin H → CoalState) : Prop :=
  ∀ (h : ℕ) (h1 : h + 1 < H),
    CoalState.CanStep (κ ⟨h, Nat.lt_of_succ_lt h1⟩) (κ ⟨h + 1, h1⟩)

theorem isValidCoalTrajectory_def {H : ℕ} (κ : Fin H → CoalState) :
    IsValidCoalTrajectory κ ↔
      ∀ (h : ℕ) (h1 : h + 1 < H),
        CoalState.CanStep (κ ⟨h, Nat.lt_of_succ_lt h1⟩) (κ ⟨h + 1, h1⟩) :=
  Iff.rfl

@[simp, grind =] theorem isValidCoalTrajectory_iff {H : ℕ} (κ : Fin H → CoalState) :
    IsValidCoalTrajectory κ ↔
      ∀ (h : ℕ) (h1 : h + 1 < H),
        CoalState.CanStep (κ ⟨h, Nat.lt_of_succ_lt h1⟩) (κ ⟨h + 1, h1⟩) :=
  Iff.rfl

/-! ### Binary, single-state, and linear temporal constraints -/

/-- Binary constraint: each decision coordinate `x h j` lies in `{0, 1}`. -/
@[expose] def IsBinaryPlan {H : ℕ} (x : Fin H → Fin 4 → ℝ) : Prop :=
  ∀ (h : Fin H) (j : Fin 4), x h j = 0 ∨ x h j = 1

theorem isBinaryPlan_def {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    IsBinaryPlan x ↔ ∀ (h : Fin H) (j : Fin 4), x h j = 0 ∨ x h j = 1 :=
  Iff.rfl

@[simp, grind =] theorem isBinaryPlan_iff {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    IsBinaryPlan x ↔ ∀ (h : Fin H) (j : Fin 4), x h j = 0 ∨ x h j = 1 :=
  Iff.rfl

/-- Single-state constraint: at each stage `h`, the four state indicators sum to `1`. -/
@[expose] def SatisfiesSingleState {H : ℕ} (x : Fin H → Fin 4 → ℝ) : Prop :=
  ∀ h : Fin H, ∑ j : Fin 4, x h j = 1

theorem satisfiesSingleState_def {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    SatisfiesSingleState x ↔ ∀ h : Fin H, ∑ j : Fin 4, x h j = 1 :=
  Iff.rfl

@[simp, grind =] theorem satisfiesSingleState_iff {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    SatisfiesSingleState x ↔ ∀ h : Fin H, ∑ j : Fin 4, x h j = 1 :=
  Iff.rfl

/-- Linear temporal constraints enforcing physical stage-to-stage transitions across
consecutive stages `h` and `h + 1`. -/
@[expose] def SatisfiesTemporalConstraints {H : ℕ} (x : Fin H → Fin 4 → ℝ) : Prop :=
  ∀ (h : ℕ) (h1 : h + 1 < H),
    let h0 : h < H := Nat.lt_of_succ_lt h1
    x ⟨h, h0⟩ 0 ≤ x ⟨h + 1, h1⟩ 0 + x ⟨h + 1, h1⟩ 1 ∧
      x ⟨h, h0⟩ 1 ≤ x ⟨h + 1, h1⟩ 2 + x ⟨h + 1, h1⟩ 3 ∧
      x ⟨h, h0⟩ 2 ≤ x ⟨h + 1, h1⟩ 2 + x ⟨h + 1, h1⟩ 3 ∧
      x ⟨h, h0⟩ 3 ≤ x ⟨h + 1, h1⟩ 0 + x ⟨h + 1, h1⟩ 1

theorem satisfiesTemporalConstraints_def {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    SatisfiesTemporalConstraints x ↔
      ∀ (h : ℕ) (h1 : h + 1 < H),
        let h0 : h < H := Nat.lt_of_succ_lt h1
        x ⟨h, h0⟩ 0 ≤ x ⟨h + 1, h1⟩ 0 + x ⟨h + 1, h1⟩ 1 ∧
          x ⟨h, h0⟩ 1 ≤ x ⟨h + 1, h1⟩ 2 + x ⟨h + 1, h1⟩ 3 ∧
          x ⟨h, h0⟩ 2 ≤ x ⟨h + 1, h1⟩ 2 + x ⟨h + 1, h1⟩ 3 ∧
          x ⟨h, h0⟩ 3 ≤ x ⟨h + 1, h1⟩ 0 + x ⟨h + 1, h1⟩ 1 :=
  Iff.rfl

@[simp, grind =] theorem satisfiesTemporalConstraints_iff {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    SatisfiesTemporalConstraints x ↔
      ∀ (h : ℕ) (h1 : h + 1 < H),
        let h0 : h < H := Nat.lt_of_succ_lt h1
        x ⟨h, h0⟩ 0 ≤ x ⟨h + 1, h1⟩ 0 + x ⟨h + 1, h1⟩ 1 ∧
          x ⟨h, h0⟩ 1 ≤ x ⟨h + 1, h1⟩ 2 + x ⟨h + 1, h1⟩ 3 ∧
          x ⟨h, h0⟩ 2 ≤ x ⟨h + 1, h1⟩ 2 + x ⟨h + 1, h1⟩ 3 ∧
          x ⟨h, h0⟩ 3 ≤ x ⟨h + 1, h1⟩ 0 + x ⟨h + 1, h1⟩ 1 :=
  Iff.rfl

/-- Deterministic operational feasibility of a binary stage-indexed plan `x`: binary coordinates,
single-state exclusivity, and linear temporal transitions. -/
@[expose] def IsFeasiblePlan {H : ℕ} (x : Fin H → Fin 4 → ℝ) : Prop :=
  IsBinaryPlan x ∧ SatisfiesSingleState x ∧ SatisfiesTemporalConstraints x

theorem isFeasiblePlan_def {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    IsFeasiblePlan x ↔
      IsBinaryPlan x ∧ SatisfiesSingleState x ∧ SatisfiesTemporalConstraints x :=
  Iff.rfl

@[simp, grind =] theorem isFeasiblePlan_iff {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    IsFeasiblePlan x ↔
      IsBinaryPlan x ∧ SatisfiesSingleState x ∧ SatisfiesTemporalConstraints x :=
  Iff.rfl

private lemma binary_singleState_iff_exists_indicator (v : Fin 4 → ℝ) :
    ((∀ j : Fin 4, v j = 0 ∨ v j = 1) ∧ ∑ j : Fin 4, v j = 1) ↔
      ∃ s : CoalState, v = s.indicator := by
  constructor
  · rintro ⟨hbin, hsum⟩
    rw [Fin.sum_univ_four] at hsum
    rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
      rcases hbin 2 with h2 | h2 <;> rcases hbin 3 with h3 | h3
    all_goals try linarith
    · refine ⟨.stopping, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [h0, h1, h2, h3]
    · refine ⟨.operating, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [h0, h1, h2, h3]
    · refine ⟨.starting, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [h0, h1, h2, h3]
    · refine ⟨.idle, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [h0, h1, h2, h3]
  · rintro ⟨s, rfl⟩
    exact ⟨s.indicator_binary, s.sum_indicator_eq_one⟩

private lemma canStep_iff_indicator_temporal (s t : CoalState) :
    s.CanStep t ↔
      s.indicator 0 ≤ t.indicator 0 + t.indicator 1 ∧
        s.indicator 1 ≤ t.indicator 2 + t.indicator 3 ∧
        s.indicator 2 ≤ t.indicator 2 + t.indicator 3 ∧
        s.indicator 3 ≤ t.indicator 0 + t.indicator 1 := by
  cases s <;> cases t <;> norm_num [CoalState.CanStep]

/-- A binary plan satisfies the single-state and linear temporal constraints if and only if it is
the indicator encoding of a valid coal-state trajectory. -/
theorem isFeasiblePlan_iff_exists_isValidCoalTrajectory {H : ℕ} (x : Fin H → Fin 4 → ℝ) :
    IsFeasiblePlan x ↔
      ∃ κ : Fin H → CoalState, IsValidCoalTrajectory κ ∧ x = fun h ↦ (κ h).indicator := by
  constructor
  · rintro ⟨hbin, hsum, htemp⟩
    have hex : ∀ h : Fin H, ∃ s : CoalState, x h = s.indicator := fun h ↦
      (binary_singleState_iff_exists_indicator (x h)).mp ⟨hbin h, hsum h⟩
    choose κ hκ using hex
    refine ⟨κ, fun h h1 ↦ ?_, funext hκ⟩
    have hstep := htemp h h1
    dsimp only at hstep
    rw [hκ ⟨h, Nat.lt_of_succ_lt h1⟩, hκ ⟨h + 1, h1⟩] at hstep
    exact (canStep_iff_indicator_temporal _ _).mpr hstep
  · rintro ⟨κ, hvalid, rfl⟩
    refine ⟨fun h ↦ (κ h).indicator_binary, fun h ↦ (κ h).sum_indicator_eq_one,
      fun h h1 ↦ (canStep_iff_indicator_temporal _ _).mp (hvalid h h1)⟩

/-- Any valid coal trajectory induces a feasible binary plan via `CoalState.indicator`. -/
theorem isFeasiblePlan_of_isValidCoalTrajectory {H : ℕ} {κ : Fin H → CoalState}
    (hκ : IsValidCoalTrajectory κ) :
    IsFeasiblePlan (fun h ↦ (κ h).indicator) :=
  (isFeasiblePlan_iff_exists_isValidCoalTrajectory _).mpr ⟨κ, hκ, rfl⟩

/-- Preemptive startup requirement: if a feasible plan is operating at stage `h + 1`, then at
stage `h` it must already be either starting or operating (and hence cannot be idle). -/
theorem operating_succ_implies_starting_or_operating {H : ℕ} {x : Fin H → Fin 4 → ℝ}
    (hx : IsFeasiblePlan x) {h : ℕ} (h1 : h + 1 < H)
    (hop : x ⟨h + 1, h1⟩ 2 = 1) :
    x ⟨h, Nat.lt_of_succ_lt h1⟩ 1 = 1 ∨ x ⟨h, Nat.lt_of_succ_lt h1⟩ 2 = 1 := by
  rcases (isFeasiblePlan_iff_exists_isValidCoalTrajectory x).mp hx with ⟨κ, hvalid, rfl⟩
  have hstep := hvalid h h1
  have hk1 : κ ⟨h + 1, h1⟩ = .operating :=
    CoalState.toIndex_injective ((CoalState.indicator_eq_one_iff _ 2).mp hop).symm
  rw [hk1, CoalState.canStep_iff] at hstep
  rcases hstep with ⟨_, hbad | hbad⟩ | ⟨hprev | hprev, _⟩
  · cases hbad
  · cases hbad
  · left; simp [hprev]
  · right; simp [hprev]

/-- In a feasible plan, a plant that is idle at stage `h` cannot operate at stage `h + 1`. -/
theorem operating_succ_eq_zero_of_idle {H : ℕ} {x : Fin H → Fin 4 → ℝ}
    (hx : IsFeasiblePlan x) {h : ℕ} (h1 : h + 1 < H)
    (hidle : x ⟨h, Nat.lt_of_succ_lt h1⟩ 0 = 1) :
    x ⟨h + 1, h1⟩ 2 = 0 := by
  rcases hx.1 ⟨h + 1, h1⟩ 2 with h0 | hone
  · exact h0
  · exfalso
    have hsum := hx.2.1 ⟨h, Nat.lt_of_succ_lt h1⟩
    rw [Fin.sum_univ_four] at hsum
    have hnonneg : ∀ j : Fin 4, 0 ≤ x ⟨h, Nat.lt_of_succ_lt h1⟩ j := fun j ↦ by
      rcases hx.1 ⟨h, Nat.lt_of_succ_lt h1⟩ j with hz | ho <;> linarith
    rcases operating_succ_implies_starting_or_operating hx h1 hone with hs | ho
    · have := hnonneg 2; have := hnonneg 3; linarith
    · have := hnonneg 1; have := hnonneg 3; linarith

/-- Shutdown lead-time requirement: if a feasible plan is idle at stage `h + 1`, then at stage
`h` it must have been either idle or stopping (and hence cannot have been operating). -/
theorem idle_succ_implies_idle_or_stopping {H : ℕ} {x : Fin H → Fin 4 → ℝ}
    (hx : IsFeasiblePlan x) {h : ℕ} (h1 : h + 1 < H)
    (hidle : x ⟨h + 1, h1⟩ 0 = 1) :
    x ⟨h, Nat.lt_of_succ_lt h1⟩ 0 = 1 ∨ x ⟨h, Nat.lt_of_succ_lt h1⟩ 3 = 1 := by
  rcases (isFeasiblePlan_iff_exists_isValidCoalTrajectory x).mp hx with ⟨κ, hvalid, rfl⟩
  have hstep := hvalid h h1
  have hk1 : κ ⟨h + 1, h1⟩ = .idle :=
    CoalState.toIndex_injective ((CoalState.indicator_eq_one_iff _ 0).mp hidle).symm
  rw [hk1, CoalState.canStep_iff] at hstep
  rcases hstep with ⟨hprev | hprev, _⟩ | ⟨_, hbad | hbad⟩
  · left; simp [hprev]
  · right; simp [hprev]
  · cases hbad
  · cases hbad

/-- In a feasible plan, a plant that is operating at stage `h` cannot be idle at stage `h + 1`. -/
theorem idle_succ_eq_zero_of_operating {H : ℕ} {x : Fin H → Fin 4 → ℝ}
    (hx : IsFeasiblePlan x) {h : ℕ} (h1 : h + 1 < H)
    (hop : x ⟨h, Nat.lt_of_succ_lt h1⟩ 2 = 1) :
    x ⟨h + 1, h1⟩ 0 = 0 := by
  rcases hx.1 ⟨h + 1, h1⟩ 0 with h0 | hone
  · exact h0
  · exfalso
    have hsum := hx.2.1 ⟨h, Nat.lt_of_succ_lt h1⟩
    rw [Fin.sum_univ_four] at hsum
    have hnonneg : ∀ j : Fin 4, 0 ≤ x ⟨h, Nat.lt_of_succ_lt h1⟩ j := fun j ↦ by
      rcases hx.1 ⟨h, Nat.lt_of_succ_lt h1⟩ j with hz | ho <;> linarith
    rcases idle_succ_implies_idle_or_stopping hx h1 hone with hi | hs
    · have := hnonneg 1; have := hnonneg 3; linarith
    · have := hnonneg 0; have := hnonneg 1; linarith

/-! ### Power dispatch, stage cost, and chance-constrained stochastic problem -/

/-- Power supplied by the coal plant of capacity `pMax` when operating under demand `D` and
wind power `W`: `min pMax (max (D - W) 0)`. -/
def coalPower (pMax D W : ℝ) : ℝ := min pMax (max (D - W) 0)

theorem coalPower_def (pMax D W : ℝ) : coalPower pMax D W = min pMax (max (D - W) 0) := by rfl

@[simp] theorem coalPower_nonneg {pMax : ℝ} (hp : 0 ≤ pMax) (D W : ℝ) :
    0 ≤ coalPower pMax D W :=
  le_min hp (le_max_right _ _)

theorem coalPower_le_pMax (pMax D W : ℝ) : coalPower pMax D W ≤ pMax :=
  min_le_left _ _

/-- When the shortfall `D - W` does not exceed capacity `pMax ≥ 0`, `coalPower` equals the full
positive shortfall `max (D - W) 0`. -/
theorem coalPower_eq_max {pMax D W : ℝ} (h : D - W ≤ pMax) (hp : 0 ≤ pMax) :
    coalPower pMax D W = max (D - W) 0 :=
  min_eq_right (max_le h hp)

/-- When `D - W ≤ pMax` and `0 ≤ pMax`, the coal plant output covers `D - W`. -/
theorem sub_le_coalPower {pMax D W : ℝ} (h : D - W ≤ pMax) (hp : 0 ≤ pMax) :
    D - W ≤ coalPower pMax D W := by
  rw [coalPower_eq_max h hp]
  exact le_max_left _ _

/-- Stage operational cost of the coal plant for starting cost `c2`, fixed operating cost `c3`,
stopping cost `c4`, marginal generation cost `c`, capacity `pMax`, state vector `x`, demand `D`,
and wind supply `W`. -/
def stageCost (c2 c3 c4 c pMax : ℝ) (x : Fin 4 → ℝ) (D W : ℝ) : ℝ :=
  c2 * x 1 + (c3 + c * coalPower pMax D W) * x 2 + c4 * x 3

theorem stageCost_def (c2 c3 c4 c pMax : ℝ) (x : Fin 4 → ℝ) (D W : ℝ) :
    stageCost c2 c3 c4 c pMax x D W =
      c2 * x 1 + (c3 + c * coalPower pMax D W) * x 2 + c4 * x 3 := by
  rfl

/-- `stageCost` is nonnegative whenever all cost parameters, `pMax`, and decision coordinates are
nonnegative. -/
theorem stageCost_nonneg {c2 c3 c4 c pMax : ℝ} (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hc : 0 ≤ c) (hp : 0 ≤ pMax) {x : Fin 4 → ℝ} (hx : ∀ j, 0 ≤ x j) (D W : ℝ) :
    0 ≤ stageCost c2 c3 c4 c pMax x D W := by
  rw [stageCost_def]
  have hpow : 0 ≤ coalPower pMax D W := coalPower_nonneg hp D W
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hx3 : 0 ≤ x 3 := hx 3
  positivity

@[simp] theorem stageCost_idle (c2 c3 c4 c pMax D W : ℝ) :
    stageCost c2 c3 c4 c pMax CoalState.idle.indicator D W = 0 := by
  simp [stageCost_def]

@[simp] theorem stageCost_starting (c2 c3 c4 c pMax D W : ℝ) :
    stageCost c2 c3 c4 c pMax CoalState.starting.indicator D W = c2 := by
  simp [stageCost_def]

@[simp] theorem stageCost_operating (c2 c3 c4 c pMax D W : ℝ) :
    stageCost c2 c3 c4 c pMax CoalState.operating.indicator D W =
      c3 + c * coalPower pMax D W := by
  simp [stageCost_def]

@[simp] theorem stageCost_stopping (c2 c3 c4 c pMax D W : ℝ) :
    stageCost c2 c3 c4 c pMax CoalState.stopping.indicator D W = c4 := by
  simp [stageCost_def]

/-- Non-anticipativity constraint: at each stage `h`, the decision `x h` is strongly measurable
with respect to the filtration sub-σ-algebra `ℱ h`. -/
@[expose] def IsNonAnticipative {H : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration (Fin H) mΩ) (x : Fin H → Ω → Fin 4 → ℝ) : Prop :=
  ∀ h : Fin H, StronglyMeasurable[ℱ h] (x h)

theorem isNonAnticipative_def {H : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration (Fin H) mΩ) (x : Fin H → Ω → Fin 4 → ℝ) :
    IsNonAnticipative ℱ x ↔ ∀ h : Fin H, StronglyMeasurable[ℱ h] (x h) :=
  Iff.rfl

@[simp, grind =] theorem isNonAnticipative_iff {H : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration (Fin H) mΩ) (x : Fin H → Ω → Fin 4 → ℝ) :
    IsNonAnticipative ℱ x ↔ ∀ h : Fin H, StronglyMeasurable[ℱ h] (x h) :=
  Iff.rfl

/-- Pathwise power-balance satisfaction at realization `ω`: across every stage `h`, the coal
plant output covers any demand shortfall `D h ω - W h ω`. -/
@[expose] def SatisfiesPowerConstraintAt {H : ℕ} {Ω : Type*} (pMax : ℝ) (D W : Fin H → Ω → ℝ)
    (x : Fin H → Ω → Fin 4 → ℝ) (ω : Ω) : Prop :=
  ∀ h : Fin H, D h ω - W h ω ≤ coalPower pMax (D h ω) (W h ω) * (x h ω 2)

theorem satisfiesPowerConstraintAt_def {H : ℕ} {Ω : Type*} (pMax : ℝ) (D W : Fin H → Ω → ℝ)
    (x : Fin H → Ω → Fin 4 → ℝ) (ω : Ω) :
    SatisfiesPowerConstraintAt pMax D W x ω ↔
      ∀ h : Fin H, D h ω - W h ω ≤ coalPower pMax (D h ω) (W h ω) * (x h ω 2) :=
  Iff.rfl

@[simp, grind =] theorem satisfiesPowerConstraintAt_iff {H : ℕ} {Ω : Type*} (pMax : ℝ)
    (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ) (ω : Ω) :
    SatisfiesPowerConstraintAt pMax D W x ω ↔
      ∀ h : Fin H, D h ω - W h ω ≤ coalPower pMax (D h ω) (W h ω) * (x h ω 2) :=
  Iff.rfl

/-- Joint chance constraint on power satisfaction: the event where power demand is met across
all stages has probability at least `1 - ε`. -/
@[expose] def SatisfiesChanceConstraint {H : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε pMax : ℝ) (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ) : Prop :=
  1 - ε ≤ P.real {ω | SatisfiesPowerConstraintAt pMax D W x ω}

theorem satisfiesChanceConstraint_def {H : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε pMax : ℝ) (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ) :
    SatisfiesChanceConstraint P ε pMax D W x ↔
      1 - ε ≤ P.real {ω | SatisfiesPowerConstraintAt pMax D W x ω} :=
  Iff.rfl

@[simp, grind =] theorem satisfiesChanceConstraint_iff {H : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ε pMax : ℝ) (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ) :
    SatisfiesChanceConstraint P ε pMax D W x ↔
      1 - ε ≤ P.real {ω | SatisfiesPowerConstraintAt pMax D W x ω} :=
  Iff.rfl

/-- Bridge connecting `SatisfiesChanceConstraint` directly to
`ChanceConstrained.IsMeasureJCCFeasible`. -/
theorem satisfiesChanceConstraint_iff_isMeasureJCCFeasible
    {H : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε pMax : ℝ)
    (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ) :
    SatisfiesChanceConstraint P ε pMax D W x ↔
      ChanceConstrained.IsMeasureJCCFeasible P
        (fun h xω ω ↦ (D h ω - W h ω) - coalPower pMax (D h ω) (W h ω) * (xω h ω 2)) ε x := by
  simp only [SatisfiesChanceConstraint, SatisfiesPowerConstraintAt,
    ChanceConstrained.isMeasureJCCFeasible_iff, ChanceConstrained.jointSatisfiedEvent_def,
    ChanceConstrained.jointSatisfied_iff, sub_nonpos]

/-- Complete stochastic feasibility of a control policy `x`: non-anticipativity with respect to
`ℱ`, pathwise deterministic feasibility at every `ω`, and satisfaction of the joint chance
constraint. -/
@[expose] def IsStochasticFeasiblePolicy {H : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration (Fin H) mΩ) (ε pMax : ℝ) (D W : Fin H → Ω → ℝ)
    (x : Fin H → Ω → Fin 4 → ℝ) : Prop :=
  IsNonAnticipative ℱ x ∧
    (∀ ω : Ω, IsFeasiblePlan (fun h ↦ x h ω)) ∧
    SatisfiesChanceConstraint P ε pMax D W x

theorem isStochasticFeasiblePolicy_def {H : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration (Fin H) mΩ) (ε pMax : ℝ) (D W : Fin H → Ω → ℝ)
    (x : Fin H → Ω → Fin 4 → ℝ) :
    IsStochasticFeasiblePolicy P ℱ ε pMax D W x ↔
      IsNonAnticipative ℱ x ∧
        (∀ ω : Ω, IsFeasiblePlan (fun h ↦ x h ω)) ∧
        SatisfiesChanceConstraint P ε pMax D W x :=
  Iff.rfl

@[simp, grind =] theorem isStochasticFeasiblePolicy_iff {H : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration (Fin H) mΩ) (ε pMax : ℝ)
    (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ) :
    IsStochasticFeasiblePolicy P ℱ ε pMax D W x ↔
      IsNonAnticipative ℱ x ∧
        (∀ ω : Ω, IsFeasiblePlan (fun h ↦ x h ω)) ∧
        SatisfiesChanceConstraint P ε pMax D W x :=
  Iff.rfl

/-- Expected total operational cost across the planning horizon `H`. -/
noncomputable def expectedTotalCost {H : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c2 c3 c4 c pMax : ℝ) (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ) : ℝ :=
  ∫ ω, ∑ h : Fin H, stageCost c2 c3 c4 c pMax (x h ω) (D h ω) (W h ω) ∂P

theorem expectedTotalCost_def {H : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c2 c3 c4 c pMax : ℝ) (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ) :
    expectedTotalCost P c2 c3 c4 c pMax D W x =
      ∫ ω, ∑ h : Fin H, stageCost c2 c3 c4 c pMax (x h ω) (D h ω) (W h ω) ∂P := by
  rfl

/-- `expectedTotalCost` is nonnegative whenever all cost parameters, `pMax`, and decision
coordinates are nonnegative. -/
theorem expectedTotalCost_nonneg {H : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {c2 c3 c4 c pMax : ℝ} (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) (hc : 0 ≤ c)
    (hp : 0 ≤ pMax) {D W : Fin H → Ω → ℝ} {x : Fin H → Ω → Fin 4 → ℝ}
    (hx : ∀ h ω j, 0 ≤ x h ω j) :
    0 ≤ expectedTotalCost P c2 c3 c4 c pMax D W x :=
  integral_nonneg fun ω ↦ Finset.sum_nonneg fun h _ ↦
    stageCost_nonneg hc2 hc3 hc4 hc hp (hx h ω) (D h ω) (W h ω)

/-- Capacity necessity: if the coal plant capacity `pMax` is strictly smaller than the shortfall
`D h ω - W h ω` on a null-measurable event of probability strictly exceeding `ε`, then no binary
plan can satisfy the joint chance constraint. -/
theorem not_satisfiesChanceConstraint_of_capacity_shortfall
    {H : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ε pMax : ℝ} (hp : 0 ≤ pMax) (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ)
    (hx : ∀ ω, IsBinaryPlan (fun h ↦ x h ω)) (h : Fin H)
    (hm : NullMeasurableSet {ω | pMax < D h ω - W h ω} P)
    (hprob : ε < P.real {ω | pMax < D h ω - W h ω}) :
    ¬ SatisfiesChanceConstraint P ε pMax D W x := by
  intro hcc
  let S : Set Ω := {ω | pMax < D h ω - W h ω}
  have hsub : {ω | SatisfiesPowerConstraintAt pMax D W x ω} ⊆ Sᶜ := by
    intro ω hsat hmem
    have hpow_le : coalPower pMax (D h ω) (W h ω) * x h ω 2 ≤ pMax := by
      rcases hx ω h 2 with hz | ho
      · simp [hz, hp]
      · simpa [ho] using coalPower_le_pMax pMax (D h ω) (W h ω)
    exact not_lt_of_ge ((hsat h).trans hpow_le) hmem
  have hle : P.real {ω | SatisfiesPowerConstraintAt pMax D W x ω} ≤ P.real Sᶜ :=
    measureReal_mono hsub
  have hle1 : P S ≤ 1 := (measure_mono (Set.subset_univ S)).trans_eq measure_univ
  have hcompl : P.real Sᶜ = 1 - P.real S := by
    rw [measureReal_def, measure_compl₀ hm (measure_ne_top P S), measure_univ,
      ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]
  rw [satisfiesChanceConstraint_iff] at hcc
  change ε < P.real S at hprob
  linarith

/-- Deterministic policy that starts at stage `0` and operates from stage `1` onward. -/
def alwaysOperateFromStart (H : ℕ) : Fin H → CoalState :=
  fun h ↦ if h.val = 0 then .starting else .operating

/-- `alwaysOperateFromStart H` is a physically valid coal-state trajectory. -/
theorem alwaysOperateFromStart_isValidCoalTrajectory (H : ℕ) :
    IsValidCoalTrajectory (alwaysOperateFromStart H) := by
  intro h h1
  by_cases h0 : h = 0
  · subst h0
    simp [alwaysOperateFromStart, CoalState.CanStep]
  · simp [alwaysOperateFromStart, h0, CoalState.CanStep]

/-- Capacity sufficiency: if `pMax` covers every shortfall `D h ω - W h ω`, and `2 ≤ H`, then
starting at stage `0` and operating for all `h ≥ 1` gives a valid trajectory that satisfies the
power constraint at every stage `h ≥ 1`, and also at `h = 0` whenever `D 0 ω ≤ W 0 ω`. -/
theorem alwaysOperateFromStart_satisfiesPowerConstraint
    {H : ℕ} (hH : 2 ≤ H) {pMax : ℝ} (hp : 0 ≤ pMax)
    (D W : Fin H → ℝ) (hcap : ∀ h : Fin H, D h - W h ≤ pMax) :
    let κ := alwaysOperateFromStart H
    let x : Fin H → Fin 4 → ℝ := fun h ↦ (κ h).indicator
    IsFeasiblePlan x ∧
      (∀ (h : Fin H), 1 ≤ h.val → D h - W h ≤ coalPower pMax (D h) (W h) * x h 2) ∧
      (D ⟨0, by omega⟩ ≤ W ⟨0, by omega⟩ →
        D ⟨0, by omega⟩ - W ⟨0, by omega⟩ ≤
          coalPower pMax (D ⟨0, by omega⟩) (W ⟨0, by omega⟩) * x ⟨0, by omega⟩ 2) := by
  refine ⟨isFeasiblePlan_of_isValidCoalTrajectory (alwaysOperateFromStart_isValidCoalTrajectory H),
    fun h hh1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hne : h.val ≠ 0 := by omega
    have hidx : (alwaysOperateFromStart H h).indicator 2 = 1 := by
      simp [alwaysOperateFromStart, hne]
    dsimp only
    rw [hidx, mul_one]
    exact sub_le_coalPower (hcap h) hp
  · have hidx : (alwaysOperateFromStart H ⟨0, by omega⟩).indicator 2 = 0 := by
      simp [alwaysOperateFromStart]
    dsimp only
    rw [hidx, mul_zero]
    linarith

/-- Preemptive-startup necessity: if a pathwise-feasible policy is almost surely `idle` at stage
`0`, and a shortfall `D 1 ω > W 1 ω` occurs at stage `1` with probability strictly exceeding `ε`,
then the joint chance constraint fails. -/
theorem not_satisfiesChanceConstraint_of_idle_start
    {H : ℕ} (hH : 2 ≤ H) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ε pMax : ℝ} (D W : Fin H → Ω → ℝ) (x : Fin H → Ω → Fin 4 → ℝ)
    (hfeas : ∀ ω, IsFeasiblePlan (fun h ↦ x h ω))
    (hidle : ∀ᵐ ω ∂P, x ⟨0, by omega⟩ ω = CoalState.idle.indicator)
    (hm : NullMeasurableSet {ω | W ⟨1, by omega⟩ ω < D ⟨1, by omega⟩ ω} P)
    (hprob : ε < P.real {ω | W ⟨1, by omega⟩ ω < D ⟨1, by omega⟩ ω}) :
    ¬ SatisfiesChanceConstraint P ε pMax D W x := by
  intro hcc
  let S : Set Ω := {ω | W ⟨1, by omega⟩ ω < D ⟨1, by omega⟩ ω}
  let A : Set Ω := {ω | SatisfiesPowerConstraintAt pMax D W x ω}
  have hae : ∀ᵐ ω ∂P, ω ∉ A ∩ S := by
    filter_upwards [hidle] with ω hω ⟨hsat, hshort⟩
    have hx0 : x ⟨0, by omega⟩ ω 0 = 1 := by simp [hω]
    have hx1 : x ⟨1, by omega⟩ ω 2 = 0 :=
      operating_succ_eq_zero_of_idle (hfeas ω) (h := 0) (by omega) hx0
    have hpow := hsat ⟨1, by omega⟩
    rw [hx1, mul_zero] at hpow
    exact not_lt_of_ge (sub_nonpos.mp hpow) hshort
  have hnull : P (A ∩ S) = 0 := by simpa using ae_iff.mp hae
  have hcover : A ⊆ (A ∩ S) ∪ Sᶜ := fun ω hA ↦ by
    by_cases hS : ω ∈ S
    · exact Or.inl ⟨hA, hS⟩
    · exact Or.inr hS
  have hPA : P A ≤ P Sᶜ :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans_eq (by rw [hnull, zero_add]))
  have hcompl : P Sᶜ = 1 - P S := by
    rw [measure_compl₀ hm (measure_ne_top P S), measure_univ]
  have hle1 : P S ≤ 1 := (measure_mono (Set.subset_univ S)).trans_eq measure_univ
  have hle_real : P.real A ≤ 1 - P.real S := by
    rw [measureReal_def, measureReal_def]
    calc (P A).toReal ≤ (P Sᶜ).toReal := ENNReal.toReal_mono (measure_ne_top P _) hPA
      _ = (1 - P S).toReal := by rw [hcompl]
      _ = 1 - (P S).toReal := by
          rw [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [satisfiesChanceConstraint_iff] at hcc
  change 1 - ε ≤ P.real A at hcc
  change ε < P.real S at hprob
  linarith

/-! ### Explicit 5-stage filtered probability space witness -/

/-- Fair Bernoulli probability measure on `Bool` assigning probability `1 / 2` to each outcome. -/
noncomputable def fairCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

scoped instance : IsProbabilityMeasure fairCoin := by
  rw [fairCoin]
  infer_instance

/-- Fair Bernoulli product probability measure on the 5-stage sample space `Fin 5 → Bool`. -/
noncomputable def witnessMeasure : Measure (Fin 5 → Bool) :=
  Measure.pi fun _ ↦ fairCoin

scoped instance : IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure]
  infer_instance

/-- Canonical coordinate filtration `Filtration.piLE` on `Fin 5 → Bool`. -/
def witnessFiltration :
    @Filtration (Fin 5 → Bool) (Fin 5) _ MeasurableSpace.pi :=
  Filtration.piLE (ι := Fin 5) (X := fun _ : Fin 5 ↦ Bool)

/-- Constant 6 GW demand process over the 5-stage horizon. -/
def witnessDemand : Fin 5 → (Fin 5 → Bool) → ℝ := fun _ _ ↦ 6

/-- Number of wind-drop events (`false` outcomes) observed in stages `1..h`. -/
def windDropCount (h : Fin 5) (ω : Fin 5 → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin 5 ↦ 0 < j.val ∧ j ≤ h ∧ ω j = false).card

/-- Wind power process starting at `W 0 = 10` GW and dropping by `5` GW on each `false`
stage from stage `1` onward, floored at `0`. -/
def witnessWind (h : Fin 5) (ω : Fin 5 → Bool) : ℝ :=
  max 0 (10 - 5 * (windDropCount h ω : ℝ))

@[simp] theorem witnessWind_zero (ω : Fin 5 → Bool) : witnessWind 0 ω = 10 := by
  have h0 : windDropCount 0 ω = 0 := by
    rw [windDropCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hjpos, hjle, _⟩
    have : j.val ≤ 0 := Fin.le_iff_val_le_val.mp hjle
    omega
  simp [witnessWind, h0]

@[simp] theorem witnessWind_one (ω : Fin 5 → Bool) :
    witnessWind 1 ω = if ω 1 = true then 10 else 5 := by
  by_cases hw : ω 1 = true
  · have hc : windDropCount 1 ω = 0 := by
      rw [windDropCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hjpos, hjle, hjf⟩
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      simp [hj1, hw] at hjf
    simp [witnessWind, hc, hw]
  · have hwf : ω 1 = false := Bool.eq_false_iff.mpr hw
    have hc : windDropCount 1 ω = 1 := by
      rw [windDropCount]
      have hset : Finset.univ.filter (fun j : Fin 5 ↦ 0 < j.val ∧ j ≤ 1 ∧ ω j = false) =
          {1} := by
        ext j
        fin_cases j <;> simp [hwf]
      rw [hset, Finset.card_singleton]
    simp [witnessWind, hc, hw]
    norm_num

/-- Adaptive coal-state policy on `Fin 5 → Bool`: starts at stage `0`, operates at stages `1` and
`2`, and shuts down via `stopping → idle` at stages `3` and `4` when no wind drops have occurred
by stage `3` (`ω 1 && ω 2 && ω 3`). -/
def witnessStatePolicy (h : Fin 5) (ω : Fin 5 → Bool) : CoalState :=
  match h with
  | ⟨0, _⟩ => .starting
  | ⟨1, _⟩ => .operating
  | ⟨2, _⟩ => .operating
  | ⟨3, _⟩ => if (ω 1 && ω 2 && ω 3) = true then .stopping else .operating
  | ⟨4, _⟩ => if (ω 1 && ω 2 && ω 3) = true then .idle else .operating

/-- Indicator encoding of `witnessStatePolicy`. -/
def witnessPolicy (h : Fin 5) (ω : Fin 5 → Bool) : Fin 4 → ℝ :=
  (witnessStatePolicy h ω).indicator

private lemma measurable_coord_piLE {h j : Fin 5} (hj : j ≤ h) :
    Measurable[witnessFiltration h] (fun ω : Fin 5 → Bool ↦ ω j) := by
  change Measurable[MeasurableSpace.pi.comap (Preorder.restrictLe (π := fun _ : Fin 5 ↦ Bool) h)]
    (fun ω ↦ ω j)
  have h1 : @Measurable (Fin 5 → Bool) (Set.Iic h → Bool) (witnessFiltration h) MeasurableSpace.pi
      (Preorder.restrictLe (π := fun _ : Fin 5 ↦ Bool) h) :=
    measurable_iff_comap_le.mpr le_rfl
  exact (measurable_pi_apply (⟨j, hj⟩ : Set.Iic h)).comp h1

private lemma stronglyMeasurable_ite_triple_piLE {h : Fin 5} (h3 : (3 : Fin 5) ≤ h)
    (s t : CoalState) :
    StronglyMeasurable[witnessFiltration h]
      (fun ω : Fin 5 → Bool ↦
        (if (ω 1 && ω 2 && ω 3) = true then s else t).indicator) := by
  have hm1 : MeasurableSet[witnessFiltration h] {ω : Fin 5 → Bool | ω 1 = true} :=
    (measurable_coord_piLE (le_trans (by decide : (1 : Fin 5) ≤ 3) h3))
      (measurableSet_singleton true)
  have hm2 : MeasurableSet[witnessFiltration h] {ω : Fin 5 → Bool | ω 2 = true} :=
    (measurable_coord_piLE (le_trans (by decide : (2 : Fin 5) ≤ 3) h3))
      (measurableSet_singleton true)
  have hm3 : MeasurableSet[witnessFiltration h] {ω : Fin 5 → Bool | ω 3 = true} :=
    (measurable_coord_piLE h3) (measurableSet_singleton true)
  have hm : MeasurableSet[witnessFiltration h]
      {ω : Fin 5 → Bool | (ω 1 && ω 2 && ω 3) = true} := by
    have heq : {ω : Fin 5 → Bool | (ω 1 && ω 2 && ω 3) = true} =
        ({ω | ω 1 = true} ∩ {ω | ω 2 = true}) ∩ {ω | ω 3 = true} := by
      ext ω
      simp [Bool.and_eq_true, Set.mem_inter_iff]
    rw [heq]
    exact (hm1.inter hm2).inter hm3
  have hfun : (fun ω : Fin 5 → Bool ↦
      (if (ω 1 && ω 2 && ω 3) = true then s else t).indicator) =
      fun ω ↦ if (ω 1 && ω 2 && ω 3) = true then s.indicator else t.indicator := by
    ext ω j
    split_ifs <;> rfl
  rw [hfun]
  exact stronglyMeasurable_const.ite hm stronglyMeasurable_const

/-- `witnessPolicy` is non-anticipative with respect to `witnessFiltration`. -/
theorem witnessPolicy_isNonAnticipative : IsNonAnticipative witnessFiltration witnessPolicy := by
  intro h
  have hh : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by
    fin_cases h <;> simp
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · change StronglyMeasurable[witnessFiltration 0] (fun _ ↦ CoalState.starting.indicator)
    exact stronglyMeasurable_const
  · change StronglyMeasurable[witnessFiltration 1] (fun _ ↦ CoalState.operating.indicator)
    exact stronglyMeasurable_const
  · change StronglyMeasurable[witnessFiltration 2] (fun _ ↦ CoalState.operating.indicator)
    exact stronglyMeasurable_const
  · exact stronglyMeasurable_ite_triple_piLE le_rfl .stopping .operating
  · exact stronglyMeasurable_ite_triple_piLE (by decide : (3 : Fin 5) ≤ 4) .idle .operating

/-- `witnessPolicy` produces a valid coal-state trajectory on every realization `ω`. -/
theorem witnessPolicy_isFeasiblePlan (ω : Fin 5 → Bool) :
    IsFeasiblePlan (fun h ↦ witnessPolicy h ω) := by
  refine isFeasiblePlan_of_isValidCoalTrajectory fun h h1 ↦ ?_
  have hh : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases hh with rfl | rfl | rfl | rfl
  · simp [witnessStatePolicy, CoalState.CanStep]
  · simp [witnessStatePolicy, CoalState.CanStep]
  · simp only [witnessStatePolicy]
    split_ifs <;> simp [CoalState.CanStep]
  · simp only [witnessStatePolicy]
    split_ifs <;> simp [CoalState.CanStep]

private lemma witnessPolicy_sat_iff (ω : Fin 5 → Bool) :
    SatisfiesPowerConstraintAt 400 witnessDemand witnessWind witnessPolicy ω ↔
      ¬ (ω 1 = true ∧ ω 2 = true ∧ ω 3 = true ∧ ω 4 = false) := by
  constructor
  · rintro hsat ⟨h1, h2, h3, h4⟩
    have h4sat := hsat 4
    have hdrop : windDropCount 4 ω = 1 := by
      rw [windDropCount]
      have hset : Finset.univ.filter (fun j : Fin 5 ↦ 0 < j.val ∧ j ≤ 4 ∧ ω j = false) =
          {4} := by
        ext j
        fin_cases j <;> simp [h1, h2, h3, h4]
      rw [hset, Finset.card_singleton]
    have hw4 : witnessWind 4 ω = 5 := by
      rw [witnessWind, hdrop]
      norm_num
    have hx4 : witnessPolicy 4 ω 2 = 0 := by
      simp [witnessPolicy, witnessStatePolicy, h1, h2, h3]
    rw [witnessDemand, hw4, hx4, mul_zero] at h4sat
    linarith
  · intro hnot h
    have hle : witnessDemand h ω - witnessWind h ω ≤ 400 := by
      have hw0 : 0 ≤ witnessWind h ω := le_max_left _ _
      rw [witnessDemand]
      linarith
    have hh : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by
      fin_cases h <;> simp
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · rw [witnessDemand, witnessWind_zero]
      have hx0 : witnessPolicy 0 ω 2 = 0 := by simp [witnessPolicy, witnessStatePolicy]
      rw [hx0, mul_zero]
      norm_num
    · have hx1 : witnessPolicy 1 ω 2 = 1 := by simp [witnessPolicy, witnessStatePolicy]
      rw [hx1, mul_one]
      exact sub_le_coalPower hle (by norm_num)
    · have hx2 : witnessPolicy 2 ω 2 = 1 := by simp [witnessPolicy, witnessStatePolicy]
      rw [hx2, mul_one]
      exact sub_le_coalPower hle (by norm_num)
    · by_cases h123 : (ω 1 && ω 2 && ω 3) = true
      · have h1t : ω 1 = true := by simp_all
        have h2t : ω 2 = true := by simp_all
        have h3t : ω 3 = true := by simp_all
        have hdrop : windDropCount 3 ω = 0 := by
          rw [windDropCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨hjpos, hjle, hjf⟩
          fin_cases j <;> simp_all
        have hw3 : witnessWind 3 ω = 10 := by
          rw [witnessWind, hdrop]; norm_num
        have hx3 : witnessPolicy 3 ω 2 = 0 := by
          simp [witnessPolicy, witnessStatePolicy, h123]
        rw [witnessDemand, hw3, hx3, mul_zero]
        norm_num
      · have hx3 : witnessPolicy 3 ω 2 = 1 := by
          simp [witnessPolicy, witnessStatePolicy, h123]
        rw [hx3, mul_one]
        exact sub_le_coalPower hle (by norm_num)
    · by_cases h123 : (ω 1 && ω 2 && ω 3) = true
      · have h1t : ω 1 = true := by simp_all
        have h2t : ω 2 = true := by simp_all
        have h3t : ω 3 = true := by simp_all
        have h4t : ω 4 = true := by
          by_contra h4f
          exact hnot ⟨h1t, h2t, h3t, Bool.eq_false_iff.mpr h4f⟩
        have hdrop : windDropCount 4 ω = 0 := by
          rw [windDropCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨hjpos, hjle, hjf⟩
          fin_cases j <;> simp_all
        have hw4 : witnessWind 4 ω = 10 := by
          rw [witnessWind, hdrop]; norm_num
        have hx4 : witnessPolicy 4 ω 2 = 0 := by
          simp [witnessPolicy, witnessStatePolicy, h123]
        rw [witnessDemand, hw4, hx4, mul_zero]
        norm_num
      · have hx4 : witnessPolicy 4 ω 2 = 1 := by
          simp [witnessPolicy, witnessStatePolicy, h123]
        rw [hx4, mul_one]
        exact sub_le_coalPower hle (by norm_num)

private lemma fairCoin_real_true : fairCoin.real {true} = 1 / 2 := by
  have ht : (true : Bool) ∈ ({true} : Set Bool) := Set.mem_singleton true
  have hf : (false : Bool) ∉ ({true} : Set Bool) := by simp
  rw [fairCoin, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
    (measurableSet_singleton true) ht hf]

private lemma fairCoin_real_false : fairCoin.real {false} = 1 / 2 := by
  have ht : (true : Bool) ∉ ({false} : Set Bool) := by simp
  have hf : (false : Bool) ∈ ({false} : Set Bool) := Set.mem_singleton false
  rw [fairCoin, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
    (measurableSet_singleton false) ht hf]
  norm_num

/-- `witnessPolicy` satisfies the joint chance constraint at `ε = 1 / 16` with `pMax = 400`. -/
theorem witnessPolicy_satisfiesChanceConstraint :
    SatisfiesChanceConstraint witnessMeasure (1 / 16) 400
      witnessDemand witnessWind witnessPolicy := by
  let bad : Set (Fin 5 → Bool) :=
    Set.univ.pi fun i ↦ if i = 0 then Set.univ else if i = 4 then {false} else {true}
  have hbad_eq : bad = {ω : Fin 5 → Bool | ω 1 = true ∧ ω 2 = true ∧ ω 3 = true ∧ ω 4 = false} := by
    ext ω
    simp only [bad, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using h 1
      · simpa using h 2
      · simpa using h 3
      · simpa using h 4
    · rintro ⟨h1, h2, h3, h4⟩ i
      fin_cases i <;> simp [h1, h2, h3, h4]
  have hbad_meas : MeasurableSet bad := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs <;> simp
  have hbad_vol : witnessMeasure.real bad = 1 / 16 := by
    rw [measureReal_def, witnessMeasure, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_five]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, measure_univ, ENNReal.toReal_one, one_mul,
      ← measureReal_def, fairCoin_real_true, fairCoin_real_false]
    norm_num
  have hsat_eq : {ω | SatisfiesPowerConstraintAt 400 witnessDemand witnessWind witnessPolicy ω} =
      badᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, witnessPolicy_sat_iff, Set.mem_compl_iff, hbad_eq, Set.mem_ofPred_eq]
  have hcompl_real : witnessMeasure.real badᶜ = 1 - witnessMeasure.real bad := by
    have hle1 : witnessMeasure bad ≤ 1 :=
      (measure_mono (Set.subset_univ bad)).trans_eq measure_univ
    rw [measureReal_def, measure_compl hbad_meas (measure_ne_top witnessMeasure bad),
      measure_univ, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one,
      measureReal_def]
  rw [satisfiesChanceConstraint_iff, hsat_eq, hcompl_real, hbad_vol]

/-- Complete stochastic feasibility of `witnessPolicy` at `ε = 1 / 16`, `pMax = 400`. -/
theorem witnessPolicy_isStochasticFeasible :
    IsStochasticFeasiblePolicy witnessMeasure witnessFiltration (1 / 16) 400
      witnessDemand witnessWind witnessPolicy :=
  ⟨witnessPolicy_isNonAnticipative, witnessPolicy_isFeasiblePlan,
    witnessPolicy_satisfiesChanceConstraint⟩

/-- Non-triviality of `witnessWind` and `witnessPolicy`: stage `1` experiences a wind shortfall
with probability `1 / 2 > 1 / 16`, so no idle-start policy can be feasible, and `witnessPolicy`
yields a finite nonnegative expected total cost under the paper's stage cost parameters
`c2 = 3, c3 = 5, c4 = 2, c = 20`. -/
theorem witness_nontrivial_shortfall_and_cost :
    (1 / 16 : ℝ) < witnessMeasure.real {ω | witnessDemand 1 ω > witnessWind 1 ω} ∧
      (∀ x : Fin 5 → (Fin 5 → Bool) → Fin 4 → ℝ,
        (∀ ω, IsFeasiblePlan (fun h ↦ x h ω)) →
        (∀ᵐ ω ∂witnessMeasure, x 0 ω = CoalState.idle.indicator) →
        ¬ SatisfiesChanceConstraint witnessMeasure (1 / 16) 400 witnessDemand witnessWind x) ∧
      0 ≤ expectedTotalCost witnessMeasure 3 5 2 20 400
        witnessDemand witnessWind witnessPolicy := by
  have hset : {ω : Fin 5 → Bool | witnessDemand 1 ω > witnessWind 1 ω} =
      Set.univ.pi fun i ↦ if i = 1 then {false} else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, witnessDemand, witnessWind_one, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro h i
      by_cases hi : i = 1
      · subst hi
        by_cases hw : ω 1 = true
        · simp [hw] at h; norm_num at h
        · simp [Bool.eq_false_iff.mpr hw]
      · simp [hi]
    · intro h
      have h1 : ω 1 = false := by simpa using h 1
      simp [h1]
      norm_num
  have hmeas : MeasurableSet {ω : Fin 5 → Bool | witnessDemand 1 ω > witnessWind 1 ω} := by
    rw [hset]
    refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs <;> simp
  have hvol : witnessMeasure.real {ω | witnessDemand 1 ω > witnessWind 1 ω} = 1 / 2 := by
    rw [measureReal_def, hset, witnessMeasure, Measure.pi_pi, ENNReal.toReal_prod,
      Fin.prod_univ_five]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul,
      mul_one, ← measureReal_def, fairCoin_real_false]
  have hprob : (1 / 16 : ℝ) < witnessMeasure.real {ω | witnessDemand 1 ω > witnessWind 1 ω} := by
    rw [hvol]
    norm_num
  refine ⟨hprob, fun x hfeas hidle ↦ ?_, expectedTotalCost_nonneg witnessMeasure
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun h ω j ↦ (witnessStatePolicy h ω).indicator_nonneg j⟩
  exact not_satisfiesChanceConstraint_of_idle_start (by decide : 2 ≤ 5) witnessMeasure
    witnessDemand witnessWind x hfeas hidle hmeas.nullMeasurableSet hprob

end Papers.arxiv_2603_04734
