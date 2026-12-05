module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.SpacesExtraction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Monolithic Time-Indexed SPACES ILP Model

Formalization of the compact monolithic Integer Linear Programming (ILP) model in Section 3 of
Corentin Juvigny, Antonín Novák, Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach*, `arXiv:2601.06542v2`):

1. **Forbidden warm-up and shut-down windows**:
   `Papers.arxiv_2601_06542.ilpStartTimeFinset` and
   `Papers.arxiv_2601_06542.ilpEndTimeFinset`, faithfully encoding `\text{StartTime}` and
   `\text{EndTime}_j` of `\eqref{eq:ilp_start_end_time}`.
2. **Monolithic SPACES ILP feasibility & objectives**:
   `Papers.arxiv_2601_06542.IsMonolithicILPFeasible`,
   `Papers.arxiv_2601_06542.monolithicILPTEC`,
   `Papers.arxiv_2601_06542.monolithicILPCmax`, and
   `Papers.arxiv_2601_06542.monolithicILPObj`.
3. **Exact equivalence with `IsFullFeasible`**:
   `Papers.arxiv_2601_06542.isFullFeasible_of_isMonolithicILPFeasible` (soundness with exact TEC
   preservation, makespan upper bound, and
   `combinedObj_le_monolithicILPObj_of_isMonolithicILPFeasible`) and
   `Papers.arxiv_2601_06542.isMonolithicILPFeasible_of_isFullFeasible` (completeness with
   `monolithicILPTEC ≤ p.energyCost I.energyCost`, exact makespan, and
   `monolithicILPObj_le_of_isFullFeasible`), yielding symmetric feasibility and objective
   equivalences (`Papers.arxiv_2601_06542.isFullFeasible_iff_monolithicILP` and
   `Papers.arxiv_2601_06542.isFullFeasible_obj_le_iff_monolithicILP`) alongside an 8-task
   `exampleInstance` witness.

## Main declarations

- **Boundary start/end windows**: `Papers.arxiv_2601_06542.ilpStartTimeFinset`,
  `Papers.arxiv_2601_06542.ilpEndTimeFinset`.
- **Monolithic ILP model**: `Papers.arxiv_2601_06542.IsMonolithicILPFeasible`,
  `Papers.arxiv_2601_06542.monolithicILPTEC`,
  `Papers.arxiv_2601_06542.monolithicILPCmax`,
  `Papers.arxiv_2601_06542.monolithicILPObj`.
- **Soundness, completeness, equivalences & witness**:
  `Papers.arxiv_2601_06542.isFullFeasible_of_isMonolithicILPFeasible`,
  `Papers.arxiv_2601_06542.isFullFeasible_of_isMonolithicILPFeasible_nonempty`,
  `Papers.arxiv_2601_06542.combinedObj_le_monolithicILPObj_of_isMonolithicILPFeasible`,
  `Papers.arxiv_2601_06542.isMonolithicILPFeasible_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.monolithicILPObj_le_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.isFullFeasible_iff_monolithicILP`,
  `Papers.arxiv_2601_06542.isFullFeasible_obj_le_iff_monolithicILP`,
  `Papers.arxiv_2601_06542.example_monolithic_ilp_witness`.

## Source correspondence

Corresponds to `main_arxiv.tex`, Section 3:
- `\eqref{eq:ilp_obj}`–`\eqref{eq:ilp_machine_states}` (lines 486–493):
  `IsMonolithicILPFeasible`, `monolithicILPTEC`, `monolithicILPCmax`, `monolithicILPObj`.

## Source formalization notes

In `main_arxiv.tex` (`arXiv:2601.06542v2`), Section 3 exhibits two
indexing conventions clarified in the formalization:
- `\eqref{eq:ilp_machine_states}` (line 492) repaired v1's `x_{ji}` to `x_{jt'}` while retaining
  free variable `i` in the upper limit `^i` and lower limit `m = i + 1` inside `\forall t`
  (`erratum_ilp_machine_states_free_index`). `IsMonolithicILPFeasible` uses consistent index `i`.
- `\eqref{eq:ilp_precedences_2}` (line 490) updated its RHS to `p_j - 1` over `t ∈ {1, ..., h}`,
  so dummy start `t_{n+1} = C_{\max}` is feasible, yet `\eqref{eq:ilp_obj}` (line 486) retains `+ 1`
  (`erratum_ilp_obj_makespan_offset`). `IsMonolithicILPFeasible` and `monolithicILPCmax` use
  `t ∈ {1, ..., h + 1}`, RHS `p_j`, and `(∑ t, t * xEnd t) - 1` (equivalent to `1..h` with RHS
  `p_j - 1` and unweighted `∑ t * xEnd t` whenever `Task` is nonempty).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary)

/-! ### 1. Forbidden warm-up and shut-down start windows -/

section BoundaryWindows

variable {Task Res : Type*}

/-- Forbidden initial start intervals `\text{StartTime} = \{1, ..., \min(h, 1 + T(\text{off},
\text{proc}))\}` (or all of `{1, ..., h}` when `T(\text{off}, \text{proc}) = ⊤`). -/
def ilpStartTimeFinset (I : RCPSPTOUInstance Task Res) : Finset ℕ :=
  match I.diagram.warmUpTime with
  | ⊤ => Finset.Icc 1 I.horizon
  | (t : ℕ) => Finset.Icc 1 (min I.horizon (1 + t))

lemma ilpStartTimeFinset_def (I : RCPSPTOUInstance Task Res) :
    ilpStartTimeFinset I =
      match I.diagram.warmUpTime with
      | ⊤ => Finset.Icc 1 I.horizon
      | (t : ℕ) => Finset.Icc 1 (min I.horizon (1 + t)) := rfl

lemma ilpStartTimeFinset_subset (I : RCPSPTOUInstance Task Res) :
    ilpStartTimeFinset I ⊆ Finset.Icc 1 I.horizon := by
  dsimp only [ilpStartTimeFinset]
  rcases h : I.diagram.warmUpTime with _ | t
  · simp
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    exact ⟨hi.1, hi.2.trans (min_le_left _ _)⟩

lemma not_mem_ilpStartTimeFinset_iff_of_coe {I : RCPSPTOUInstance Task Res} {T_up : ℕ}
    (h_up : I.diagram.transTime .off .proc = (T_up : WithTop ℕ))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 I.horizon) :
    i ∉ ilpStartTimeFinset I ↔ 2 + T_up ≤ i := by
  have hwu : I.diagram.warmUpTime = (T_up : WithTop ℕ) := h_up
  simp only [Finset.mem_Icc] at hi
  simp [ilpStartTimeFinset, hwu, hi.1, hi.2]
  omega

lemma two_le_of_not_mem_ilpStartTimeFinset {I : RCPSPTOUInstance Task Res}
    {i : ℕ} (hi : i ∈ Finset.Icc 1 I.horizon) (hnot : i ∉ ilpStartTimeFinset I) :
    2 ≤ i := by
  rcases h : I.diagram.warmUpTime with _ | t
  · simp [ilpStartTimeFinset, h, hi] at hnot
  · have ht : I.diagram.transTime .off .proc = (t : WithTop ℕ) := h
    have hpos := I.diagram.transTime_pos .off .proc t ht
    have hle := (not_mem_ilpStartTimeFinset_iff_of_coe ht hi).mp hnot
    omega

/-- Forbidden final start intervals `\text{EndTime} = \{h - T(\text{proc}, \text{off}) - p_j + 1,
..., h\}` (or all of `{1, ..., h}` when `T(\text{proc}, \text{off}) = ⊤`). -/
def ilpEndTimeFinset (I : RCPSPTOUInstance Task Res) (j : Task) : Finset ℕ :=
  match I.diagram.shutDownTime with
  | ⊤ => Finset.Icc 1 I.horizon
  | (t : ℕ) => Finset.Icc (I.horizon - t - I.procTime j + 1) I.horizon

lemma ilpEndTimeFinset_def (I : RCPSPTOUInstance Task Res) (j : Task) :
    ilpEndTimeFinset I j =
      match I.diagram.shutDownTime with
      | ⊤ => Finset.Icc 1 I.horizon
      | (t : ℕ) => Finset.Icc (I.horizon - t - I.procTime j + 1) I.horizon := rfl

lemma ilpEndTimeFinset_subset (I : RCPSPTOUInstance Task Res) (j : Task) :
    ilpEndTimeFinset I j ⊆ Finset.Icc 1 I.horizon := by
  dsimp only [ilpEndTimeFinset]
  rcases h : I.diagram.shutDownTime with _ | t
  · simp
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega

lemma not_mem_ilpEndTimeFinset_iff_of_coe {I : RCPSPTOUInstance Task Res} {T_down : ℕ}
    (h_down : I.diagram.transTime .proc .off = (T_down : WithTop ℕ))
    {j : Task} {i : ℕ} (hi : i ∈ Finset.Icc 1 I.horizon) :
    i ∉ ilpEndTimeFinset I j ↔ i + I.procTime j + T_down ≤ I.horizon := by
  have hp := I.procTime_pos j
  have hsd : I.diagram.shutDownTime = (T_down : WithTop ℕ) := h_down
  simp only [Finset.mem_Icc] at hi
  simp [ilpEndTimeFinset, hsd, hi.2]
  omega

lemma add_procTime_le_of_not_mem_ilpEndTimeFinset {I : RCPSPTOUInstance Task Res}
    {j : Task} {i : ℕ} (hi : i ∈ Finset.Icc 1 I.horizon) (hnot : i ∉ ilpEndTimeFinset I j) :
    i + I.procTime j ≤ I.horizon := by
  rcases h : I.diagram.shutDownTime with _ | t
  · simp [ilpEndTimeFinset, h, hi] at hnot
  · have ht : I.diagram.transTime .proc .off = (t : WithTop ℕ) := h
    have hle := (not_mem_ilpEndTimeFinset_iff_of_coe (j := j) ht hi).mp hnot
    omega

end BoundaryWindows

/-! ### 2. Monolithic time-indexed SPACES ILP feasibility and objectives -/

section MonolithicILPCmax

variable {Task Res : Type*}

/-- Repaired makespan expression `(∑_{t=1}^{h+1} t · xEnd_t) - 1` of the Section 3 monolithic
ILP. -/
def monolithicILPCmax (I : RCPSPTOUInstance Task Res) (xEnd : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 (I.horizon + 1), (t : ℝ) * xEnd t) - 1

lemma monolithicILPCmax_def (I : RCPSPTOUInstance Task Res) (xEnd : ℕ → ℝ) :
    monolithicILPCmax I xEnd =
      (∑ t ∈ Finset.Icc 1 (I.horizon + 1), (t : ℝ) * xEnd t) - 1 := rfl

end MonolithicILPCmax

section MonolithicILP

variable {Task Res : Type*} [Fintype Task]

/-- Feasibility predicate for the Section 3 compact monolithic SPACES ILP over 1-indexed binary
task start variables `x : Task → ℕ → ℝ`, dummy completion-sink variable `xEnd : ℕ → ℝ` over
`1..I.horizon + 1`, and SPACES segment variables `z : ℕ → ℕ → ℝ` (`1 ≤ l < m ≤ I.horizon + 1`).
Uses the repaired `x j i'` coverage indexing in `\eqref{eq:ilp_machine_states}` and the repaired
dummy-sink completion constraints (`RHS = p_j`, `t ∈ 1..I.horizon + 1`) in
`\eqref{eq:ilp_precedences_2}`. -/
def IsMonolithicILPFeasible (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ j : Task, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
    (∀ t ∈ Finset.Icc 1 (I.horizon + 1), IsBinary (xEnd t)) ∧
    (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      IsBinary (z l m)) ∧
    (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
    (∀ j : Task, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
    (∑ t ∈ Finset.Icc 1 (I.horizon + 1), xEnd t = 1) ∧
    (∀ (k : Res) (i : ℕ), i ∈ Finset.Icc 1 I.horizon →
      ∑ j : Task, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
        (I.req j k : ℝ) * x j i' ≤ (I.cap k : ℝ)) ∧
    (∀ u v : Task, (u, v) ∈ I.prec →
      ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x v t -
        ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x u t ≥ (I.procTime u : ℝ)) ∧
    (∀ i ∈ Finset.Icc 1 I.horizon,
      (∑ j ∈ energyTasksFinset I,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
        ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1) ∧
    (∀ j ∈ energyTasksFinset I,
      ∑ i ∈ ilpStartTimeFinset I ∪ ilpEndTimeFinset I j, x j i = 0) ∧
    (∀ j : Task,
      ∑ t ∈ Finset.Icc 1 (I.horizon + 1), (t : ℝ) * xEnd t -
        ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t ≥ (I.procTime j : ℝ))

lemma isMonolithicILPFeasible_def (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ) :
    IsMonolithicILPFeasible I x xEnd z =
      ((∀ j : Task, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
        (∀ t ∈ Finset.Icc 1 (I.horizon + 1), IsBinary (xEnd t)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          IsBinary (z l m)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
        (∀ j : Task, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
        (∑ t ∈ Finset.Icc 1 (I.horizon + 1), xEnd t = 1) ∧
        (∀ (k : Res) (i : ℕ), i ∈ Finset.Icc 1 I.horizon →
          ∑ j : Task, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
            (I.req j k : ℝ) * x j i' ≤ (I.cap k : ℝ)) ∧
        (∀ u v : Task, (u, v) ∈ I.prec →
          ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x v t -
            ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x u t ≥ (I.procTime u : ℝ)) ∧
        (∀ i ∈ Finset.Icc 1 I.horizon,
          (∑ j ∈ energyTasksFinset I,
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
            ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1) ∧
        (∀ j ∈ energyTasksFinset I,
          ∑ i ∈ ilpStartTimeFinset I ∪ ilpEndTimeFinset I j, x j i = 0) ∧
        (∀ j : Task,
          ∑ t ∈ Finset.Icc 1 (I.horizon + 1), (t : ℝ) * xEnd t -
            ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t ≥ (I.procTime j : ℝ))) := rfl

@[simp, grind =]
lemma isMonolithicILPFeasible_iff {I : RCPSPTOUInstance Task Res}
    {x : Task → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ} :
    IsMonolithicILPFeasible I x xEnd z ↔
      (∀ j : Task, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
        (∀ t ∈ Finset.Icc 1 (I.horizon + 1), IsBinary (xEnd t)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          IsBinary (z l m)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
        (∀ j : Task, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
        (∑ t ∈ Finset.Icc 1 (I.horizon + 1), xEnd t = 1) ∧
        (∀ (k : Res) (i : ℕ), i ∈ Finset.Icc 1 I.horizon →
          ∑ j : Task, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
            (I.req j k : ℝ) * x j i' ≤ (I.cap k : ℝ)) ∧
        (∀ u v : Task, (u, v) ∈ I.prec →
          ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x v t -
            ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x u t ≥ (I.procTime u : ℝ)) ∧
        (∀ i ∈ Finset.Icc 1 I.horizon,
          (∑ j ∈ energyTasksFinset I,
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
            ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1) ∧
        (∀ j ∈ energyTasksFinset I,
          ∑ i ∈ ilpStartTimeFinset I ∪ ilpEndTimeFinset I j, x j i = 0) ∧
        (∀ j : Task,
          ∑ t ∈ Finset.Icc 1 (I.horizon + 1), (t : ℝ) * xEnd t -
            ∑ t ∈ Finset.Icc 1 I.horizon, (t : ℝ) * x j t ≥ (I.procTime j : ℝ)) := Iff.rfl

/-- Total energy cost (TEC) term of the Section 3 monolithic ILP objective. -/
noncomputable def monolithicILPTEC (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) : ℝ :=
  spacesTilingTEC I x z

lemma monolithicILPTEC_def (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) :
    monolithicILPTEC I x z = spacesTilingTEC I x z := rfl

/-- Normalized bi-objective value of the Section 3 monolithic ILP. -/
noncomputable def monolithicILPObj (I : RCPSPTOUInstance Task Res) (α lbTEC lbRCPSP : ℝ)
    (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ) : ℝ :=
  α * (1 / lbTEC) * monolithicILPTEC I x z +
    (1 - α) * (1 / lbRCPSP) * monolithicILPCmax I xEnd

lemma monolithicILPObj_def (I : RCPSPTOUInstance Task Res) (α lbTEC lbRCPSP : ℝ)
    (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ) :
    monolithicILPObj I α lbTEC lbRCPSP x xEnd z =
      α * (1 / lbTEC) * monolithicILPTEC I x z +
        (1 - α) * (1 / lbRCPSP) * monolithicILPCmax I xEnd := rfl

end MonolithicILP

/-! ### 3. Soundness and completeness of the Section 3 Monolithic ILP -/

section Equivalence

variable {Task Res : Type*} [Fintype Task]

private lemma transTime_off_proc_ne_top_of_statePath {D : TransitionDiagram}
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    s₁ = .off → s₂ ≠ .off → D.transTime .off .proc ≠ ⊤ := by
  induction p with
  | nil => intro hs₁ hs₂; exact absurd hs₁ hs₂
  | @cons s' t' s'' p' d hd ih =>
    intro hs₁ hs₂
    by_cases hs' : s' = .off
    · subst hs'
      have hne : D.transTime .off s'' ≠ ⊤ := by rw [hd]; exact WithTop.coe_ne_top
      rcases h_out s'' hne with rfl | rfl
      · exact absurd rfl hs₂
      · exact hne
    · exact ih hs₁ hs'

private lemma warmUp_shutDown_ne_top_of_isProcInterval {D : TransitionDiagram}
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    s₁ = .off → s₂ = .off → ∀ {i : ℕ}, p.isProcInterval i →
      D.transTime .off .proc ≠ ⊤ ∧ D.transTime .proc .off ≠ ⊤ := by
  induction p with
  | nil =>
    intro _ _ i hi
    simp only [StatePath.isProcInterval_iff] at hi
    omega
  | @cons s' t' s'' p' d hd ih =>
    intro hs₁ hs₂ i hi
    subst hs₂
    simp only [StatePath.isProcInterval_iff] at hi
    by_cases hit' : i ≤ t'
    · have htr : p'.transAt i = (.proc, .proc) := by
        simpa [StatePath.transAt_cons_of_le p' hd hit'] using hi.2.2
      have hpi : p'.isProcInterval i := ⟨hi.1, hit', htr⟩
      by_cases hs' : s' = .off
      · exact ih hs₁ hs' hpi
      · refine ⟨transTime_off_proc_ne_top_of_statePath h_out p' hs₁ hs', ?_⟩
        have hne : D.transTime s' .off ≠ ⊤ := by rw [hd]; exact WithTop.coe_ne_top
        rcases h_in s' hne with rfl | rfl
        · exact absurd rfl hs'
        · exact hne
    · have htr := StatePath.transAt_cons_of_mem p' hd (by omega) hi.2.1
      rw [hi.2.2] at htr
      have hcontra : MachineState.off = MachineState.proc := (Prod.ext_iff.mp htr).2.symm
      cases hcontra

private lemma isSpacesTiling_of_isMonolithicILPFeasible {I : RCPSPTOUInstance Task Res}
    {x : Task → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hfeas : IsMonolithicILPFeasible I x xEnd z) : IsSpacesTiling I x z := by
  classical
  refine ⟨fun j _ i hi ↦ hfeas.1 j i hi, fun j _ ↦ hfeas.2.2.2.2.1 j, fun j hj i hi hx1 ↦ ?_,
    hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.1⟩
  have hzero := hfeas.2.2.2.2.2.2.2.2.2.1 j hj
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i' hi' ↦ ?_] at hzero
  · have hnot : i ∉ ilpStartTimeFinset I ∪ ilpEndTimeFinset I j := fun hmem ↦ by
      have := hzero i hmem
      linarith
    rw [Finset.mem_union, not_or] at hnot
    exact ⟨two_le_of_not_mem_ilpStartTimeFinset hi hnot.1,
      add_procTime_le_of_not_mem_ilpEndTimeFinset hi hnot.2⟩
  · have hsub : ilpStartTimeFinset I ∪ ilpEndTimeFinset I j ⊆ Finset.Icc 1 I.horizon :=
      Finset.union_subset (ilpStartTimeFinset_subset I) (ilpEndTimeFinset_subset I j)
    exact (hfeas.1 j i' (hsub hi')).nonneg

/-- **Monolithic ILP soundness**: every feasible solution `(x, xEnd, z)` of the Section 3
monolithic SPACES ILP over a positive horizon `0 < I.horizon` with unit processing self-loop
`T(proc, proc) = 1` reconstructs a fully feasible schedule-and-trajectory pair `(σ, p)` satisfying
`IsFullFeasible I σ p`, matching 1-indexed start indicators `x j (σ j + 1) = 1`, exact TEC
equality `p.energyCost I.energyCost = monolithicILPTEC I x z`, and makespan bound
`(makespan I σ : ℝ) ≤ monolithicILPCmax I xEnd`. -/
theorem isFullFeasible_of_isMonolithicILPFeasible (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hfeas : IsMonolithicILPFeasible I x xEnd z) :
    ∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsFullFeasible I σ p ∧
        (∀ j : Task, x j (σ j + 1) = 1) ∧
        p.energyCost I.energyCost = monolithicILPTEC I x z ∧
        (makespan I σ : ℝ) ≤ monolithicILPCmax I xEnd := by
  classical
  have hs_ex : ∀ j : Task, ∃ s : ℕ, (s ∈ Finset.Icc 1 I.horizon ∧ x j s = 1) ∧
      ∀ s' : ℕ, s' ∈ Finset.Icc 1 I.horizon ∧ x j s' = 1 → s' = s := by
    intro j
    obtain ⟨s, hs, huniq⟩ := exists_unique_binary_one_Icc (hfeas.1 j) (hfeas.2.2.2.2.1 j)
    exact ⟨s, hs, huniq⟩
  choose s₁ hs₁_spec hs₁_uniq using hs_ex
  obtain ⟨tEnd, htEnd_spec, htEnd_uniq⟩ :=
    exists_unique_binary_one_Icc hfeas.2.1 hfeas.2.2.2.2.2.1
  let σ : Task → ℕ := fun j ↦ s₁ j - 1
  have hs₁_ge1 : ∀ j : Task, 1 ≤ s₁ j := fun j ↦ (Finset.mem_Icc.mp (hs₁_spec j).1).1
  have hσ_succ : ∀ j : Task, σ j + 1 = s₁ j := fun j ↦ Nat.sub_add_cancel (hs₁_ge1 j)
  have hx_zero : ∀ j : Task, ∀ i ∈ Finset.Icc 1 I.horizon, i ≠ s₁ j → x j i = 0 := by
    intro j i hi hne
    exact (hfeas.1 j i hi).eq_zero_of_ne_one fun h1 ↦ hne (hs₁_uniq j i ⟨hi, h1⟩)
  have hx_eval : ∀ (j : Task) (f : ℕ → ℝ),
      ∑ i ∈ Finset.Icc 1 I.horizon, f i * x j i = f (s₁ j) := by
    intro j f
    rw [Finset.sum_eq_single (s₁ j)]
    · rw [(hs₁_spec j).2, mul_one]
    · intro i hi hne; rw [hx_zero j i hi hne, mul_zero]
    · intro hnot; exact absurd (hs₁_spec j).1 hnot
  have hxEnd_eval : ∑ t ∈ Finset.Icc 1 (I.horizon + 1), (t : ℝ) * xEnd t = (tEnd : ℝ) := by
    rw [Finset.sum_eq_single tEnd]
    · rw [htEnd_spec.2, mul_one]
    · intro t ht hne
      have h0 : xEnd t = 0 :=
        (hfeas.2.1 t ht).eq_zero_of_ne_one fun h1 ↦ hne (htEnd_uniq t ⟨ht, h1⟩)
      rw [h0, mul_zero]
    · intro hnot; exact absurd htEnd_spec.1 hnot
  have hcomp_tEnd : ∀ j : Task, σ j + I.procTime j + 1 ≤ tEnd := by
    intro j
    have hdum := hfeas.2.2.2.2.2.2.2.2.2.2 j
    rw [hxEnd_eval, hx_eval j (fun t ↦ (t : ℝ))] at hdum
    have hle : s₁ j + I.procTime j ≤ tEnd := by
      exact_mod_cast (by linarith : (s₁ j : ℝ) + (I.procTime j : ℝ) ≤ (tEnd : ℝ))
    have hσj := hσ_succ j
    omega
  have htEnd_le : tEnd ≤ I.horizon + 1 := (Finset.mem_Icc.mp htEnd_spec.1).2
  have hrcpsp : IsRCPSPFeasible I σ := by
    refine ⟨fun j ↦ ?_, fun u v huv ↦ ?_, fun k i hi ↦ ?_⟩
    · have := hcomp_tEnd j; omega
    · have hpr := hfeas.2.2.2.2.2.2.2.1 u v huv
      rw [hx_eval v (fun t ↦ (t : ℝ)), hx_eval u (fun t ↦ (t : ℝ))] at hpr
      have hle : s₁ u + I.procTime u ≤ s₁ v := by
        exact_mod_cast (by linarith : (s₁ u : ℝ) + (I.procTime u : ℝ) ≤ (s₁ v : ℝ))
      have hσu := hσ_succ u
      have hσv := hσ_succ v
      omega
    · have hi' : i ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ((mem_horizonSet).mp hi)
      have hcap := hfeas.2.2.2.2.2.2.1 k i hi'
      have hrow : ∀ j : Task,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, (I.req j k : ℝ) * x j i' =
            if j ∈ activeTasksAt I σ i then (I.req j k : ℝ) else 0 := by
        intro j
        by_cases hmem : j ∈ activeTasksAt I σ i
        · have hwin : s₁ j ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i := by
            rw [← hσ_succ j]
            exact (mem_activeTasksAt_iff_mem_Icc_max I σ i j).mp hmem
          simp only [hmem, ↓reduceIte]
          rw [Finset.sum_eq_single (s₁ j)]
          · rw [(hs₁_spec j).2, mul_one]
          · intro i' hi'' hne
            have hm := Finset.mem_Icc.mp hi''
            have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
              Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm.1,
                hm.2.trans (Finset.mem_Icc.mp hi').2⟩
            rw [hx_zero j i' hi'H hne, mul_zero]
          · intro hnot; exact absurd hwin hnot
        · have hwin : s₁ j ∉ Finset.Icc (max 1 (i + 1 - I.procTime j)) i := by
            intro hmem'
            rw [← hσ_succ j] at hmem'
            exact hmem ((mem_activeTasksAt_iff_mem_Icc_max I σ i j).mpr hmem')
          simp only [hmem, ↓reduceIte]
          refine Finset.sum_eq_zero fun i' hi'' ↦ ?_
          have hm := Finset.mem_Icc.mp hi''
          have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
            Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm.1,
              hm.2.trans (Finset.mem_Icc.mp hi').2⟩
          have hne : i' ≠ s₁ j := fun heq ↦ hwin (heq ▸ hi'')
          rw [hx_zero j i' hi'H hne, mul_zero]
      have hsum_eq :
          (∑ j : Task, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
            (I.req j k : ℝ) * x j i') =
            ((∑ j ∈ activeTasksAt I σ i, I.req j k : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hrow j, ← Finset.sum_filter]
        have hfilt : (Finset.univ : Finset Task).filter (fun j ↦ j ∈ activeTasksAt I σ i) =
            activeTasksAt I σ i := by
          ext j; simp
        rw [hfilt, Nat.cast_sum]
      rw [hsum_eq] at hcap
      exact_mod_cast hcap
  obtain ⟨sTil, p, hsTil_spec, hp_start, hp_end, hp_proc, hp_cost⟩ :=
    exists_statePath_of_isSpacesTiling I hpos hproc
      (isSpacesTiling_of_isMonolithicILPFeasible hfeas)
  have hsTil_eq : ∀ j ∈ energyTasksFinset I, sTil j = s₁ j := fun j hj ↦
    hs₁_uniq j (sTil j) (hsTil_spec j hj)
  refine ⟨σ, p, ⟨hrcpsp, hp_start, hp_end, fun j hj i hi ↦ ?_⟩, fun j ↦ ?_, ?_, ?_⟩
  · have hjF : j ∈ energyTasksFinset I := (mem_energyTasksFinset I).mpr hj
    have hseq : sTil j - 1 = σ j := by rw [hsTil_eq j hjF, ← hσ_succ j]; omega
    have hmem : i ∈ Finset.Icc ((sTil j - 1) + 1) ((sTil j - 1) + I.procTime j) := by
      rw [hseq]; exact hi
    exact hp_proc j hjF i hmem
  · rw [hσ_succ j]; exact (hs₁_spec j).2
  · exact hp_cost
  · rw [monolithicILPCmax_def, hxEnd_eval]
    have ht1 : 1 ≤ tEnd := (Finset.mem_Icc.mp htEnd_spec.1).1
    have hmk : makespan I σ + 1 ≤ tEnd := by
      by_cases hne : (Finset.univ : Finset Task).Nonempty
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
          fun j ↦ σ j + I.procTime j
        rw [makespan_def, hj₀]
        exact hcomp_tEnd j₀
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [makespan_def, hne, Finset.sup_empty, Nat.bot_eq_zero, zero_add]
        exact ht1
    have hmk_real : (makespan I σ : ℝ) + 1 ≤ (tEnd : ℝ) := by exact_mod_cast hmk
    linarith

/-- Corollary of `isFullFeasible_of_isMonolithicILPFeasible` when `Task` is nonempty, where
`0 < I.horizon` follows automatically from `∑ i ∈ Icc 1 I.horizon, x j i = 1`. -/
theorem isFullFeasible_of_isMonolithicILPFeasible_nonempty [Nonempty Task]
    (I : RCPSPTOUInstance Task Res) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hfeas : IsMonolithicILPFeasible I x xEnd z) :
    ∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsFullFeasible I σ p ∧
        (∀ j : Task, x j (σ j + 1) = 1) ∧
        p.energyCost I.energyCost = monolithicILPTEC I x z ∧
        (makespan I σ : ℝ) ≤ monolithicILPCmax I xEnd := by
  have hpos : 0 < I.horizon := by
    by_contra h0
    have hz : I.horizon = 0 := by omega
    obtain ⟨j₀⟩ := ‹Nonempty Task›
    have hsum := hfeas.2.2.2.2.1 j₀
    have hemp : Finset.Icc 1 I.horizon = ∅ := by
      ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty] at hsum
    linarith
  exact isFullFeasible_of_isMonolithicILPFeasible I hpos hproc hfeas

/-- **Monolithic ILP completeness**: every fully feasible schedule-and-trajectory pair `(σ, p)`
satisfying `T(proc, proc) = 1` and single-entry/exit `.off ↔ .proc` diagram conditions yields a
Section 3 monolithic ILP solution `(x, xEnd, z)` with `monolithicILPTEC I x z ≤
p.energyCost I.energyCost` and exact makespan `monolithicILPCmax I xEnd = makespan I σ`. -/
theorem isMonolithicILPFeasible_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p) :
    ∃ (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsMonolithicILPFeasible I x xEnd z ∧
        (∀ j : Task, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 ↔ i = σ j + 1) ∧
        (∀ t ∈ Finset.Icc 1 (I.horizon + 1), xEnd t = 1 ↔ t = makespan I σ + 1) ∧
        monolithicILPTEC I x z ≤ p.energyCost I.energyCost ∧
        monolithicILPCmax I xEnd = (makespan I σ : ℝ) := by
  classical
  obtain ⟨x₀, z, htil, hx₀, htec⟩ := exists_spacesTiling_of_isFullFeasible I hproc hfeas
  let x : Task → ℕ → ℝ :=
    fun j i ↦ if j ∈ energyTasksFinset I then x₀ j i else if i = σ j + 1 then 1 else 0
  let xEnd : ℕ → ℝ := fun t ↦ if t = makespan I σ + 1 then 1 else 0
  have hx_iff : ∀ j : Task, ∀ i ∈ Finset.Icc 1 I.horizon, x j i = 1 ↔ i = σ j + 1 := by
    intro j i hi
    by_cases hj : j ∈ energyTasksFinset I
    · simp only [x, hj, ↓reduceIte]
      exact hx₀ j hj i hi
    · simp only [x, hj, ↓reduceIte]
      split_ifs with hσ
      · simp [hσ]
      · simp [hσ]
  have hx_bin : ∀ j : Task, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i) := by
    intro j i hi
    by_cases hj : j ∈ energyTasksFinset I
    · simp only [x, hj, ↓reduceIte]
      exact htil.1 j hj i hi
    · simp only [x, hj, ↓reduceIte]
      exact Optimization.isBinary_ite (i = σ j + 1)
  have hσ_mem : ∀ j : Task, σ j + 1 ∈ Finset.Icc 1 I.horizon := fun j ↦ by
    have := I.procTime_pos j
    have := hfeas.1.within_horizon j
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx_zero : ∀ j : Task, ∀ i ∈ Finset.Icc 1 I.horizon, i ≠ σ j + 1 → x j i = 0 := by
    intro j i hi hne
    exact (hx_bin j i hi).eq_zero_of_ne_one fun h1 ↦ hne ((hx_iff j i hi).mp h1)
  have hx_eval : ∀ (j : Task) (f : ℕ → ℝ),
      ∑ i ∈ Finset.Icc 1 I.horizon, f i * x j i = f (σ j + 1) := by
    intro j f
    rw [Finset.sum_eq_single (σ j + 1)]
    · rw [(hx_iff j (σ j + 1) (hσ_mem j)).mpr rfl, mul_one]
    · intro i hi hne; rw [hx_zero j i hi hne, mul_zero]
    · intro hnot; exact absurd (hσ_mem j) hnot
  have hmk_mem : makespan I σ + 1 ∈ Finset.Icc 1 (I.horizon + 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by have := hfeas.1.makespan_le_horizon; omega⟩
  have hxEnd_eval :
      ∑ t ∈ Finset.Icc 1 (I.horizon + 1), (t : ℝ) * xEnd t = ((makespan I σ + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_eq_single (makespan I σ + 1)]
    · simp [xEnd]
    · intro t _ hne; simp [xEnd, hne]
    · intro hnot; exact absurd hmk_mem hnot
  refine ⟨x, xEnd, z, ?_, hx_iff, fun t _ ↦ by dsimp [xEnd]; split_ifs <;> simp [*], ?_, ?_⟩
  · refine ⟨hx_bin, fun t _ ↦ Optimization.isBinary_ite _, htil.2.2.2.1, htil.2.2.2.2.1,
      fun j ↦ ?_, ?_, fun k i hi ↦ ?_, fun u v huv ↦ ?_, ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
    · simpa using hx_eval j (fun _ ↦ 1)
    · rw [Finset.sum_eq_single (makespan I σ + 1)]
      · simp [xEnd]
      · intro t _ hne; simp [xEnd, hne]
      · intro hnot; exact absurd hmk_mem hnot
    · have hiH : i ∈ horizonSet I.horizon := (mem_horizonSet).mpr (Finset.mem_Icc.mp hi)
      have hcap := hfeas.1.cap_le k hiH
      have hrow : ∀ j : Task,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, (I.req j k : ℝ) * x j i' =
            if j ∈ activeTasksAt I σ i then (I.req j k : ℝ) else 0 := by
        intro j
        by_cases hmem : j ∈ activeTasksAt I σ i
        · have hwin : σ j + 1 ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i :=
            (mem_activeTasksAt_iff_mem_Icc_max I σ i j).mp hmem
          simp only [hmem, ↓reduceIte]
          rw [Finset.sum_eq_single (σ j + 1)]
          · rw [(hx_iff j (σ j + 1) (hσ_mem j)).mpr rfl, mul_one]
          · intro i' hi' hne
            have hm := Finset.mem_Icc.mp hi'
            have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
              Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm.1,
                hm.2.trans (Finset.mem_Icc.mp hi).2⟩
            rw [hx_zero j i' hi'H hne, mul_zero]
          · intro hnot; exact absurd hwin hnot
        · have hwin : σ j + 1 ∉ Finset.Icc (max 1 (i + 1 - I.procTime j)) i := fun hm ↦
            hmem ((mem_activeTasksAt_iff_mem_Icc_max I σ i j).mpr hm)
          simp only [hmem, ↓reduceIte]
          refine Finset.sum_eq_zero fun i' hi' ↦ ?_
          have hm := Finset.mem_Icc.mp hi'
          have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
            Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm.1,
              hm.2.trans (Finset.mem_Icc.mp hi).2⟩
          have hne : i' ≠ σ j + 1 := fun heq ↦ hwin (heq ▸ hi')
          rw [hx_zero j i' hi'H hne, mul_zero]
      have hsum_eq :
          (∑ j : Task, ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i,
            (I.req j k : ℝ) * x j i') =
            ((∑ j ∈ activeTasksAt I σ i, I.req j k : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hrow j, ← Finset.sum_filter]
        have hfilt : (Finset.univ : Finset Task).filter (fun j ↦ j ∈ activeTasksAt I σ i) =
            activeTasksAt I σ i := by
          ext j; simp
        rw [hfilt, Nat.cast_sum]
      rw [hsum_eq]
      exact_mod_cast hcap
    · rw [hx_eval v (fun t ↦ (t : ℝ)), hx_eval u (fun t ↦ (t : ℝ))]
      have hpr : σ u + I.procTime u ≤ σ v := hfeas.1.prec_le huv
      have hpr_real : ((σ u + 1 : ℕ) : ℝ) + (I.procTime u : ℝ) ≤ ((σ v + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (σ u + 1) + I.procTime u ≤ σ v + 1)
      linarith
    · intro i hi
      have hcov := htil.2.2.2.2.2 i hi
      have heq_sum :
          (∑ j ∈ energyTasksFinset I,
            ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') =
          (∑ j ∈ energyTasksFinset I,
            ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x₀ j i') :=
        Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i' _ ↦ by
          simp only [x, hj, ↓reduceIte]
      rw [heq_sum]
      exact hcov
    · have hj_set : j ∈ energyTasks I := (mem_energyTasksFinset I).mp hj
      have hp := I.procTime_pos j
      have hproc_i := hfeas.2.2.2 j hj_set (σ j + 1)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      obtain ⟨hne_up, hne_down⟩ :=
        warmUp_shutDown_ne_top_of_isProcInterval h_out h_in p rfl rfl hproc_i
      obtain ⟨T_up, h_up⟩ := Option.ne_none_iff_exists'.mp hne_up
      obtain ⟨T_down, h_down⟩ := Option.ne_none_iff_exists'.mp hne_down
      have hstart := start_ge_warmup_of_isFullFeasible hfeas h_out h_up hj_set
      have hend := completion_add_shutdown_le_horizon_of_isFullFeasible hfeas h_in h_down hj_set
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiH : i ∈ Finset.Icc 1 I.horizon :=
        Finset.union_subset (ilpStartTimeFinset_subset I) (ilpEndTimeFinset_subset I j) hi
      have hne : i ≠ σ j + 1 := by
        rintro rfl
        rcases Finset.mem_union.mp hi with hs | he
        · have hge := (not_mem_ilpStartTimeFinset_iff_of_coe h_up (hσ_mem j)).mpr (by omega)
          exact hge hs
        · have hle :=
            (not_mem_ilpEndTimeFinset_iff_of_coe (j := j) h_down (hσ_mem j)).mpr (by omega)
          exact hle he
      exact hx_zero j i hiH hne
    · rw [hxEnd_eval, hx_eval j (fun t ↦ (t : ℝ))]
      have hle := completionTime_le_makespan I σ j
      rw [completionTime_def] at hle
      have hnat : (σ j + 1) + I.procTime j ≤ makespan I σ + 1 := by omega
      have hreal : ((σ j + 1 : ℕ) : ℝ) + (I.procTime j : ℝ) ≤ ((makespan I σ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
  · rw [monolithicILPTEC_def, spacesTilingTEC_def]
    have heq_sum :
        (∑ j ∈ energyTasksFinset I,
            ∑ i ∈ Finset.Icc 1 I.horizon, jobEnergyCost I j (i - 1) * x j i) =
          (∑ j ∈ energyTasksFinset I,
            ∑ i ∈ Finset.Icc 1 I.horizon, jobEnergyCost I j (i - 1) * x₀ j i) :=
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp only [x, hj, ↓reduceIte]
    rw [heq_sum]
    exact htec
  · rw [monolithicILPCmax_def, hxEnd_eval, Nat.cast_add, Nat.cast_one]
    ring

/-- Monotone bi-objective correspondence: the Section 3 monolithic ILP solution produced by
`isMonolithicILPFeasible_of_isFullFeasible` has normalized objective at most `combinedObj`. -/
theorem monolithicILPObj_le_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p) :
    ∃ (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsMonolithicILPFeasible I x xEnd z ∧
        monolithicILPObj I α lbTEC lbRCPSP x xEnd z ≤
          combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) := by
  obtain ⟨x, xEnd, z, hmilp, _, _, htec, hcmax⟩ :=
    isMonolithicILPFeasible_of_isFullFeasible I hproc h_out h_in hfeas
  refine ⟨x, xEnd, z, hmilp, ?_⟩
  rw [monolithicILPObj_def, hcmax]
  exact combinedObj_mono hα0 hα1 htec_pos hrcpsp_pos htec le_rfl

private lemma monolithicILPCmax_eq_nat_of_isMonolithicILPFeasible
    {I : RCPSPTOUInstance Task Res}
    {x : Task → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hfeas : IsMonolithicILPFeasible I x xEnd z) :
    ∃ c : ℕ, monolithicILPCmax I xEnd = (c : ℝ) := by
  obtain ⟨tEnd, htEnd_spec, htEnd_uniq⟩ :=
    exists_unique_binary_one_Icc hfeas.2.1 hfeas.2.2.2.2.2.1
  refine ⟨tEnd - 1, ?_⟩
  rw [monolithicILPCmax_def]
  have hxEnd_eval : ∑ t ∈ Finset.Icc 1 (I.horizon + 1), (t : ℝ) * xEnd t = (tEnd : ℝ) := by
    rw [Finset.sum_eq_single tEnd]
    · rw [htEnd_spec.2, mul_one]
    · intro t ht hne
      have h0 : xEnd t = 0 :=
        (hfeas.2.1 t ht).eq_zero_of_ne_one fun h1 ↦ hne (htEnd_uniq t ⟨ht, h1⟩)
      rw [h0, mul_zero]
    · intro hnot; exact absurd htEnd_spec.1 hnot
  have ht1 : 1 ≤ tEnd := (Finset.mem_Icc.mp htEnd_spec.1).1
  rw [hxEnd_eval, Nat.cast_sub ht1, Nat.cast_one]

/-- Soundness bi-objective bound: every Section 3 monolithic ILP solution `(x, xEnd, z)` over
`0 < I.horizon` with `T(proc, proc) = 1` reconstructs a full feasible pair `(σ, p)` whose
normalized bi-objective value `combinedObj` is at most `monolithicILPObj`. -/
theorem combinedObj_le_monolithicILPObj_of_isMonolithicILPFeasible
    (I : RCPSPTOUInstance Task Res) (hpos : 0 < I.horizon)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {xEnd : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hfeas : IsMonolithicILPFeasible I x xEnd z) :
    ∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsFullFeasible I σ p ∧
        combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) ≤
          monolithicILPObj I α lbTEC lbRCPSP x xEnd z := by
  obtain ⟨σ, p, hfull, _, htec, hcmax⟩ :=
    isFullFeasible_of_isMonolithicILPFeasible I hpos hproc hfeas
  obtain ⟨c, hc⟩ := monolithicILPCmax_eq_nat_of_isMonolithicILPFeasible hfeas
  have hcmax_nat : makespan I σ ≤ c := by
    rw [hc] at hcmax
    exact_mod_cast hcmax
  refine ⟨σ, p, hfull, ?_⟩
  rw [monolithicILPObj_def, hc, ← combinedObj_def]
  exact combinedObj_mono hα0 hα1 htec_pos hrcpsp_pos htec.le hcmax_nat

/-- **Section 3 Monolithic ILP Feasibility Equivalence**: over `0 < I.horizon`,
`T(proc, proc) = 1`, and single-entry/exit `.off ↔ .proc` transition conditions, existence of a
full feasible schedule-and-trajectory pair `(σ, p)` is equivalent to existence of a feasible
Section 3 monolithic ILP solution `(x, xEnd, z)`. -/
theorem isFullFeasible_iff_monolithicILP (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc) :
    (∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
        IsFullFeasible I σ p) ↔
      ∃ (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
        IsMonolithicILPFeasible I x xEnd z := by
  constructor
  · rintro ⟨σ, p, hfeas⟩
    obtain ⟨x, xEnd, z, hmilp, _, _, _, _⟩ :=
      isMonolithicILPFeasible_of_isFullFeasible I hproc h_out h_in hfeas
    exact ⟨x, xEnd, z, hmilp⟩
  · rintro ⟨x, xEnd, z, hfeas⟩
    obtain ⟨σ, p, hfull, _, _, _⟩ :=
      isFullFeasible_of_isMonolithicILPFeasible I hpos hproc hfeas
    exact ⟨σ, p, hfull⟩

/-- **Section 3 Monolithic ILP Bi-Objective Equivalence**: over `0 < I.horizon`,
`T(proc, proc) = 1`, single-entry/exit `.off ↔ .proc` transition conditions, and valid
normalization weights `0 ≤ α ≤ 1`, `0 < lbTEC`, `0 < lbRCPSP`, attaining normalized objective at
most `v` under `IsFullFeasible` is equivalent to attaining `monolithicILPObj ≤ v` under
`IsMonolithicILPFeasible`. -/
theorem isFullFeasible_obj_le_iff_monolithicILP (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP) (v : ℝ) :
    (∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
        IsFullFeasible I σ p ∧
          combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) ≤ v) ↔
      ∃ (x : Task → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
        IsMonolithicILPFeasible I x xEnd z ∧
          monolithicILPObj I α lbTEC lbRCPSP x xEnd z ≤ v := by
  constructor
  · rintro ⟨σ, p, hfeas, hle⟩
    obtain ⟨x, xEnd, z, hmilp, hobj⟩ :=
      monolithicILPObj_le_of_isFullFeasible I hα0 hα1 htec_pos hrcpsp_pos hproc h_out h_in hfeas
    exact ⟨x, xEnd, z, hmilp, hobj.trans hle⟩
  · rintro ⟨x, xEnd, z, hfeas, hle⟩
    obtain ⟨σ, p, hfull, hobj⟩ :=
      combinedObj_le_monolithicILPObj_of_isMonolithicILPFeasible I hpos hα0 hα1
        htec_pos hrcpsp_pos hproc hfeas
    exact ⟨σ, p, hfull, hobj.trans hle⟩

/-- Concrete non-vacuity witness for the 8-task, 3-resource, 16-interval illustrative instance:
`exampleInstance` admits a feasible Section 3 monolithic ILP solution `(x, xEnd, z)` matching
`exampleSchedule` (`x j (exampleSchedule j + 1) = 1`), with `monolithicILPCmax = 12` and
`monolithicILPTEC ≤ 172`. -/
theorem example_monolithic_ilp_witness :
    ∃ (x : Fin 8 → ℕ → ℝ) (xEnd : ℕ → ℝ) (z : ℕ → ℕ → ℝ),
      IsMonolithicILPFeasible exampleInstance x xEnd z ∧
        (∀ j : Fin 8, x j (exampleSchedule j + 1) = 1) ∧
        monolithicILPTEC exampleInstance x z ≤ 172 ∧
        monolithicILPCmax exampleInstance xEnd = 12 := by
  have hproc : exampleInstance.diagram.transTime .proc .proc = (1 : ℕ) := rfl
  have h_out : ∀ s', exampleInstance.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc := by
    intro s' hs'
    cases s' with
    | proc => exact Or.inr rfl
    | idle => exact absurd (rfl : exampleDiagram.transTime .off .idle = ⊤) hs'
    | off => exact Or.inl rfl
  have h_in : ∀ s, exampleInstance.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc := by
    intro s hs
    cases s with
    | proc => exact Or.inr rfl
    | idle => exact absurd (rfl : exampleDiagram.transTime .idle .off = ⊤) hs
    | off => exact Or.inl rfl
  obtain ⟨x, xEnd, z, hmilp, hx, _, htec, hcmax⟩ :=
    isMonolithicILPFeasible_of_isFullFeasible exampleInstance hproc h_out h_in
      isFullFeasible_example
  refine ⟨x, xEnd, z, hmilp, fun j ↦ ?_, ?_, ?_⟩
  · have hmem : exampleSchedule j + 1 ∈ Finset.Icc 1 exampleInstance.horizon := by
      fin_cases j <;> decide
    exact (hx j _ hmem).mpr rfl
  · exact htec.trans_eq energyCost_example
  · rw [hcmax, makespan_example]
    norm_num

end Equivalence

end Papers.arxiv_2601_06542
