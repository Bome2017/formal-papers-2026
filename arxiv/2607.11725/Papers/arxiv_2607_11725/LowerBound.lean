module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Dhivya Dharshini Kannan, Wei
   Zhang, "SLAB: Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in
   PPVC Module Factories", arXiv:2607.11725 (v2), https://arxiv.org/abs/2607.11725. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11725.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lag-Augmented Admissible Lower Bound and Telescoping Dense Reward

This module formalizes the recursive lag-augmented completion-time lower bound, its admissibility
and terminal tightness, its comparison against the classical lag-free bound, its zero-preserving
scale equivariance, and the undiscounted telescoping PPO return identity from `arXiv:2607.11725v2`
under standard Lean axioms:

1. **Partial schedules and feasible completions (`PartialSchedule`, `IsCompletion`,
   `IsCompletionAt`)**:
   partial schedule states at decision time `t ≥ 0` recording which operations are scheduled and
   their realized completions, together with unconditional feasible completions `IsCompletion`
   (matching `Proposition 1` at `t = 0`), decision-clock extensions `IsCompletionAt`, and
   integration with `RolloutState`.
2. **Lag-augmented lower bound and admissibility (`opLowerBound`, `makespanLowerBound`)**:
   the recursive estimate
   `\hat{c}_{i,j} = \max(\hat{c}_{i,j-1} + \ell_{i,j-1}, t) + \min_k p_{i,j,k}`
   seeded with realized completions on scheduled operations (which reduces identically to
   `Equation (4)` at `t = 0`), aggregate bound `\hat{C}_{\max}`, admissibility
   `\hat{C}_{\max} ≤ C_{\max}` on every feasible completion, and exact tightness
   `\hat{C}_{\max} = C_{\max}` at episode termination.
3. **Lag-free comparison, scale equivariance, and telescoping PPO return**:
   reduction to the classical lag-free FJSP lower bound when `\ell ≡ 0`, dominance
   `\hat{C}^{\mathrm{free}}_{\max} ≤ \hat{C}_{\max} ≤ C_{\max}` with a strict-tightening witness
   on `ganttInstance`, zero-preserving positive scale equivariance (`FJSPInstance.scale`), and
   telescoping undiscounted episode return `\sum_{step} r_{step} = \hat{C}_{\max}(s_0) - C_{\max}`.

## Main declarations

- `Papers.arxiv_2607_11725.PartialSchedule`: partial schedule state at decision instant `t`.
- `Papers.arxiv_2607_11725.PartialSchedule.IsCompletion`,
  `Papers.arxiv_2607_11725.PartialSchedule.IsCompletionAt`: unconditional and decision-clock
  feasible full-schedule extensions of a partial schedule.
- `Papers.arxiv_2607_11725.PartialSchedule.opLowerBound`,
  `Papers.arxiv_2607_11725.PartialSchedule.jobLowerBound`,
  `Papers.arxiv_2607_11725.PartialSchedule.makespanLowerBound`: recursive lag-augmented operation,
  module, and factory makespan lower bounds.
- `Papers.arxiv_2607_11725.PartialSchedule.opLowerBound_le_completionTime`,
  `Papers.arxiv_2607_11725.PartialSchedule.makespanLowerBound_le_makespan`,
  `Papers.arxiv_2607_11725.PartialSchedule.makespanLowerBound_le_makespan_of_isCompletion`,
  `Papers.arxiv_2607_11725.PartialSchedule.makespanLowerBound_eq_makespan_of_isComplete`:
  admissibility and terminal tightness of `\hat{C}_{\max}`.
- `Papers.arxiv_2607_11725.PartialSchedule.lagFreeMakespanLowerBound`,
  `Papers.arxiv_2607_11725.PartialSchedule.makespanLowerBound_eq_lagFree_of_lag_zero`,
  `Papers.arxiv_2607_11725.PartialSchedule.lagFreeMakespanLowerBound_le_makespanLowerBound`,
  `Papers.arxiv_2607_11725.PartialSchedule.ganttInstance_lagFree_strictly_looser`: reduction at
  `\ell = 0`, dominance over the lag-free estimate, and strict tightening on `ganttInstance`.
- `Papers.arxiv_2607_11725.stepReward`,
  `Papers.arxiv_2607_11725.sum_stepReward_eq_sub_makespan`: dense per-step reward
  `r_t = \hat{C}_{\max}(s_t) - \hat{C}_{\max}(s_{t+1})` and undiscounted (`\gamma = 1`) telescoping
  episode return `\hat{C}_{\max}(s_0) - C_{\max}`.
- `Papers.arxiv_2607_11725.PartialSchedule.makespanLowerBound_scale`: zero-preserving positive
  scale equivariance of `\hat{C}_{\max}`.

## Source correspondence

- `main.tex` (`arXiv:2607.11725v2`), Section IV-B (`main.tex:469–512`):
  Equation (4) (`PartialSchedule.opLowerBound`, `PartialSchedule.makespanLowerBound`),
  Proposition 1 (`PartialSchedule.makespanLowerBound_le_makespan_of_isCompletion`,
  `PartialSchedule.makespanLowerBound_le_makespan`, and
  `PartialSchedule.makespanLowerBound_eq_makespan_of_isComplete`), and the lag-free comparison
  (`PartialSchedule.makespanLowerBound_eq_lagFree_of_lag_zero`,
  `PartialSchedule.lagFreeMakespanLowerBound_le_makespanLowerBound`).
- `main.tex`, Sections IV-A and IV-B (`main.tex:455–512`) and `alg_rollout.tex`
  (`Algorithm 1`, lines 29–34): `stepReward`, `sum_stepReward_eq_sub_makespan`, and the auxiliary
  positive homogeneity lemma `PartialSchedule.makespanLowerBound_scale`.
-/

public section

namespace Papers.arxiv_2607_11725

/-! ### Partial Schedules and Feasible Completions -/

/-- A partial schedule at decision instant `decisionTime` (`t ≥ 0`), recording which operations are
already scheduled (`isScheduled i j : Bool`) and their realized completion times `realizedComp i j`.
-/
structure PartialSchedule {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) where
  /-- Current decision clock `t`. -/
  decisionTime : ℝ
  /-- Nonnegativity of the decision clock `0 ≤ t`. -/
  decisionTime_nonneg : 0 ≤ decisionTime
  /-- Boolean indicator of whether operation `O_{i,j}` has already been scheduled. -/
  isScheduled : ∀ (i : Fin n), Fin (inst.opCount i) → Bool
  /-- Realized physical completion times `c_{i,j}` of scheduled operations. -/
  realizedComp : ∀ (i : Fin n), Fin (inst.opCount i) → ℝ
  /-- Realized completion times of scheduled operations are nonnegative. -/
  realizedComp_nonneg : ∀ (i : Fin n) (j : Fin (inst.opCount i)),
    isScheduled i j = true → 0 ≤ realizedComp i j

namespace PartialSchedule

variable {n m nOpTypes nStationTypes : ℕ}
  {inst : FJSPInstance n m nOpTypes nStationTypes}

/-- Canonical `PartialSchedule` induced by a constructive `RolloutState` at decision clock `t ≥ 0`.
-/
@[expose]
def ofRolloutState (st : RolloutState inst) (hinv : st.Invariant) (t : ℝ) (ht : 0 ≤ t) :
    PartialSchedule inst where
  decisionTime := t
  decisionTime_nonneg := ht
  isScheduled i j := decide (j.1 < st.nextOp i)
  realizedComp i j := st.sched.completionTime i j
  realizedComp_nonneg i j h := by
    have hsch : st.IsScheduled i j := of_decide_eq_true (p := j.1 < st.nextOp i) h
    exact le_trans (hinv.startTime_nonneg i j hsch) (st.sched.startTime_le_completionTime i j)

/-- Empty initial partial schedule at `t = 0` before any operation is scheduled. -/
@[expose]
def initial (inst : FJSPInstance n m nOpTypes nStationTypes) : PartialSchedule inst where
  decisionTime := 0
  decisionTime_nonneg := le_rfl
  isScheduled _ _ := false
  realizedComp _ _ := 0
  realizedComp_nonneg _ _ h := by cases h

/-- A full schedule `sched` is a feasible completion of `ps` from decision instant `ps.decisionTime`
if `sched` is FJSP-TL feasible, agrees with `ps.realizedComp` on every scheduled operation, and
starts every unscheduled operation at or after `ps.decisionTime`. -/
@[expose]
def IsCompletionAt (ps : PartialSchedule inst) (sched : Schedule inst) : Prop :=
  sched.IsFeasible ∧
    (∀ (i : Fin n) (j : Fin (inst.opCount i)),
      ps.isScheduled i j = true → sched.completionTime i j = ps.realizedComp i j) ∧
    (∀ (i : Fin n) (j : Fin (inst.opCount i)),
      ps.isScheduled i j = false → ps.decisionTime ≤ sched.startTime i j)

lemma isCompletionAt_def (ps : PartialSchedule inst) (sched : Schedule inst) :
    ps.IsCompletionAt sched =
      (sched.IsFeasible ∧
        (∀ (i : Fin n) (j : Fin (inst.opCount i)),
          ps.isScheduled i j = true → sched.completionTime i j = ps.realizedComp i j) ∧
        (∀ (i : Fin n) (j : Fin (inst.opCount i)),
          ps.isScheduled i j = false → ps.decisionTime ≤ sched.startTime i j)) := rfl

/-- At `initial inst` (`t = 0`, no scheduled operations), every FJSP-TL feasible schedule is a
valid completion. -/
theorem isCompletionAt_initial_iff (sched : Schedule inst) :
    (initial inst).IsCompletionAt sched ↔ sched.IsFeasible := by
  refine ⟨fun h ↦ h.1, fun hfeas ↦ ⟨hfeas, ?_, ?_⟩⟩
  · intro _ _ h; cases h
  · intro i j _
    exact hfeas.1.2 i j

/-- Unconditional feasible completion of a partial schedule `ps` (`main.tex`, `Proposition 1`):
`sched` is FJSP-TL feasible and agrees with `ps.realizedComp` on every scheduled operation.
At `ps.decisionTime = 0`, this coincides with `ps.IsCompletionAt sched`. -/
@[expose]
def IsCompletion (ps : PartialSchedule inst) (sched : Schedule inst) : Prop :=
  sched.IsFeasible ∧
    ∀ (i : Fin n) (j : Fin (inst.opCount i)),
      ps.isScheduled i j = true → sched.completionTime i j = ps.realizedComp i j

lemma isCompletion_def (ps : PartialSchedule inst) (sched : Schedule inst) :
    ps.IsCompletion sched =
      (sched.IsFeasible ∧
        ∀ (i : Fin n) (j : Fin (inst.opCount i)),
          ps.isScheduled i j = true → sched.completionTime i j = ps.realizedComp i j) := rfl

/-- At `ps.decisionTime = 0`, `ps.IsCompletionAt sched` coincides with unconditional feasible
completion `ps.IsCompletion sched`, because feasibility already ensures `0 ≤ sched.startTime`. -/
theorem isCompletionAt_iff_isCompletion_of_decisionTime_eq_zero
    {ps : PartialSchedule inst} (ht : ps.decisionTime = 0) (sched : Schedule inst) :
    ps.IsCompletionAt sched ↔ ps.IsCompletion sched := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun i j _ ↦ ?_⟩⟩
  rw [ht]
  exact h.1.1.2 i j

/-- Episode termination predicate: every operation of every module is marked scheduled. -/
@[expose]
def IsComplete (ps : PartialSchedule inst) : Prop :=
  ∀ (i : Fin n) (j : Fin (inst.opCount i)), ps.isScheduled i j = true

/-- A constructive `RolloutState` induces a complete `PartialSchedule` iff `st.IsComplete` holds. -/
theorem isComplete_ofRolloutState_iff (st : RolloutState inst) (hinv : st.Invariant) (t : ℝ)
    (ht : 0 ≤ t) :
    (ofRolloutState st hinv t ht).IsComplete ↔ st.IsComplete := by
  refine ⟨fun h i ↦ ?_, fun h i j ↦ ?_⟩
  · apply le_antisymm (st.nextOp_le i)
    by_contra hlt
    push Not at hlt
    have hsch := h i ⟨st.nextOp i, hlt⟩
    dsimp [ofRolloutState] at hsch
    exact Nat.lt_irrefl _ (of_decide_eq_true (p := st.nextOp i < st.nextOp i) hsch)
  · dsimp [ofRolloutState]
    rw [h i]
    exact decide_eq_true j.2

/-- Any constructive rollout continuation from `st` to a complete state `stEnd` via eligible
dispatch trace `trace` yields a feasible completion `stEnd.sched` of
`ofRolloutState st hinv t ht` whenever every newly scheduled operation starts at or after `t`
(for example when `t = 0`, or when `t ≤ st.jobReady i` or `t ≤ st.stationFree k` for unscheduled
dispatches). -/
theorem isCompletionAt_ofRolloutState_trace (st : RolloutState inst) (hinv : st.Invariant)
    (t : ℝ) (ht : 0 ≤ t) (trace : List (Fin n × Fin m))
    (hcomp : (executeDispatchTrace inst st trace).IsComplete)
    (ht_unsched : ∀ (i : Fin n) (j : Fin (inst.opCount i)),
      ¬ st.IsScheduled i j → t ≤ (executeDispatchTrace inst st trace).sched.startTime i j) :
    (ofRolloutState st hinv t ht).IsCompletionAt (executeDispatchTrace inst st trace).sched := by
  have hpreserve : ∀ (tr : List (Fin n × Fin m)) (s : RolloutState inst),
      s.Invariant →
      ∀ (i : Fin n) (j : Fin (inst.opCount i)),
        s.IsScheduled i j →
        (executeDispatchTrace inst s tr).sched.completionTime i j =
          s.sched.completionTime i j := by
    intro tr
    induction tr with
    | nil =>
      intro s _ _ _ _
      rfl
    | cons act rest ih =>
      rcases act with ⟨i₀, k₀⟩
      intro s hs i j hsch
      rw [executeDispatchTrace_cons]
      split_ifs with hi₀ hk₀
      · obtain ⟨hsch', hcmp_step⟩ := s.step_preserves_scheduled i₀ hi₀ k₀ hsch
        exact (ih (s.step i₀ hi₀ k₀) (hs.step i₀ hi₀ hk₀) i j hsch').trans hcmp_step
      · exact ih s hs i j hsch
      · exact ih s hs i j hsch
  refine ⟨RolloutState.isFeasible_of_complete (invariant_executeDispatchTrace inst st hinv trace)
      hcomp,
    fun i j hsch ↦ ?_, fun i j hunsched ↦ ?_⟩
  · have hlt : st.IsScheduled i j := of_decide_eq_true (p := j.1 < st.nextOp i) hsch
    exact hpreserve trace st hinv i j hlt
  · have hnlt : ¬ st.IsScheduled i j := of_decide_eq_false (p := j.1 < st.nextOp i) hunsched
    exact ht_unsched i j hnlt

/-! ### Recursive Lag-Augmented Completion Lower Bound (`Equation (4)`) -/

/-- Auxiliary recursion along route indices `k < inst.opCount i` defining the lag-augmented
completion lower bound `\hat{c}_{i,k}`:
- if `O_{i,k}` is scheduled, `\hat{c}_{i,k} = c_{i,k}` (`realizedComp`);
- if `O_{i,k}` is unscheduled and `k = 0`, `\hat{c}_{i,0} = \max(0, t) + \min_m p_{i,0,m}` (matching
  the paper's convention `\hat{c}_{i,0} = \ell_{i,0} = 0` in 1-indexed notation);
- if `O_{i,k}` is unscheduled and `k = k' + 1`,
  `\hat{c}_{i,k'+1} = \max(\hat{c}_{i,k'} + \ell_{i,k'}, t) + \min_m p_{i,k'+1,m}`. -/
@[expose]
noncomputable def opLowerBoundAux (ps : PartialSchedule inst) (i : Fin n) :
    (k : ℕ) → (hk : k < inst.opCount i) → ℝ
  | 0, hk =>
    if ps.isScheduled i ⟨0, hk⟩ then
      ps.realizedComp i ⟨0, hk⟩
    else
      max 0 ps.decisionTime + inst.minProcTime i ⟨0, hk⟩
  | k + 1, hk =>
    if ps.isScheduled i ⟨k + 1, hk⟩ then
      ps.realizedComp i ⟨k + 1, hk⟩
    else
      let hk' : k < inst.opCount i := Nat.lt_of_succ_lt hk
      max (opLowerBoundAux ps i k hk' + inst.lag i ⟨k, hk'⟩) ps.decisionTime +
        inst.minProcTime i ⟨k + 1, hk⟩

/-- Lag-augmented completion-time lower bound `\hat{c}_{i,j}` for operation `O_{i,j}`. -/
@[expose]
noncomputable def opLowerBound (ps : PartialSchedule inst) (i : Fin n)
    (j : Fin (inst.opCount i)) : ℝ :=
  ps.opLowerBoundAux i j.1 j.2

lemma opLowerBound_def (ps : PartialSchedule inst) (i : Fin n) (j : Fin (inst.opCount i)) :
    ps.opLowerBound i j = ps.opLowerBoundAux i j.1 j.2 := rfl

/-- On any scheduled operation `O_{i,j}`, `opLowerBound` equals the seeded realized completion
`ps.realizedComp i j`. -/
@[simp, grind =]
theorem opLowerBound_of_scheduled (ps : PartialSchedule inst) {i : Fin n}
    {j : Fin (inst.opCount i)} (h : ps.isScheduled i j = true) :
    ps.opLowerBound i j = ps.realizedComp i j := by
  rcases j with ⟨k, hk⟩
  cases k <;> simp [opLowerBound_def, opLowerBoundAux, h]

/-- On an unscheduled initial operation `O_{i,0}`,
`\hat{c}_{i,0} = \max(0, t) + \min_{m ∈ \mathcal{M}_{i,0}} p_{i,0,m}`. -/
theorem opLowerBound_zero_of_unscheduled (ps : PartialSchedule inst) {i : Fin n}
    (h0 : 0 < inst.opCount i) (h : ps.isScheduled i ⟨0, h0⟩ = false) :
    ps.opLowerBound i ⟨0, h0⟩ = max 0 ps.decisionTime + inst.minProcTime i ⟨0, h0⟩ := by
  rw [ps.opLowerBound_def]
  simp [opLowerBoundAux, h]

/-- On an unscheduled successor operation `O_{i, k+1}`,
`\hat{c}_{i, k+1} = \max(\hat{c}_{i,k} + \ell_{i,k}, t) + \min_m p_{i,k+1,m}`. -/
theorem opLowerBound_succ_of_unscheduled (ps : PartialSchedule inst) {i : Fin n}
    {k : ℕ} (hk : k + 1 < inst.opCount i) (h : ps.isScheduled i ⟨k + 1, hk⟩ = false) :
    ps.opLowerBound i ⟨k + 1, hk⟩ =
      max (ps.opLowerBound i ⟨k, Nat.lt_of_succ_lt hk⟩ +
          inst.lag i ⟨k, Nat.lt_of_succ_lt hk⟩) ps.decisionTime +
        inst.minProcTime i ⟨k + 1, hk⟩ := by
  rw [ps.opLowerBound_def]
  simp [opLowerBound_def, opLowerBoundAux, h]

/-- Every operation's lower bound `\hat{c}_{i,j}` is nonnegative. -/
theorem opLowerBound_nonneg (ps : PartialSchedule inst) (i : Fin n)
    (j : Fin (inst.opCount i)) : 0 ≤ ps.opLowerBound i j := by
  rcases j with ⟨k, hk⟩
  rw [opLowerBound_def]
  cases k with
  | zero =>
    dsimp [opLowerBoundAux]
    split_ifs with h
    · exact ps.realizedComp_nonneg i ⟨0, hk⟩ h
    · exact add_nonneg (le_max_left 0 _) (inst.minProcTime_nonneg i ⟨0, hk⟩)
  | succ k =>
    dsimp [opLowerBoundAux]
    split_ifs with h
    · exact ps.realizedComp_nonneg i ⟨k + 1, hk⟩ h
    · exact add_nonneg (le_trans ps.decisionTime_nonneg (le_max_right _ _))
        (inst.minProcTime_nonneg i ⟨k + 1, hk⟩)

/-- At `ps.decisionTime = 0`, an unscheduled initial operation `O_{i,0}` satisfies
`\hat{c}_{i,0} = \min_{m ∈ \mathcal{M}_{i,0}} p_{i,0,m}` (matching `main.tex`, Equation (4)
with `\hat{c}_{i,0} = \ell_{i,0} = 0` in 1-indexed notation). -/
theorem opLowerBound_zero_of_unscheduled_of_decisionTime_eq_zero
    {ps : PartialSchedule inst} (ht : ps.decisionTime = 0) {i : Fin n}
    (h0 : 0 < inst.opCount i) (h : ps.isScheduled i ⟨0, h0⟩ = false) :
    ps.opLowerBound i ⟨0, h0⟩ = inst.minProcTime i ⟨0, h0⟩ := by
  rw [ps.opLowerBound_zero_of_unscheduled h0 h, ht, max_self, zero_add]

/-- At `ps.decisionTime = 0`, an unscheduled successor operation `O_{i, k+1}` satisfies the
exact `Equation (4)` recursion
`\hat{c}_{i, k+1} = \hat{c}_{i,k} + \ell_{i,k} + \min_{m ∈ \mathcal{M}_{i,k+1}} p_{i,k+1,m}`. -/
theorem opLowerBound_succ_of_unscheduled_of_decisionTime_eq_zero
    {ps : PartialSchedule inst} (ht : ps.decisionTime = 0) {i : Fin n}
    {k : ℕ} (hk : k + 1 < inst.opCount i) (h : ps.isScheduled i ⟨k + 1, hk⟩ = false) :
    ps.opLowerBound i ⟨k + 1, hk⟩ =
      ps.opLowerBound i ⟨k, Nat.lt_of_succ_lt hk⟩ +
        inst.lag i ⟨k, Nat.lt_of_succ_lt hk⟩ +
        inst.minProcTime i ⟨k + 1, hk⟩ := by
  rw [ps.opLowerBound_succ_of_unscheduled hk h, ht,
    max_eq_left (add_nonneg (ps.opLowerBound_nonneg i _) (inst.lag_nonneg i _))]

/-- Terminal completion lower bound `\hat{c}_{i, n_i}` of module `i` (`0` if `n_i = 0`). -/
@[expose]
noncomputable def jobLowerBound (ps : PartialSchedule inst) (i : Fin n) : ℝ :=
  if h : 0 < inst.opCount i then
    ps.opLowerBound i ⟨inst.opCount i - 1, Nat.sub_lt h Nat.zero_lt_one⟩
  else 0

lemma jobLowerBound_def (ps : PartialSchedule inst) (i : Fin n) :
    ps.jobLowerBound i =
      if h : 0 < inst.opCount i then
        ps.opLowerBound i ⟨inst.opCount i - 1, Nat.sub_lt h Nat.zero_lt_one⟩
      else 0 := rfl

/-- Aggregate lag-augmented factory makespan lower bound `\hat{C}_{\max} = \max_i \hat{c}_{i, n_i}`.
-/
@[expose]
noncomputable def makespanLowerBound (ps : PartialSchedule inst) : ℝ :=
  Finset.univ.fold max 0 ps.jobLowerBound

lemma makespanLowerBound_def (ps : PartialSchedule inst) :
    ps.makespanLowerBound = Finset.univ.fold max 0 ps.jobLowerBound := rfl

/-- `makespanLowerBound` is always nonnegative. -/
theorem makespanLowerBound_nonneg (ps : PartialSchedule inst) : 0 ≤ ps.makespanLowerBound := by
  rw [ps.makespanLowerBound_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every module's terminal lower bound is at most `ps.makespanLowerBound`. -/
theorem jobLowerBound_le_makespanLowerBound (ps : PartialSchedule inst) (i : Fin n) :
    ps.jobLowerBound i ≤ ps.makespanLowerBound := by
  rw [makespanLowerBound_def, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

/-- Upper-bound characterization of `ps.makespanLowerBound` for `B ≥ 0`. -/
theorem makespanLowerBound_le_iff (ps : PartialSchedule inst) {B : ℝ} (hB : 0 ≤ B) :
    ps.makespanLowerBound ≤ B ↔ ∀ i : Fin n, ps.jobLowerBound i ≤ B := by
  rw [makespanLowerBound_def, Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hB, fun i _ ↦ h i⟩⟩

/-! ### Proposition 1: Admissibility and Terminal Tightness (`main.tex:487–491`) -/

/-- Operation-level admissibility: for any partial schedule `ps` and any feasible completion `sched`
of `ps` at `ps.decisionTime`, `\hat{c}_{i,j} ≤ c_{i,j}` for every operation `O_{i,j}`. -/
theorem opLowerBound_le_completionTime {ps : PartialSchedule inst} {sched : Schedule inst}
    (hcomp : ps.IsCompletionAt sched) (i : Fin n) (j : Fin (inst.opCount i)) :
    ps.opLowerBound i j ≤ sched.completionTime i j := by
  rcases j with ⟨k, hk⟩
  rw [opLowerBound_def]
  induction k with
  | zero =>
    dsimp [opLowerBoundAux]
    cases hsch : ps.isScheduled i ⟨0, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ht : ps.decisionTime ≤ sched.startTime i ⟨0, hk⟩ := hcomp.2.2 i ⟨0, hk⟩ hsch
      have hs0 : 0 ≤ sched.startTime i ⟨0, hk⟩ := hcomp.1.1.2 i ⟨0, hk⟩
      have hp : inst.minProcTime i ⟨0, hk⟩ ≤
          inst.procTime i ⟨0, hk⟩ (sched.station i ⟨0, hk⟩) :=
        inst.minProcTime_le (hcomp.1.1.1 i ⟨0, hk⟩)
      rw [Schedule.completionTime_def]
      exact add_le_add (max_le hs0 ht) hp
    · simp only [↓reduceIte]
      exact (hcomp.2.1 i ⟨0, hk⟩ hsch).ge
  | succ k ih =>
    dsimp [opLowerBoundAux]
    cases hsch : ps.isScheduled i ⟨k + 1, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hk' : k < inst.opCount i := Nat.lt_of_succ_lt hk
      have hprev : ps.opLowerBoundAux i k hk' ≤ sched.completionTime i ⟨k, hk'⟩ := ih hk'
      have hprec : sched.completionTime i ⟨k, hk'⟩ + inst.lag i ⟨k, hk'⟩ ≤
          sched.startTime i ⟨k + 1, hk⟩ := hcomp.1.2.1 i k hk
      have ht : ps.decisionTime ≤ sched.startTime i ⟨k + 1, hk⟩ := hcomp.2.2 i ⟨k + 1, hk⟩ hsch
      have hp : inst.minProcTime i ⟨k + 1, hk⟩ ≤
          inst.procTime i ⟨k + 1, hk⟩ (sched.station i ⟨k + 1, hk⟩) :=
        inst.minProcTime_le (hcomp.1.1.1 i ⟨k + 1, hk⟩)
      rw [Schedule.completionTime_def]
      refine add_le_add (max_le ?_ ht) hp
      linarith
    · simp only [↓reduceIte]
      exact (hcomp.2.1 i ⟨k + 1, hk⟩ hsch).ge

/-- Admissibility (`Proposition 1`, part 1): for any partial schedule `ps` and any feasible
completion `sched` of `ps` at `ps.decisionTime`, the lag-augmented lower bound satisfies
`\hat{C}_{\max} ≤ C_{\max}`. -/
theorem makespanLowerBound_le_makespan {ps : PartialSchedule inst} {sched : Schedule inst}
    (hcomp : ps.IsCompletionAt sched) :
    ps.makespanLowerBound ≤ sched.makespan := by
  rw [ps.makespanLowerBound_le_iff sched.makespan_nonneg]
  intro i
  refine le_trans ?_ (sched.jobCompletion_le_makespan i)
  rw [jobLowerBound_def, Schedule.jobCompletion_def]
  split_ifs with h
  · exact ps.opLowerBound_le_completionTime hcomp i _
  · exact le_rfl

/-- Literal `Proposition 1` (`main.tex:487–491`): at `ps.decisionTime = 0`, for any partial
schedule `ps` and any unconditional feasible completion `sched` extending `ps.realizedComp`,
`\hat{C}_{\max} ≤ C_{\max}`. -/
theorem makespanLowerBound_le_makespan_of_isCompletion
    {ps : PartialSchedule inst} (ht : ps.decisionTime = 0) {sched : Schedule inst}
    (hcomp : ps.IsCompletion sched) :
    ps.makespanLowerBound ≤ sched.makespan :=
  ps.makespanLowerBound_le_makespan
    ((ps.isCompletionAt_iff_isCompletion_of_decisionTime_eq_zero ht sched).mpr hcomp)

/-- Terminal tightness (`Proposition 1`, part 2): when every operation is scheduled
(`ps.IsComplete`) and seeded with the realized completions of `sched`, `\hat{C}_{\max} = C_{\max}`.
-/
theorem makespanLowerBound_eq_makespan_of_isComplete {ps : PartialSchedule inst}
    {sched : Schedule inst} (hfull : ps.IsComplete)
    (hseed : ∀ (i : Fin n) (j : Fin (inst.opCount i)),
      ps.realizedComp i j = sched.completionTime i j) :
    ps.makespanLowerBound = sched.makespan := by
  rw [makespanLowerBound_def, Schedule.makespan_def]
  congr 1
  ext i
  rw [jobLowerBound_def, Schedule.jobCompletion_def]
  split_ifs with h
  · rw [ps.opLowerBound_of_scheduled (hfull i _), hseed]
  · rfl

/-! ### Classical Lag-Free Lower Bound Comparison and Scale Equivariance -/

/-- Projection of `ps : PartialSchedule inst` onto the lag-free instance `inst.withoutLags`. -/
@[expose]
def toWithoutLags (ps : PartialSchedule inst) : PartialSchedule inst.withoutLags where
  decisionTime := ps.decisionTime
  decisionTime_nonneg := ps.decisionTime_nonneg
  isScheduled := ps.isScheduled
  realizedComp := ps.realizedComp
  realizedComp_nonneg := ps.realizedComp_nonneg

/-- Classical lag-free FJSP completion lower bound obtained by evaluating `opLowerBound` on the
lag-free projection `inst.withoutLags`. -/
@[expose]
noncomputable def lagFreeOpLowerBound (ps : PartialSchedule inst) (i : Fin n)
    (j : Fin (inst.opCount i)) : ℝ :=
  ps.toWithoutLags.opLowerBound i j

/-- Aggregate lag-free makespan lower bound `\hat{C}^{\mathrm{free}}_{\max}` omitting post-operation
lags from the residual relaxation. -/
@[expose]
noncomputable def lagFreeMakespanLowerBound (ps : PartialSchedule inst) : ℝ :=
  ps.toWithoutLags.makespanLowerBound

/-- When `\ell ≡ 0`, the lag-augmented lower bound reduces identically to the classical lag-free
FJSP lower bound. -/
theorem makespanLowerBound_eq_lagFree_of_lag_zero
    (hlag : ∀ (i : Fin n) (j : Fin (inst.opCount i)), inst.lag i j = 0)
    (ps : PartialSchedule inst) :
    ps.makespanLowerBound = ps.lagFreeMakespanLowerBound := by
  have hop : ∀ (i : Fin n) (k : ℕ) (hk : k < inst.opCount i),
      ps.opLowerBoundAux i k hk = ps.toWithoutLags.opLowerBoundAux i k hk := by
    intro i k
    induction k with
    | zero =>
      intro hk
      change (if ps.isScheduled i ⟨0, hk⟩ = true then ps.realizedComp i ⟨0, hk⟩
          else max 0 ps.decisionTime + inst.minProcTime i ⟨0, hk⟩) =
        if ps.isScheduled i ⟨0, hk⟩ = true then ps.realizedComp i ⟨0, hk⟩
        else max 0 ps.decisionTime + inst.minProcTime i ⟨0, hk⟩
      rfl
    | succ k ih =>
      intro hk
      have hk' : k < inst.opCount i := Nat.lt_of_succ_lt hk
      change (if ps.isScheduled i ⟨k + 1, hk⟩ = true then ps.realizedComp i ⟨k + 1, hk⟩
          else max (ps.opLowerBoundAux i k hk' + inst.lag i ⟨k, hk'⟩) ps.decisionTime +
            inst.minProcTime i ⟨k + 1, hk⟩) =
        if ps.isScheduled i ⟨k + 1, hk⟩ = true then ps.realizedComp i ⟨k + 1, hk⟩
        else max (ps.toWithoutLags.opLowerBoundAux i k hk' + 0) ps.decisionTime +
          inst.minProcTime i ⟨k + 1, hk⟩
      rw [ih hk', hlag i ⟨k, hk'⟩]
  rw [makespanLowerBound_def, lagFreeMakespanLowerBound, makespanLowerBound_def]
  congr 1
  ext i
  change ps.jobLowerBound i =
    if h : 0 < inst.opCount i then
      ps.toWithoutLags.opLowerBoundAux i (inst.opCount i - 1) (Nat.sub_lt h Nat.zero_lt_one)
    else 0
  rw [jobLowerBound_def]
  split_ifs with h
  · exact hop i _ _
  · rfl

/-- Dominance over the lag-free estimate (`main.tex`, `Section IV-B`): omitting the lag term yields
a systematically looser (smaller or equal) lower bound
`\hat{C}^{\mathrm{free}}_{\max} ≤ \hat{C}_{\max}`, while both remain admissible lower bounds on any
feasible completion `C_{\max}`. -/
theorem lagFreeMakespanLowerBound_le_makespanLowerBound (ps : PartialSchedule inst) :
    ps.lagFreeMakespanLowerBound ≤ ps.makespanLowerBound := by
  have hop : ∀ (i : Fin n) (k : ℕ) (hk : k < inst.opCount i),
      ps.toWithoutLags.opLowerBoundAux i k hk ≤ ps.opLowerBoundAux i k hk := by
    intro i k
    induction k with
    | zero =>
      intro hk
      exact le_rfl
    | succ k ih =>
      intro hk
      have hk' : k < inst.opCount i := Nat.lt_of_succ_lt hk
      change (if ps.isScheduled i ⟨k + 1, hk⟩ = true then ps.realizedComp i ⟨k + 1, hk⟩
          else max (ps.toWithoutLags.opLowerBoundAux i k hk' + 0) ps.decisionTime +
            inst.minProcTime i ⟨k + 1, hk⟩) ≤
        if ps.isScheduled i ⟨k + 1, hk⟩ = true then ps.realizedComp i ⟨k + 1, hk⟩
        else max (ps.opLowerBoundAux i k hk' + inst.lag i ⟨k, hk'⟩) ps.decisionTime +
          inst.minProcTime i ⟨k + 1, hk⟩
      cases ps.isScheduled i ⟨k + 1, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hprev := ih hk'
        have hlag := inst.lag_nonneg i ⟨k, hk'⟩
        exact add_le_add (max_le_max_right ps.decisionTime (by linarith)) le_rfl
      · simp
  rw [lagFreeMakespanLowerBound, ps.toWithoutLags.makespanLowerBound_le_iff
    ps.makespanLowerBound_nonneg]
  intro i
  refine le_trans ?_ (ps.jobLowerBound_le_makespanLowerBound i)
  change (if h : 0 < inst.opCount i then
      ps.toWithoutLags.opLowerBoundAux i (inst.opCount i - 1) (Nat.sub_lt h Nat.zero_lt_one)
    else 0) ≤ ps.jobLowerBound i
  rw [jobLowerBound_def]
  split_ifs with h
  · exact hop i _ _
  · exact le_rfl

/-- Concrete strict-tightening witness on `ganttInstance` at `t = 0`: the lag-free initial lower
bound is `5` (`p_{0,0} + p_{0,1} = 3 + 2`), whereas the lag-augmented initial lower bound is `8`
(`p_{0,0} + ℓ_{0,0} + p_{0,1} = 3 + 3 + 2`), strictly tighter (`5 < 8`) and matching the optimal
FJSP-TL makespan `8`. -/
theorem ganttInstance_lagFree_strictly_looser :
    (initial ganttInstance).lagFreeMakespanLowerBound = 5 ∧
      (initial ganttInstance).makespanLowerBound = 8 ∧
      (initial ganttInstance).lagFreeMakespanLowerBound <
        (initial ganttInstance).makespanLowerBound := by
  let j00 : Fin (ganttInstance.opCount 0) := ⟨0, by decide⟩
  let j01 : Fin (ganttInstance.opCount 0) := ⟨1, by decide⟩
  let j10 : Fin (ganttInstance.opCount 1) := ⟨0, by decide⟩
  have hmp00 : ganttInstance.minProcTime 0 j00 = 3 := ganttInstance_minProcTime_00
  have hmp01 : ganttInstance.minProcTime 0 j01 = 2 := ganttInstance_minProcTime_01
  have hmp10 : ganttInstance.minProcTime 1 j10 = 3 := ganttInstance_minProcTime_10
  have hlag : (initial ganttInstance).makespanLowerBound = 8 := by
    have hj0 : (initial ganttInstance).jobLowerBound 0 = 8 := by
      have hpos : 0 < ganttInstance.opCount 0 := by decide
      rw [jobLowerBound_def]
      simp only [hpos, ↓reduceDIte]
      change max ((max 0 0 + ganttInstance.minProcTime 0 j00) + ganttInstance.lag 0 j00) 0 +
          ganttInstance.minProcTime 0 j01 = 8
      have hl00 : ganttInstance.lag 0 j00 = 3 := rfl
      rw [hmp00, hmp01, hl00]
      norm_num
    have hj1 : (initial ganttInstance).jobLowerBound 1 = 3 := by
      have hpos : 0 < ganttInstance.opCount 1 := by decide
      rw [jobLowerBound_def]
      simp only [hpos, ↓reduceDIte]
      change max 0 0 + ganttInstance.minProcTime 1 j10 = 3
      rw [hmp10]
      norm_num
    apply le_antisymm
    · rw [(initial ganttInstance).makespanLowerBound_le_iff (by norm_num)]
      intro i
      fin_cases i
      · change (initial ganttInstance).jobLowerBound 0 ≤ 8; linarith
      · change (initial ganttInstance).jobLowerBound 1 ≤ 8; linarith
    · have hle := (initial ganttInstance).jobLowerBound_le_makespanLowerBound 0
      linarith
  have hfree : (initial ganttInstance).lagFreeMakespanLowerBound = 5 := by
    let psF := (initial ganttInstance).toWithoutLags
    change psF.makespanLowerBound = 5
    have hj0 : psF.jobLowerBound 0 = 5 := by
      have hpos : 0 < ganttInstance.withoutLags.opCount 0 := by decide
      rw [jobLowerBound_def]
      simp only [hpos, ↓reduceDIte]
      change max ((max 0 0 + ganttInstance.minProcTime 0 j00) + 0) 0 +
          ganttInstance.minProcTime 0 j01 = 5
      rw [hmp00, hmp01]
      norm_num
    have hj1 : psF.jobLowerBound 1 = 3 := by
      have hpos : 0 < ganttInstance.withoutLags.opCount 1 := by decide
      rw [jobLowerBound_def]
      simp only [hpos, ↓reduceDIte]
      change max 0 0 + ganttInstance.minProcTime 1 j10 = 3
      rw [hmp10]
      norm_num
    apply le_antisymm
    · rw [psF.makespanLowerBound_le_iff (by norm_num)]
      intro i
      fin_cases i
      · change psF.jobLowerBound 0 ≤ 5; linarith
      · change psF.jobLowerBound 1 ≤ 5; linarith
    · have hle := psF.jobLowerBound_le_makespanLowerBound 0
      linarith
  exact ⟨hfree, hlag, by linarith⟩

/-- Scale a partial schedule by a common factor `α ≥ 0` on `inst.scale α hα`. -/
@[expose]
def scale (ps : PartialSchedule inst) (α : ℝ) (hα : 0 ≤ α) :
    PartialSchedule (inst.scale α hα) where
  decisionTime := α * ps.decisionTime
  decisionTime_nonneg := mul_nonneg hα ps.decisionTime_nonneg
  isScheduled := ps.isScheduled
  realizedComp i j := α * ps.realizedComp i j
  realizedComp_nonneg i j h := mul_nonneg hα (ps.realizedComp_nonneg i j h)

/-- Zero-preserving positive scale equivariance (`Section IV-B`): scaling processing times,
post-operation lags, decision clock, and realized completions by `α ≥ 0` scales `\hat{C}_{\max}`
by `α`. -/
theorem makespanLowerBound_scale (ps : PartialSchedule inst) (α : ℝ) (hα : 0 ≤ α) :
    (ps.scale α hα).makespanLowerBound = α * ps.makespanLowerBound := by
  have hop : ∀ (i : Fin n) (k : ℕ) (hk : k < inst.opCount i),
      (ps.scale α hα).opLowerBoundAux i k hk = α * ps.opLowerBoundAux i k hk := by
    intro i k
    induction k with
    | zero =>
      intro hk
      let j0s : Fin ((inst.scale α hα).opCount i) := ⟨0, hk⟩
      have hmp : (inst.scale α hα).minProcTime i j0s = α * inst.minProcTime i ⟨0, hk⟩ :=
        inst.minProcTime_scale α hα i ⟨0, hk⟩
      change (if ps.isScheduled i ⟨0, hk⟩ = true then α * ps.realizedComp i ⟨0, hk⟩
          else max 0 (α * ps.decisionTime) + (inst.scale α hα).minProcTime i j0s) =
        α * if ps.isScheduled i ⟨0, hk⟩ = true then ps.realizedComp i ⟨0, hk⟩
          else max 0 ps.decisionTime + inst.minProcTime i ⟨0, hk⟩
      rw [hmp]
      cases ps.isScheduled i ⟨0, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmax : max (0 : ℝ) (α * ps.decisionTime) = α * max 0 ps.decisionTime := by
          rw [mul_max_of_nonneg 0 ps.decisionTime hα, mul_zero]
        rw [hmax, ← mul_add]
      · simp
    | succ k ih =>
      intro hk
      have hk' : k < inst.opCount i := Nat.lt_of_succ_lt hk
      let jks : Fin ((inst.scale α hα).opCount i) := ⟨k + 1, hk⟩
      have hmp : (inst.scale α hα).minProcTime i jks = α * inst.minProcTime i ⟨k + 1, hk⟩ :=
        inst.minProcTime_scale α hα i ⟨k + 1, hk⟩
      change (if ps.isScheduled i ⟨k + 1, hk⟩ = true then α * ps.realizedComp i ⟨k + 1, hk⟩
          else max ((ps.scale α hα).opLowerBoundAux i k hk' + α * inst.lag i ⟨k, hk'⟩)
              (α * ps.decisionTime) +
            (inst.scale α hα).minProcTime i jks) =
        α * if ps.isScheduled i ⟨k + 1, hk⟩ = true then ps.realizedComp i ⟨k + 1, hk⟩
          else max (ps.opLowerBoundAux i k hk' + inst.lag i ⟨k, hk'⟩) ps.decisionTime +
            inst.minProcTime i ⟨k + 1, hk⟩
      rw [ih hk', hmp]
      cases ps.isScheduled i ⟨k + 1, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← mul_add, ← mul_max_of_nonneg _ _ hα, mul_add]
      · simp
  have hjob : ∀ i : Fin n, (ps.scale α hα).jobLowerBound i = α * ps.jobLowerBound i := by
    intro i
    change (if h : 0 < inst.opCount i then
        (ps.scale α hα).opLowerBoundAux i (inst.opCount i - 1) (Nat.sub_lt h Nat.zero_lt_one)
      else 0) = α * ps.jobLowerBound i
    rw [jobLowerBound_def]
    by_cases h : 0 < inst.opCount i
    · simp only [h, ↓reduceDIte]
      exact hop i _ _
    · simp [h]
  apply le_antisymm
  · rw [(ps.scale α hα).makespanLowerBound_le_iff (mul_nonneg hα ps.makespanLowerBound_nonneg)]
    intro i
    rw [hjob i]
    exact mul_le_mul_of_nonneg_left (ps.jobLowerBound_le_makespanLowerBound i) hα
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp [makespanLowerBound_nonneg]
    · rw [← le_div_iff₀' hα_pos,
        ps.makespanLowerBound_le_iff (div_nonneg (ps.scale α hα).makespanLowerBound_nonneg hα)]
      intro i
      rw [le_div_iff₀' hα_pos, ← hjob i]
      exact (ps.scale α hα).jobLowerBound_le_makespanLowerBound i

end PartialSchedule

/-! ### Telescoping Dense PPO Reward and Objective Equivalence -/

/-- Dense per-step reward `r_t = \hat{C}_{\max}(s_t) - \hat{C}_{\max}(s_{t+1})` (`Section IV-B`,
`Algorithm 1`, lines 31–34). -/
@[expose]
noncomputable def stepReward {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (psCurr psNext : PartialSchedule inst) : ℝ :=
  psCurr.makespanLowerBound - psNext.makespanLowerBound

lemma stepReward_def {n m nOpTypes nStationTypes : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (psCurr psNext : PartialSchedule inst) :
    stepReward psCurr psNext = psCurr.makespanLowerBound - psNext.makespanLowerBound := rfl

/-- Telescoping undiscounted (`\gamma = 1`) episode return equivalence (`Section IV-B`): for any
trajectory `states : Fin (T + 1) → PartialSchedule inst` ending in a complete terminal state
`states (Fin.last T)` seeded with the realized completions of `sched`, the sum of dense step
rewards equals `\hat{C}_{\max}(s_0) - C_{\max}`. Note that this telescoping identity depends only
on terminal tightness, which explains why both the lag-free and lag-augmented bounds yield the same
episode objective while differing in per-step shaping. -/
theorem sum_stepReward_eq_sub_makespan {n m nOpTypes nStationTypes T : ℕ}
    {inst : FJSPInstance n m nOpTypes nStationTypes}
    (states : Fin (T + 1) → PartialSchedule inst)
    (sched : Schedule inst)
    (hterm : (states (Fin.last T)).IsComplete)
    (hseed : ∀ (i : Fin n) (j : Fin (inst.opCount i)),
      (states (Fin.last T)).realizedComp i j = sched.completionTime i j) :
    ∑ step : Fin T, stepReward (states step.castSucc) (states step.succ) =
      (states 0).makespanLowerBound - sched.makespan := by
  have htel : ∀ (K : ℕ) (f : Fin (K + 1) → ℝ),
      ∑ s : Fin K, (f s.castSucc - f s.succ) = f 0 - f (Fin.last K) := by
    intro K
    induction K with
    | zero =>
      intro f
      simp
    | succ K ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (fun s ↦ f s.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last] at hprev ⊢
      linarith
  have hsum := htel T (fun s ↦ (states s).makespanLowerBound)
  simp only [stepReward_def]
  rw [hsum,
    PartialSchedule.makespanLowerBound_eq_makespan_of_isComplete (sched := sched) hterm hseed]

end Papers.arxiv_2607_11725
