module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Donkiewicz, "Adaptive Subproblem
   Selection in Benders Decomposition for Survivable Network Design Problems", arXiv:2604.09031,
   https://arxiv.org/abs/2604.09031, DOI: https://doi.org/10.4230/LIPIcs.SEA.2026.17. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adaptive Subproblem Selection: Cut Prediction Oracle, Stopping Criteria, and Score Ordering

Formalization of the adaptive subproblem selection framework from Section 4 of Tim Donkiewicz,
"Adaptive Subproblem Selection in Benders Decomposition for Survivable Network Design Problems"
(`arXiv:2604.09031`), verified under standard Lean axioms:

1. **Selection sequences and cut prediction oracle**: finite-horizon scenario selection
   sequences `SelectionSeq S T`, full-enumeration sequence `allScenariosSeq`, total subproblem
   solve time `totalSubproblemTime`, the cut prediction oracle bound
   `cut_prediction_oracle_bound` with strict-improvement and equality characterizations, and a
   concrete two-iteration, two-scenario Benders trajectory witness
   `exists_partial_selection_lt_oracle_time` demonstrating that missing cuts can alter the
   subsequent master iterate and achieve strictly smaller total subproblem time than the oracle
   trajectory.
2. **Stopping criteria and stabilization schedule**: configuration record `StoppingConfig`,
   iteration state `IterationStopState`, stabilization round predicate `isStabilizationRound`,
   proportional solve budget `propBudget` (`⌈p · |S|⌉`), stopping disjunction
   `stoppingCriterionMet`, next-scenario examination predicate `shouldExamineNext`, monotonicity
   theorems, and the five tested method configurations from the experimental setup.
3. **Adaptive selection order**: decreasing score order `IsDecreasingScoreOrder`, existence of a
   decreasing ordering for any finite scenario set and real-valued score function
   `exists_isDecreasingScoreOrder`, prefix selection `selectByOrder`, cardinality formula
   `card_selectByOrder`, and threshold optimality `selectByOrder_threshold_optimal`.

## Main declarations

- **Oracle & selection sequences**: `SelectionSeq`, `allScenariosSeq`, `allScenariosSeq_def`,
  `allScenariosSeq_apply`, `totalSubproblemTime`, `totalSubproblemTime_def`,
  `totalSubproblemTime_apply`, `totalSubproblemTime_nonneg`, `totalSubproblemTime_mono_seq`,
  `cut_prediction_oracle_bound`, `cut_prediction_oracle_bound_lt_of_unrequired`,
  `cut_prediction_oracle_bound_eq_iff`, `exists_partial_selection_lt_oracle_time`.
- **Stopping criteria & stabilization**: `StoppingConfig`, `isStabilizationRound`,
  `isStabilizationRound_def`, `isStabilizationRound_zero`, `propBudget`, `propBudget_def`,
  `propBudget_apply`, `propBudget_le_card`, `propBudget_one`, `propBudget_zero`,
  `propBudget_mono`, `IterationStopState`, `stoppingCriterionMet`, `stoppingCriterionMet_def`,
  `stoppingCriterionMet_iff`, `shouldExamineNext`, `shouldExamineNext_def`,
  `shouldExamineNext_iff`, `shouldExamineNext_of_isStabilizationRound`,
  `zero_lt_cutsFound_of_not_shouldExamineNext`, `stoppingCriterionMet_mono_cuts`,
  `stoppingCriterionMet_mono_examined`, `stoppingCriterionMet_mono_misses`, `cfgStandard`,
  `cfgML05P`, `cfgML05T5C`, `cfgML07P`, `cfgML01T06P10C`, `not_stoppingCriterionMet_cfgStandard`.
- **Score ordering & prefix selection**: `IsDecreasingScoreOrder`,
  `isDecreasingScoreOrder_def`, `isDecreasingScoreOrder_iff`, `exists_isDecreasingScoreOrder`,
  `selectByOrder`, `selectByOrder_def`, `mem_selectByOrder`, `card_selectByOrder`,
  `selectByOrder_threshold_optimal`.

## Source correspondence

- `sections/4-adaptive-filtering.tex` (Section 4.1, Cut Prediction Oracle Bound, and
  Section 4.3, Stopping Criteria and Stabilization Schedule).
- `figures/adaptive_pipeline.tex` (Adaptive subproblem selection pipeline).
- `tables/table_config.tex` (Tested method configurations).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09031

/-! ### 1. Selection sequences and cut prediction oracle -/

section SelectionSequences

/-- A finite-horizon subproblem selection sequence `Π = (P_0, ..., P_{T-1})` specifying, for
each Benders iteration `t : Fin T`, the finite subset `P t : Finset S` of scenarios examined. -/
abbrev SelectionSeq (S : Type*) (T : ℕ) : Type _ :=
  Fin T → Finset S

/-- The full-enumeration selection sequence `Π_all` that examines every scenario at every
iteration. -/
def allScenariosSeq (S : Type*) [Fintype S] (T : ℕ) : SelectionSeq S T :=
  fun _ ↦ Finset.univ

lemma allScenariosSeq_def (S : Type*) [Fintype S] (T : ℕ) (t : Fin T) :
    allScenariosSeq S T t = Finset.univ := rfl

@[simp, grind =] lemma allScenariosSeq_apply (S : Type*) [Fintype S] (T : ℕ) (t : Fin T) :
    allScenariosSeq S T t = Finset.univ := rfl

/-- Total subproblem solving time `T(P) = ∑ t, ∑ s ∈ P t, τ t s` for a selection sequence `P`
and per-iteration scenario solve times `τ`. -/
def totalSubproblemTime {S : Type*} {T : ℕ} (P : SelectionSeq S T) (τ : Fin T → S → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ s ∈ P t, τ t s

lemma totalSubproblemTime_def {S : Type*} {T : ℕ} (P : SelectionSeq S T)
    (τ : Fin T → S → ℝ) :
    totalSubproblemTime P τ = ∑ t : Fin T, ∑ s ∈ P t, τ t s := rfl

@[simp, grind =] lemma totalSubproblemTime_apply {S : Type*} {T : ℕ} (P : SelectionSeq S T)
    (τ : Fin T → S → ℝ) :
    totalSubproblemTime P τ = ∑ t : Fin T, ∑ s ∈ P t, τ t s := rfl

/-- Total subproblem solving time is nonnegative whenever all individual subproblem solve times
are nonnegative. -/
theorem totalSubproblemTime_nonneg {S : Type*} {T : ℕ} (P : SelectionSeq S T)
    {τ : Fin T → S → ℝ} (hτ : ∀ t s, 0 ≤ τ t s) :
    0 ≤ totalSubproblemTime P τ := by
  rw [totalSubproblemTime_apply]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦ hτ t s

/-- Enlarging the selected scenario set at every iteration cannot decrease total subproblem solving
time under nonnegative solve times. -/
theorem totalSubproblemTime_mono_seq {S : Type*} {T : ℕ} {P Q : SelectionSeq S T}
    (hPQ : ∀ t, P t ⊆ Q t) {τ : Fin T → S → ℝ} (hτ : ∀ t s, 0 ≤ τ t s) :
    totalSubproblemTime P τ ≤ totalSubproblemTime Q τ := by
  rw [totalSubproblemTime_apply, totalSubproblemTime_apply]
  exact Finset.sum_le_sum fun t _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (hPQ t) fun s _ _ ↦ hτ t s

/-- Cut prediction oracle bound: solving only the cut-yielding scenarios `V t` at each iteration
takes at most as much total subproblem time as full enumeration `allScenariosSeq S T`. -/
theorem cut_prediction_oracle_bound {S : Type*} [Fintype S] {T : ℕ} (V : SelectionSeq S T)
    {τ : Fin T → S → ℝ} (hτ : ∀ t s, 0 ≤ τ t s) :
    totalSubproblemTime V τ ≤ totalSubproblemTime (allScenariosSeq S T) τ :=
  totalSubproblemTime_mono_seq (fun _ ↦ Finset.subset_univ _) hτ

/-- Strict improvement of the oracle over full enumeration whenever at least one unrequired
scenario (`s₀ ∉ V t₀`) has strictly positive solve time (`0 < τ t₀ s₀`). -/
theorem cut_prediction_oracle_bound_lt_of_unrequired {S : Type*} [Fintype S] {T : ℕ}
    (V : SelectionSeq S T) {τ : Fin T → S → ℝ} (hτ : ∀ t s, 0 ≤ τ t s)
    (hUnreq : ∃ t₀ s₀, s₀ ∉ V t₀ ∧ 0 < τ t₀ s₀) :
    totalSubproblemTime V τ < totalSubproblemTime (allScenariosSeq S T) τ := by
  rcases hUnreq with ⟨t₀, s₀, hs₀, hpos⟩
  rw [totalSubproblemTime_apply, totalSubproblemTime_apply]
  refine Finset.sum_lt_sum ?_ ⟨t₀, Finset.mem_univ t₀, ?_⟩
  · intro t _
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ ↦ hτ t s
  · refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ s₀) hs₀ hpos ?_
    intro s _ _
    exact hτ t₀ s

/-- Exact equality characterization for the cut prediction oracle bound: `totalSubproblemTime V τ`
equals full-enumeration time if and only if every unrequired subproblem has zero solve time. -/
theorem cut_prediction_oracle_bound_eq_iff {S : Type*} [Fintype S] {T : ℕ}
    (V : SelectionSeq S T) {τ : Fin T → S → ℝ} (hτ : ∀ t s, 0 ≤ τ t s) :
    totalSubproblemTime V τ = totalSubproblemTime (allScenariosSeq S T) τ ↔
      ∀ t s, s ∉ V t → τ t s = 0 := by
  constructor
  · intro hEq t s hs
    by_contra hne
    have hpos : 0 < τ t s := lt_of_le_of_ne (hτ t s) (Ne.symm hne)
    exact (cut_prediction_oracle_bound_lt_of_unrequired V hτ ⟨t, s, hs, hpos⟩).ne hEq
  · intro hZero
    rw [totalSubproblemTime_apply, totalSubproblemTime_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
    exact hZero t s hs

/-! #### Trajectory non-monotonicity witness -/

private def twoVarMasterObj (x : ℝ × ℝ) : ℝ :=
  2 * x.1 + x.2

private def twoVarMasterFeasible (cuts : Finset (Fin 2)) (x : ℝ × ℝ) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2 ∧ ((0 : Fin 2) ∈ cuts → 2 ≤ x.1 + x.2) ∧
    ((1 : Fin 2) ∈ cuts → 1 ≤ x.1)

private def twoVarScenarioFeasible (s : Fin 2) (x : ℝ × ℝ) : Prop :=
  if s = 0 then 2 ≤ x.2 else 1 ≤ x.1

private def twoVarMasterPoint (cuts : Finset (Fin 2)) : ℝ × ℝ :=
  if (0 : Fin 2) ∈ cuts then
    if (1 : Fin 2) ∈ cuts then (1, 1) else (0, 2)
  else
    if (1 : Fin 2) ∈ cuts then (1, 0) else (0, 0)

private lemma twoVarMasterPoint_mem (cuts : Finset (Fin 2)) :
    twoVarMasterFeasible cuts (twoVarMasterPoint cuts) := by
  by_cases h0 : (0 : Fin 2) ∈ cuts <;> by_cases h1 : (1 : Fin 2) ∈ cuts <;>
    simp [twoVarMasterFeasible, twoVarMasterPoint, h0, h1]
  norm_num

private lemma twoVarMasterPoint_min (cuts : Finset (Fin 2)) {x : ℝ × ℝ}
    (hx : twoVarMasterFeasible cuts x) :
    twoVarMasterObj (twoVarMasterPoint cuts) ≤ twoVarMasterObj x := by
  rcases hx with ⟨hx1, hx2, hc0, hc1⟩
  by_cases h0 : (0 : Fin 2) ∈ cuts <;> by_cases h1 : (1 : Fin 2) ∈ cuts
  · have hsum : 2 ≤ x.1 + x.2 := hc0 h0
    have hx1' : 1 ≤ x.1 := hc1 h1
    simp only [twoVarMasterPoint, h0, h1, ↓reduceIte, twoVarMasterObj]
    linarith
  · have hsum : 2 ≤ x.1 + x.2 := hc0 h0
    simp only [twoVarMasterPoint, h0, h1, ↓reduceIte, twoVarMasterObj]
    linarith
  · have hx1' : 1 ≤ x.1 := hc1 h1
    simp only [twoVarMasterPoint, h0, h1, ↓reduceIte, twoVarMasterObj]
    linarith
  · simp only [twoVarMasterPoint, h0, h1, ↓reduceIte, twoVarMasterObj]
    linarith

/-- Concrete 2-iteration, 2-scenario Benders trajectory witness with explicit master objective
`masterObj`, feasible sets `masterFeasible`, scenario feasibility `scenarioFeasible`, and master
minimizers `masterSol : Finset (Fin 2) → ℝ × ℝ`: omitting cut-yielding scenario `1` at iteration
`0` (`P 0 ⊂ V 0`) steers the master problem to a different optimal iterate `masterSol (P 0 ∩ V 0)`
with a different next-iteration cut set `P 1 ≠ V 1` and strictly smaller total subproblem solving
time than the oracle sequence `V`. Thus `totalSubproblemTime V τ` is a reference benchmark rather
than a universal lower bound when master trajectories diverge. -/
theorem exists_partial_selection_lt_oracle_time :
    ∃ (τ : Fin 2 → Fin 2 → ℝ)
      (masterObj : ℝ × ℝ → ℝ)
      (masterFeasible : Finset (Fin 2) → ℝ × ℝ → Prop)
      (scenarioFeasible : Fin 2 → ℝ × ℝ → Prop)
      (masterSol : Finset (Fin 2) → ℝ × ℝ)
      (V P : SelectionSeq (Fin 2) 2),
      (∀ t s, 0 < τ t s) ∧
      (∀ cuts₁ cuts₂ x, cuts₁ ⊆ cuts₂ → masterFeasible cuts₂ x → masterFeasible cuts₁ x) ∧
      (∀ cuts x, masterFeasible ∅ x → (∀ s ∈ cuts, scenarioFeasible s x) →
        masterFeasible cuts x) ∧
      (∀ cuts, masterFeasible cuts (masterSol cuts) ∧
        ∀ x', masterFeasible cuts x' → masterObj (masterSol cuts) ≤ masterObj x') ∧
      (∀ s, s ∈ V 0 ↔ ¬ scenarioFeasible s (masterSol ∅)) ∧
      (∀ s, s ∈ V 1 ↔ ¬ scenarioFeasible s (masterSol (V 0))) ∧
      P 0 ⊂ V 0 ∧
      (∀ s, s ∈ P 1 ↔ ¬ scenarioFeasible s (masterSol (P 0 ∩ V 0))) ∧
      P 1 ≠ V 1 ∧
      totalSubproblemTime P τ < totalSubproblemTime V τ := by
  let τ : Fin 2 → Fin 2 → ℝ := fun t s ↦
    if t = 0 then 1 else if s = 0 then 10 else 1
  let V : SelectionSeq (Fin 2) 2 := fun t ↦ if t = 0 then {0, 1} else {0}
  let P : SelectionSeq (Fin 2) 2 := fun t ↦ if t = 0 then {0} else {1}
  refine ⟨τ, twoVarMasterObj, twoVarMasterFeasible, twoVarScenarioFeasible, twoVarMasterPoint,
    V, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s
    fin_cases t <;> fin_cases s <;> simp [τ]
  · rintro cuts₁ cuts₂ x hsub ⟨hx1, hx2, hc0, hc1⟩
    exact ⟨hx1, hx2, fun h0 ↦ hc0 (hsub h0), fun h1 ↦ hc1 (hsub h1)⟩
  · rintro cuts x ⟨hx1, hx2, _, _⟩ hsc
    refine ⟨hx1, hx2, fun h0 ↦ ?_, fun h1 ↦ hsc 1 h1⟩
    have h0' := hsc 0 h0
    simp only [twoVarScenarioFeasible, ↓reduceIte] at h0'
    linarith
  · intro cuts
    exact ⟨twoVarMasterPoint_mem cuts, fun x' hx' ↦ twoVarMasterPoint_min cuts hx'⟩
  · intro s
    fin_cases s <;> simp [V, twoVarScenarioFeasible, twoVarMasterPoint]
  · intro s
    have hV0 : V 0 = ({0, 1} : Finset (Fin 2)) := rfl
    rw [hV0]
    fin_cases s <;> simp [V, twoVarScenarioFeasible, twoVarMasterPoint]
  · rw [Finset.ssubset_iff_of_subset]
    · refine ⟨1, ?_, ?_⟩
      · simp [V]
      · simp [P]
    · intro s hs
      simp only [V, P, ↓reduceIte, Finset.mem_singleton, Finset.mem_insert] at hs ⊢
      exact Or.inl hs
  · intro s
    have hInter : P 0 ∩ V 0 = ({0} : Finset (Fin 2)) := by
      ext u
      fin_cases u <;> simp [P, V]
    rw [hInter]
    fin_cases s <;> simp [P, twoVarScenarioFeasible, twoVarMasterPoint]
  · intro hEq
    have h1 : (1 : Fin 2) ∈ P 1 := by simp [P]
    rw [hEq] at h1
    simp [V] at h1
  · have hUniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hP : totalSubproblemTime P τ = 2 := by
      simp [totalSubproblemTime, hUniv, P, τ]
      norm_num
    have hV : totalSubproblemTime V τ = 12 := by
      simp [totalSubproblemTime, hUniv, V, τ]
      norm_num
    linarith

end SelectionSequences

/-! ### 2. Stopping criteria and stabilization schedule -/

section StoppingCriteria

/-- Configuration parameters for adaptive subproblem selection stopping criteria and
stabilization scheduling. -/
@[ext]
structure StoppingConfig where
  /-- Cut limit `kC`: stop once `k` cuts have been generated in an iteration (`none` if unused). -/
  cutLimit : Option ℕ
  /-- Relative solve limit `pP`: stop after examining `⌈p · |S|⌉` scenarios (`none` if unused). -/
  propLimit : Option ℝ
  /-- Domain check ensuring any configured proportion `p` satisfies `p ∈ [0, 1]`. -/
  propLimit_mem : ∀ p ∈ propLimit, p ∈ Set.Icc (0 : ℝ) 1 := by simp
  /-- Consecutive misses limit `mM`: stop if `m` consecutive scenarios yield no cut
      (`none` if unused). -/
  missLimit : Option ℕ
  /-- Score threshold `rT`: stop when the next unexamined scenario's score falls below `r`
      (`none` if unused). -/
  scoreLimit : Option ℝ
  /-- Iteration time limit in seconds (`none` if unused). -/
  timeLimit : Option ℝ
  /-- Periodic stabilization frequency `nS`: examine all scenarios every `n` iterations
      (`none` if unused). -/
  stabFreq : Option ℕ
  /-- Root-node stabilization rounds `nR`: examine all scenarios during the first `nR` root
      iterations. -/
  rootRounds : ℕ

/-- Decidable check whether iteration `iter` (at the root node iff `isRoot = true`) is a
stabilization round, where all scenarios are examined and stopping criteria are disabled. Always
`true` at `iter = 0` for score initialization. -/
def isStabilizationRound (cfg : StoppingConfig) (iter : ℕ) (isRoot : Bool) : Bool :=
  (iter == 0) || (isRoot && decide (iter < cfg.rootRounds)) ||
    match cfg.stabFreq with
    | some n => decide (0 < n) && (iter % n == 0)
    | none => false

lemma isStabilizationRound_def (cfg : StoppingConfig) (iter : ℕ) (isRoot : Bool) :
    isStabilizationRound cfg iter isRoot =
      ((iter == 0) || (isRoot && decide (iter < cfg.rootRounds)) ||
        match cfg.stabFreq with
        | some n => decide (0 < n) && (iter % n == 0)
        | none => false) := rfl

/-- Iteration `0` is always a stabilization round in order to initialize scenario scores. -/
@[simp, grind =] lemma isStabilizationRound_zero (cfg : StoppingConfig) (isRoot : Bool) :
    isStabilizationRound cfg 0 isRoot = true := by
  simp [isStabilizationRound]

/-- Proportional solve budget `⌈p · |S|⌉` for a scenario count `totalScenarios` and target
proportion `p`. -/
noncomputable def propBudget (totalScenarios : ℕ) (p : ℝ) : ℕ :=
  Nat.ceil (p * (totalScenarios : ℝ))

lemma propBudget_def (totalScenarios : ℕ) (p : ℝ) :
    propBudget totalScenarios p = Nat.ceil (p * (totalScenarios : ℝ)) := rfl

@[simp, grind =] lemma propBudget_apply (totalScenarios : ℕ) (p : ℝ) :
    propBudget totalScenarios p = Nat.ceil (p * (totalScenarios : ℝ)) := rfl

/-- For any `p ≤ 1`, the proportional solve budget `⌈p · n⌉` does not exceed the total scenario
count `n`. -/
theorem propBudget_le_card (n : ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    propBudget n p ≤ n := by
  rw [propBudget_apply, Nat.ceil_le]
  calc
    p * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg n)
    _ = (n : ℝ) := one_mul _

/-- A proportion of `1` gives a budget equal to the full scenario count `n`. -/
theorem propBudget_one (n : ℕ) : propBudget n 1 = n := by
  simp [propBudget_apply]

/-- A proportion of `0` gives a budget of `0` scenarios. -/
theorem propBudget_zero (n : ℕ) : propBudget n 0 = 0 := by
  simp [propBudget_apply]

/-- Monotonicity of `propBudget` in both scenario count and nonnegative target proportion. -/
theorem propBudget_mono {n₁ n₂ : ℕ} {p₁ p₂ : ℝ} (hn : n₁ ≤ n₂) (hp : p₁ ≤ p₂)
    (hp₁ : 0 ≤ p₁) :
    propBudget n₁ p₁ ≤ propBudget n₂ p₂ := by
  rw [propBudget_apply, propBudget_apply]
  apply Nat.ceil_mono
  have hnCast : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  exact mul_le_mul hp hnCast (Nat.cast_nonneg n₁) (le_trans hp₁ hp)

/-- Mutable per-iteration state inspected by the stopping criteria before examining the next
subproblem. -/
@[ext]
structure IterationStopState where
  /-- Number of feasibility cuts generated so far in the current iteration. -/
  cutsFound : ℕ
  /-- Number of subproblems already examined in the current iteration. -/
  examinedCount : ℕ
  /-- Number of consecutive examined subproblems without a cut since the last cut. -/
  consecMisses : ℕ
  /-- Predicted score of the next unexamined scenario (`none` if all scenarios are exhausted). -/
  nextScore : Option ℝ
  /-- Elapsed time (in seconds) within the current iteration. -/
  elapsedTime : ℝ

/-- Disjunction of active stopping criteria for a configuration `cfg`, scenario count
`totalScenarios`, and iteration state `st`. -/
def stoppingCriterionMet (cfg : StoppingConfig) (totalScenarios : ℕ)
    (st : IterationStopState) : Prop :=
  (match cfg.cutLimit with
    | some k => k ≤ st.cutsFound
    | none => False) ∨
  (match cfg.propLimit with
    | some p => propBudget totalScenarios p ≤ st.examinedCount
    | none => False) ∨
  (match cfg.missLimit with
    | some m => m ≤ st.consecMisses
    | none => False) ∨
  (match cfg.scoreLimit, st.nextScore with
    | some r, some s => s < r
    | _, _ => False) ∨
  (match cfg.timeLimit with
    | some tLim => tLim ≤ st.elapsedTime
    | none => False)

lemma stoppingCriterionMet_def (cfg : StoppingConfig) (totalScenarios : ℕ)
    (st : IterationStopState) :
    stoppingCriterionMet cfg totalScenarios st =
      ((match cfg.cutLimit with
        | some k => k ≤ st.cutsFound
        | none => False) ∨
      (match cfg.propLimit with
        | some p => propBudget totalScenarios p ≤ st.examinedCount
        | none => False) ∨
      (match cfg.missLimit with
        | some m => m ≤ st.consecMisses
        | none => False) ∨
      (match cfg.scoreLimit, st.nextScore with
        | some r, some s => s < r
        | _, _ => False) ∨
      (match cfg.timeLimit with
        | some tLim => tLim ≤ st.elapsedTime
        | none => False)) := rfl

/-- Expanded existential characterization of `stoppingCriterionMet`. -/
theorem stoppingCriterionMet_iff (cfg : StoppingConfig) (totalScenarios : ℕ)
    (st : IterationStopState) :
    stoppingCriterionMet cfg totalScenarios st ↔
      (∃ k, cfg.cutLimit = some k ∧ k ≤ st.cutsFound) ∨
      (∃ p, cfg.propLimit = some p ∧ propBudget totalScenarios p ≤ st.examinedCount) ∨
      (∃ m, cfg.missLimit = some m ∧ m ≤ st.consecMisses) ∨
      (∃ r s, cfg.scoreLimit = some r ∧ st.nextScore = some s ∧ s < r) ∨
      (∃ tLim, cfg.timeLimit = some tLim ∧ tLim ≤ st.elapsedTime) := by
  rw [stoppingCriterionMet_def]
  cases hc : cfg.cutLimit <;> cases hp : cfg.propLimit <;> cases hm : cfg.missLimit <;>
    cases hr : cfg.scoreLimit <;> cases hs : st.nextScore <;> cases ht : cfg.timeLimit <;>
    simp

/-- Predicate determining whether the next unexamined subproblem should be solved at iteration
`iter`: there must remain an unexamined scenario (`st.examinedCount < totalScenarios`), and
either the iteration is a stabilization round, no cut has been generated yet (`st.cutsFound = 0`,
provided no iteration time limit has been reached), or no stopping criterion has been triggered.
In particular, without a time limit, early termination occurs only once at least one cut has been
found, and cut-free iterations examine all scenarios to certify feasibility. -/
def shouldExamineNext (cfg : StoppingConfig) (totalScenarios : ℕ) (iter : ℕ) (isRoot : Bool)
    (st : IterationStopState) : Prop :=
  st.examinedCount < totalScenarios ∧
    (isStabilizationRound cfg iter isRoot = true ∨
      (st.cutsFound = 0 ∧ ∀ tLim, cfg.timeLimit = some tLim → st.elapsedTime < tLim) ∨
      ¬ stoppingCriterionMet cfg totalScenarios st)

lemma shouldExamineNext_def (cfg : StoppingConfig) (totalScenarios : ℕ) (iter : ℕ)
    (isRoot : Bool) (st : IterationStopState) :
    shouldExamineNext cfg totalScenarios iter isRoot st =
      (st.examinedCount < totalScenarios ∧
        (isStabilizationRound cfg iter isRoot = true ∨
          (st.cutsFound = 0 ∧ ∀ tLim, cfg.timeLimit = some tLim → st.elapsedTime < tLim) ∨
          ¬ stoppingCriterionMet cfg totalScenarios st)) := rfl

@[simp, grind =] lemma shouldExamineNext_iff (cfg : StoppingConfig) (totalScenarios : ℕ)
    (iter : ℕ) (isRoot : Bool) (st : IterationStopState) :
    shouldExamineNext cfg totalScenarios iter isRoot st ↔
      st.examinedCount < totalScenarios ∧
        (isStabilizationRound cfg iter isRoot = true ∨
          (st.cutsFound = 0 ∧ ∀ tLim, cfg.timeLimit = some tLim → st.elapsedTime < tLim) ∨
          ¬ stoppingCriterionMet cfg totalScenarios st) := Iff.rfl

/-- On stabilization rounds, all stopping criteria are disabled so every unexamined scenario is
examined. -/
theorem shouldExamineNext_of_isStabilizationRound {cfg : StoppingConfig}
    {totalScenarios iter : ℕ} {isRoot : Bool} {st : IterationStopState}
    (hUnexam : st.examinedCount < totalScenarios)
    (hStab : isStabilizationRound cfg iter isRoot = true) :
    shouldExamineNext cfg totalScenarios iter isRoot st :=
  ⟨hUnexam, Or.inl hStab⟩

/-- When no iteration time limit is active, adaptive subproblem selection never stops early with
zero cuts while unexamined scenarios remain: if `¬ shouldExamineNext` holds before exhausting all
scenarios on a non-stabilization round, at least one cut has been generated (`0 < st.cutsFound`). -/
theorem zero_lt_cutsFound_of_not_shouldExamineNext {cfg : StoppingConfig}
    {totalScenarios iter : ℕ} {isRoot : Bool} {st : IterationStopState}
    (hNoTime : cfg.timeLimit = none) (hUnexam : st.examinedCount < totalScenarios)
    (hStop : ¬ shouldExamineNext cfg totalScenarios iter isRoot st) :
    0 < st.cutsFound := by
  by_contra hZero
  have hCuts : st.cutsFound = 0 := Nat.eq_zero_of_not_pos hZero
  apply hStop
  refine ⟨hUnexam, Or.inr (Or.inl ⟨hCuts, ?_⟩)⟩
  intro tLim htLim
  rw [hNoTime] at htLim
  cases htLim

/-- Once a stopping criterion is met, increasing `cutsFound` (holding the remaining state fields
fixed) preserves `stoppingCriterionMet`. -/
theorem stoppingCriterionMet_mono_cuts {cfg : StoppingConfig} {n : ℕ}
    {st₁ st₂ : IterationStopState} (hCuts : st₁.cutsFound ≤ st₂.cutsFound)
    (hExam : st₁.examinedCount = st₂.examinedCount)
    (hMiss : st₁.consecMisses = st₂.consecMisses)
    (hScore : st₁.nextScore = st₂.nextScore)
    (hTime : st₁.elapsedTime = st₂.elapsedTime)
    (hMet : stoppingCriterionMet cfg n st₁) :
    stoppingCriterionMet cfg n st₂ := by
  rw [stoppingCriterionMet_iff] at hMet ⊢
  rcases hMet with ⟨k, hk, hle⟩ | ⟨p, hp, hle⟩ | ⟨m, hm, hle⟩ | ⟨r, s, hr, hs, hlt⟩ |
      ⟨tLim, ht, hle⟩
  · exact Or.inl ⟨k, hk, le_trans hle hCuts⟩
  · exact Or.inr (Or.inl ⟨p, hp, hExam ▸ hle⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, hm, hMiss ▸ hle⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, s, hr, hScore ▸ hs, hlt⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨tLim, ht, hTime ▸ hle⟩)))

/-- Once a stopping criterion is met, increasing `examinedCount` (holding the remaining state fields
fixed) preserves `stoppingCriterionMet`. -/
theorem stoppingCriterionMet_mono_examined {cfg : StoppingConfig} {n : ℕ}
    {st₁ st₂ : IterationStopState} (hCuts : st₁.cutsFound = st₂.cutsFound)
    (hExam : st₁.examinedCount ≤ st₂.examinedCount)
    (hMiss : st₁.consecMisses = st₂.consecMisses)
    (hScore : st₁.nextScore = st₂.nextScore)
    (hTime : st₁.elapsedTime = st₂.elapsedTime)
    (hMet : stoppingCriterionMet cfg n st₁) :
    stoppingCriterionMet cfg n st₂ := by
  rw [stoppingCriterionMet_iff] at hMet ⊢
  rcases hMet with ⟨k, hk, hle⟩ | ⟨p, hp, hle⟩ | ⟨m, hm, hle⟩ | ⟨r, s, hr, hs, hlt⟩ |
      ⟨tLim, ht, hle⟩
  · exact Or.inl ⟨k, hk, hCuts ▸ hle⟩
  · exact Or.inr (Or.inl ⟨p, hp, le_trans hle hExam⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, hm, hMiss ▸ hle⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, s, hr, hScore ▸ hs, hlt⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨tLim, ht, hTime ▸ hle⟩)))

/-- Once a stopping criterion is met, increasing `consecMisses` (holding the remaining state fields
fixed) preserves `stoppingCriterionMet`. -/
theorem stoppingCriterionMet_mono_misses {cfg : StoppingConfig} {n : ℕ}
    {st₁ st₂ : IterationStopState} (hCuts : st₁.cutsFound = st₂.cutsFound)
    (hExam : st₁.examinedCount = st₂.examinedCount)
    (hMiss : st₁.consecMisses ≤ st₂.consecMisses)
    (hScore : st₁.nextScore = st₂.nextScore)
    (hTime : st₁.elapsedTime = st₂.elapsedTime)
    (hMet : stoppingCriterionMet cfg n st₁) :
    stoppingCriterionMet cfg n st₂ := by
  rw [stoppingCriterionMet_iff] at hMet ⊢
  rcases hMet with ⟨k, hk, hle⟩ | ⟨p, hp, hle⟩ | ⟨m, hm, hle⟩ | ⟨r, s, hr, hs, hlt⟩ |
      ⟨tLim, ht, hle⟩
  · exact Or.inl ⟨k, hk, hCuts ▸ hle⟩
  · exact Or.inr (Or.inl ⟨p, hp, hExam ▸ hle⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨m, hm, le_trans hle hMiss⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, s, hr, hScore ▸ hs, hlt⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨tLim, ht, hTime ▸ hle⟩)))

/-- `Standard` full-enumeration configuration (all stopping criteria disabled). -/
def cfgStandard : StoppingConfig where
  cutLimit := none
  propLimit := none
  missLimit := none
  scoreLimit := none
  timeLimit := none
  stabFreq := none
  rootRounds := 0

/-- `ML-0.5P-20S-5R` configuration (and stopping parameters of `Random-0.5P-20S-5R`): `0.5`
proportional solve limit, `20`-iteration stabilization frequency, `5` root stabilization rounds. -/
noncomputable def cfgML05P : StoppingConfig where
  cutLimit := none
  propLimit := some (0.5 : ℝ)
  propLimit_mem := by
    intro p hp
    cases hp
    constructor <;> norm_num
  missLimit := none
  scoreLimit := none
  timeLimit := none
  stabFreq := some 20
  rootRounds := 5

/-- `ML-0.5T-5C-20S-5R` configuration: `0.5` score threshold, `5` cut limit, `20`-iteration
stabilization frequency, `5` root stabilization rounds. -/
noncomputable def cfgML05T5C : StoppingConfig where
  cutLimit := some 5
  propLimit := none
  missLimit := none
  scoreLimit := some (0.5 : ℝ)
  timeLimit := none
  stabFreq := some 20
  rootRounds := 5

/-- `ML-0.7P-20S-5R` configuration: `0.7` proportional solve limit, `20`-iteration stabilization
frequency, `5` root stabilization rounds. -/
noncomputable def cfgML07P : StoppingConfig where
  cutLimit := none
  propLimit := some (0.7 : ℝ)
  propLimit_mem := by
    intro p hp
    cases hp
    constructor <;> norm_num
  missLimit := none
  scoreLimit := none
  timeLimit := none
  stabFreq := some 20
  rootRounds := 5

/-- `ML-0.1T-0.6P-10C-20S-5R` configuration: `0.1` score threshold, `0.6` proportional solve
limit, `10` cut limit, `20`-iteration stabilization frequency, `5` root stabilization rounds. -/
noncomputable def cfgML01T06P10C : StoppingConfig where
  cutLimit := some 10
  propLimit := some (0.6 : ℝ)
  propLimit_mem := by
    intro p hp
    cases hp
    constructor <;> norm_num
  missLimit := none
  scoreLimit := some (0.1 : ℝ)
  timeLimit := none
  stabFreq := some 20
  rootRounds := 5

/-- The `Standard` configuration never triggers any stopping criterion. -/
@[simp] theorem not_stoppingCriterionMet_cfgStandard (n : ℕ) (st : IterationStopState) :
    ¬ stoppingCriterionMet cfgStandard n st := by
  simp [stoppingCriterionMet_iff, cfgStandard]

end StoppingCriteria

/-! ### 3. Adaptive selection order and pipeline step -/

section SelectionOrder

/-- A scenario ordering `order : Fin (Fintype.card S) ≃ S` is in decreasing score order for
`score : S → ℝ` if earlier positions have scores at least as large as later positions. -/
def IsDecreasingScoreOrder {S : Type*} [Fintype S] (score : S → ℝ)
    (order : Fin (Fintype.card S) ≃ S) : Prop :=
  ∀ i j, i ≤ j → score (order j) ≤ score (order i)

lemma isDecreasingScoreOrder_def {S : Type*} [Fintype S] (score : S → ℝ)
    (order : Fin (Fintype.card S) ≃ S) :
    IsDecreasingScoreOrder score order =
      (∀ i j, i ≤ j → score (order j) ≤ score (order i)) := rfl

@[simp, grind =] lemma isDecreasingScoreOrder_iff {S : Type*} [Fintype S] (score : S → ℝ)
    (order : Fin (Fintype.card S) ≃ S) :
    IsDecreasingScoreOrder score order ↔
      ∀ i j, i ≤ j → score (order j) ≤ score (order i) := Iff.rfl

/-- Every finite scenario set equipped with a real-valued score function admits an ordering in
decreasing score order (corresponding to the `Sort by Score` step of the adaptive pipeline). -/
theorem exists_isDecreasingScoreOrder {S : Type*} [Fintype S] (score : S → ℝ) :
    ∃ order : Fin (Fintype.card S) ≃ S, IsDecreasingScoreOrder score order := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let f : Fin (Fintype.card S) → ℝ := score ∘ e
  let σ : Equiv.Perm (Fin (Fintype.card S)) := Tuple.sortDesc f
  refine ⟨σ.trans e, fun i j hij ↦ ?_⟩
  exact Tuple.antitone_sortDesc f hij

/-- The prefix of the first `k` scenarios in the ordering `order`. -/
def selectByOrder {S : Type*} [Fintype S] (order : Fin (Fintype.card S) ≃ S) (k : ℕ) :
    Finset S :=
  Finset.map order.toEmbedding (Finset.univ.filter fun i : Fin (Fintype.card S) ↦ (i : ℕ) < k)

lemma selectByOrder_def {S : Type*} [Fintype S] (order : Fin (Fintype.card S) ≃ S) (k : ℕ) :
    selectByOrder order k =
      Finset.map order.toEmbedding
        (Finset.univ.filter fun i : Fin (Fintype.card S) ↦ (i : ℕ) < k) := rfl

/-- Membership in `selectByOrder order k` holds if and only if the scenario's rank
`order.symm s` is strictly less than `k`. -/
@[simp, grind =] theorem mem_selectByOrder {S : Type*} [Fintype S]
    (order : Fin (Fintype.card S) ≃ S) (k : ℕ) (s : S) :
    s ∈ selectByOrder order k ↔ (order.symm s : ℕ) < k := by
  simp only [selectByOrder_def, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro hs
    exact ⟨order.symm s, hs, order.apply_symm_apply s⟩

/-- Selecting the first `k` scenarios from `order` yields `min k (Fintype.card S)` scenarios. -/
theorem card_selectByOrder {S : Type*} [Fintype S] (order : Fin (Fintype.card S) ≃ S) (k : ℕ) :
    (selectByOrder order k).card = min k (Fintype.card S) := by
  rw [selectByOrder_def, Finset.card_map]
  set n := Fintype.card S
  by_cases hkn : k ≤ n
  · rw [min_eq_left hkn]
    have hEq : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) =
        Finset.map (Fin.castLEEmb hkn) Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.coe_castLEEmb]
      constructor
      · intro hi
        exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hnk : n ≤ k := Nat.le_of_not_ge hkn
    rw [min_eq_right hnk]
    have hEq : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le i.isLt hnk
    rw [hEq, Finset.card_univ, Fintype.card_fin]

/-- Threshold optimality of prefix selection in decreasing score order: every selected scenario
has score at least as high as every unselected scenario. -/
theorem selectByOrder_threshold_optimal {S : Type*} [Fintype S] {score : S → ℝ}
    {order : Fin (Fintype.card S) ≃ S} (hOrd : IsDecreasingScoreOrder score order) (k : ℕ)
    {s₁ s₂ : S} (hs₁ : s₁ ∈ selectByOrder order k) (hs₂ : s₂ ∉ selectByOrder order k) :
    score s₂ ≤ score s₁ := by
  rw [mem_selectByOrder] at hs₁ hs₂
  have hle : order.symm s₁ ≤ order.symm s₂ := by
    change (order.symm s₁ : ℕ) ≤ (order.symm s₂ : ℕ)
    omega
  have hScore := hOrd (order.symm s₁) (order.symm s₂) hle
  simpa using hScore

end SelectionOrder

end Papers.arxiv_2604_09031
