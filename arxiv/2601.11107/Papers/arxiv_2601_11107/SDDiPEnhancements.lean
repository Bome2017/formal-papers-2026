module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Walid Klibi, Benoit Montreuil,
"Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks",
arXiv:2601.11107 (v1), https://arxiv.org/abs/2601.11107. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_11107.SDDiPForwardPass
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SDDiP Algorithmic Enhancements: Alternating Cut Strategy, Parallelization, and Termination

This module formalizes the algorithmic enhancements of Stochastic Dual Dynamic integer Programming
(SDDiP) under standard Lean axioms for *Modular and Mobile Capacity Planning for Hyperconnected
Supply Chain Networks* (`arXiv:2601.11107v1`):

1. **Alternating cut strategy (Section 4.3.2 & Appendix B, Algorithm 1)**: backward-pass state
   identifiers `(t, n, y^*)`, dual memory sets `(V_{LP}, V)` with acceptance counter `a`,
   three-phase cut-generation transitions (`generateLPCut`, `generateIntCut`, `acceptNoCut`),
   threshold-$\zeta$ periodic resets, subset invariance `V ⊆ V_{LP}`, monotone surrogate
   tightening, and preservation of $LB^k \le z^*(\boldsymbol{w})$.
2. **Parallel SDDiP node partitioning and synchronization (Section 4.3.3 & Appendix C,
   Algorithm 2)**: balanced round-robin partitioning across `numProcs` processes, pairwise
   disjointness, exact cover, workload balance within `1` node, master origin assignment of
   `tree.root`, and identity between barrier-aggregated parallel cuts and sequential cuts.
3. **Relative optimality gap termination (Appendix D.8, line 1629)**: soundness of the `1%`
   stopping rule `(UB^k - LB^k) / UB^k ≤ 1 / 100` (and general tolerance `tol`) bridged to
   `Optimization.relativeOptimalityGap` and `Optimization.eps_optimal_of_relativeOptimalityGap_le`.

## Main declarations

- **Alternating cut strategy**: `StateVisitId`, `ScenarioTree.stateVisitId`,
  `AlternatingCutMemory`, `initAlternatingMemory`, `AlternatingAction`, `alternatingVisitStep`,
  `alternatingVisitFold`, `maybeResetMemory`, `vInt_subset_vLP_alternatingVisitStep`,
  `vInt_subset_vLP_maybeResetMemory`, `vInt_subset_vLP_alternatingVisitFold`,
  `three_visit_cycle_fresh_state`, `maybeResetMemory_eq_init_iff`,
  `acceptCount_maybeResetMemory_lt`, `alternatingVisitStep_maybeResetMemory_of_le`,
  `alternatingCutUpdate`, `alternatingCutFold`, `cuttingPlaneSurrogate_mono_alternatingCutUpdate`,
  `alternatingCutUpdate_preserves_valid_surrogate`, and
  `DSMMCPParams.sddipLowerBound_le_zFixedSchedule_alternatingCutFold`.
- **Parallel SDDiP**: `balancedIndexPartition`, `balancedNodePartition`,
  `pairwiseDisjoint_balancedIndexPartition`, `pairwiseDisjoint_balancedNodePartition`,
  `biUnion_balancedIndexPartition`, `biUnion_balancedNodePartition`,
  `card_balancedIndexPartition_eq`, `card_balancedNodePartition_diff_le_one`,
  `masterOriginAssignment`, `biUnion_masterOriginAssignment`,
  `biUnion_parallel_cuts_eq_sequential`, `parallelProcCuts`, `parallelStageCuts`,
  `sequentialStageCuts`, and `cuttingPlaneSurrogate_parallel_eq_sequential`.
- **Termination & non-vacuity**: `sddip_termination_eps_optimal`,
  `sddip_termination_one_percent_sound`,
  `DSMMCPParams.sddip_rootSurrogate_termination_one_percent_sound`, and
  `twoStageParams_enhancements_nonvacuous`.

## Source correspondence

- **Section 4.3.2 (, p. 19) & Appendix B (, Algorithm 1,
  lines 1348–1405)**: `StateVisitId` through `sddipLowerBound_le_zFixedSchedule_alternatingCutFold`.
- **Section 4.3.3 (, p. 19) & Appendix C (, Algorithm 2,
  lines 1416–1469)**: `balancedIndexPartition` through
  `cuttingPlaneSurrogate_parallel_eq_sequential`.
- **Appendix D.8 (, line 1629)**: `sddip_termination_eps_optimal`,
  `sddip_termination_one_percent_sound`, and `sddip_rootSurrogate_termination_one_percent_sound`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_11107

open Optimization
open scoped Matrix

@[expose] public section

/-! ### 1. Alternating cut strategy state machine and invariants (Section 4.3.2 & Appendix B) -/

section AlternatingCutStrategy

/-- Backward-pass state visit identifier `(t, n, y*)` recording the stage index, scenario-tree
node, and forward-pass binary state vector (Appendix B, Algorithm 1, line 1375). -/
@[ext]
structure StateVisitId (T : ℕ) (Node Facility Level : Type*) where
  /-- Stage index `t ∈ Fin T` of the visited parent node. -/
  stage : Fin T
  /-- Scenario-tree node `n` visited during the backward pass. -/
  node : Node
  /-- Trial binary state vector `y*` extracted from the forward-pass solution at `(t, n)`. -/
  state : NodeState Facility Level

/-- Constructs the canonical backward-pass `StateVisitId` `(tree.stage n, n, yStar)` at node `n`
of scenario tree `tree` (Appendix B, Algorithm 1, lines 1374–1375). -/
def ScenarioTree.stateVisitId {T : ℕ} {Node Facility Level : Type*} [NeZero T] [Fintype Node]
    (tree : ScenarioTree T Node) (n : Node) (yStar : NodeState Facility Level) :
    StateVisitId T Node Facility Level :=
  ⟨tree.stage n, n, yStar⟩

/-- Simp projections for `ScenarioTree.stateVisitId`. -/
@[simp] theorem ScenarioTree.stateVisitId_mk {T : ℕ} {Node Facility Level : Type*}
    [NeZero T] [Fintype Node] (tree : ScenarioTree T Node) (n : Node)
    (yStar : NodeState Facility Level) :
    (tree.stateVisitId n yStar).stage = tree.stage n ∧
      (tree.stateVisitId n yStar).node = n ∧
      (tree.stateVisitId n yStar).state = yStar := ⟨rfl, rfl, rfl⟩

/-- Memory state `(V_LP, V, a)` of the alternating cut strategy (Section 4.3.2 & Appendix B,
Algorithm 1, lines 1350 & 1368–1388). -/
@[ext]
structure AlternatingCutMemory (StateId : Type*) where
  /-- Memory set $V_{\mathrm{LP}}$ of states at which an LP-based cut has been generated. -/
  vLP : Set StateId
  /-- Memory set $V$ of states at which an integer or Lagrangian cut has been generated. -/
  vInt : Set StateId
  /-- Cumulative acceptance counter $a$ of visits where neither cut type was generated. -/
  acceptCount : ℕ

/-- Backward-pass cut-generation action chosen by Algorithm 1 upon visiting a state identifier
(Appendix B, Algorithm 1, lines 1376–1388). -/
inductive AlternatingAction where
  /-- Solve the LP relaxation backward subproblem and generate an LP-based cut. -/
  | generateLPCut
  /-- Solve the integer/Lagrangian backward subproblem and generate an integer-based cut. -/
  | generateIntCut
  /-- Accept the previously explored state without adding a cut and increment `acceptCount`. -/
  | acceptNoCut
  deriving DecidableEq, Repr

variable {StateId : Type*}

/-- Initial empty alternating cut memory `(∅, ∅, 0)` (Appendix B, Algorithm 1, line 1350). -/
def initAlternatingMemory : AlternatingCutMemory StateId := ⟨∅, ∅, 0⟩

/-- `initAlternatingMemory` initializes `vLP = ∅`. -/
@[simp, grind =] theorem initAlternatingMemory_vLP :
    (initAlternatingMemory : AlternatingCutMemory StateId).vLP = ∅ := rfl

/-- `initAlternatingMemory` initializes `vInt = ∅`. -/
@[simp, grind =] theorem initAlternatingMemory_vInt :
    (initAlternatingMemory : AlternatingCutMemory StateId).vInt = ∅ := rfl

/-- `initAlternatingMemory` initializes `acceptCount = 0`. -/
@[simp, grind =] theorem initAlternatingMemory_acceptCount :
    (initAlternatingMemory : AlternatingCutMemory StateId).acceptCount = 0 := rfl

/-- Single state-visit transition of Algorithm 1 (Appendix B, lines 1376–1388): generates an LP
cut on the first visit (`sid ∉ mem.vLP`), an integer/Lagrangian cut on the second visit
(`sid ∈ mem.vLP \ mem.vInt`), and accepts without cut generation (`acceptCount + 1`) thereafter. -/
noncomputable def alternatingVisitStep
    (mem : AlternatingCutMemory StateId) (sid : StateId) :
    AlternatingAction × AlternatingCutMemory StateId :=
  @ite _ (sid ∉ mem.vLP) (Classical.propDecidable _)
    (.generateLPCut, { mem with vLP := insert sid mem.vLP })
    (@ite _ (sid ∉ mem.vInt) (Classical.propDecidable _)
      (.generateIntCut, { mem with vInt := insert sid mem.vInt })
      (.acceptNoCut, { mem with acceptCount := mem.acceptCount + 1 }))

/-- First-visit branch: when `sid ∉ mem.vLP`, `alternatingVisitStep` selects `generateLPCut`. -/
theorem alternatingVisitStep_of_notMem_vLP
    {mem : AlternatingCutMemory StateId} {sid : StateId} (hLP : sid ∉ mem.vLP) :
    alternatingVisitStep mem sid =
      (.generateLPCut, { mem with vLP := insert sid mem.vLP }) := by
  simp [alternatingVisitStep, hLP]

/-- Second-visit branch: when `sid ∈ mem.vLP \ mem.vInt`, `alternatingVisitStep` selects
`generateIntCut` and inserts `sid` into `vInt`. -/
theorem alternatingVisitStep_of_mem_vLP_notMem_vInt
    {mem : AlternatingCutMemory StateId} {sid : StateId}
    (hLP : sid ∈ mem.vLP) (hInt : sid ∉ mem.vInt) :
    alternatingVisitStep mem sid =
      (.generateIntCut, { mem with vInt := insert sid mem.vInt }) := by
  simp [alternatingVisitStep, hLP, hInt]

/-- Third-or-later visit branch: when `sid ∈ mem.vLP ∩ mem.vInt`, `alternatingVisitStep` selects
`acceptNoCut` and increments `acceptCount` by `1`. -/
theorem alternatingVisitStep_of_mem_vLP_mem_vInt
    {mem : AlternatingCutMemory StateId} {sid : StateId}
    (hLP : sid ∈ mem.vLP) (hInt : sid ∈ mem.vInt) :
    alternatingVisitStep mem sid =
      (.acceptNoCut, { mem with acceptCount := mem.acceptCount + 1 }) := by
  simp [alternatingVisitStep, hLP, hInt]

/-- Iterates `alternatingVisitStep` across a finite sequence of state visits `visits`. -/
noncomputable def alternatingVisitFold
    (mem : AlternatingCutMemory StateId) (visits : List StateId) :
    AlternatingCutMemory StateId :=
  visits.foldl (fun m sid ↦ (alternatingVisitStep m sid).2) mem

/-- Folding `alternatingVisitStep` over `[]` leaves `mem` unchanged. -/
@[simp, grind =] theorem alternatingVisitFold_nil (mem : AlternatingCutMemory StateId) :
    alternatingVisitFold mem [] = mem := rfl

/-- Folding `alternatingVisitStep` over `sid :: visits` steps through `sid` then folds `visits`. -/
@[simp, grind =] theorem alternatingVisitFold_cons
    (mem : AlternatingCutMemory StateId) (sid : StateId) (visits : List StateId) :
    alternatingVisitFold mem (sid :: visits) =
      alternatingVisitFold (alternatingVisitStep mem sid).2 visits := rfl

/-- Threshold-$\zeta$ memory reset operator (Appendix B, Algorithm 1, lines 1368–1370): clears
`vLP`, `vInt`, and `acceptCount` whenever `zeta ≤ mem.acceptCount`. -/
def maybeResetMemory (zeta : ℕ) (mem : AlternatingCutMemory StateId) :
    AlternatingCutMemory StateId :=
  if zeta ≤ mem.acceptCount then initAlternatingMemory else mem

/-- When `zeta ≤ mem.acceptCount`, `maybeResetMemory` resets to `initAlternatingMemory`. -/
theorem maybeResetMemory_of_le {zeta : ℕ} {mem : AlternatingCutMemory StateId}
    (h : zeta ≤ mem.acceptCount) : maybeResetMemory zeta mem = initAlternatingMemory := by
  simp [maybeResetMemory, h]

/-- When `mem.acceptCount < zeta`, `maybeResetMemory` leaves `mem` intact. -/
theorem maybeResetMemory_of_lt {zeta : ℕ} {mem : AlternatingCutMemory StateId}
    (h : mem.acceptCount < zeta) : maybeResetMemory zeta mem = mem := by
  simp [maybeResetMemory, Nat.not_le.mpr h]

/-- The initial memory satisfies the subset invariant `vInt ⊆ vLP`. -/
theorem vInt_subset_vLP_initAlternatingMemory :
    (initAlternatingMemory : AlternatingCutMemory StateId).vInt ⊆
      (initAlternatingMemory : AlternatingCutMemory StateId).vLP := Set.Subset.rfl

/-- Every `alternatingVisitStep` preserves the memory hierarchy invariant `mem.vInt ⊆ mem.vLP`. -/
theorem vInt_subset_vLP_alternatingVisitStep
    {mem : AlternatingCutMemory StateId} (hSub : mem.vInt ⊆ mem.vLP) (sid : StateId) :
    (alternatingVisitStep mem sid).2.vInt ⊆ (alternatingVisitStep mem sid).2.vLP := by
  by_cases hLP : sid ∈ mem.vLP
  · by_cases hInt : sid ∈ mem.vInt
    · rw [alternatingVisitStep_of_mem_vLP_mem_vInt hLP hInt]; exact hSub
    · rw [alternatingVisitStep_of_mem_vLP_notMem_vInt hLP hInt]; exact Set.insert_subset hLP hSub
  · rw [alternatingVisitStep_of_notMem_vLP hLP]; exact hSub.trans (Set.subset_insert sid mem.vLP)

/-- `maybeResetMemory` preserves `mem.vInt ⊆ mem.vLP`. -/
theorem vInt_subset_vLP_maybeResetMemory (zeta : ℕ)
    {mem : AlternatingCutMemory StateId} (hSub : mem.vInt ⊆ mem.vLP) :
    (maybeResetMemory zeta mem).vInt ⊆ (maybeResetMemory zeta mem).vLP := by
  unfold maybeResetMemory; split_ifs
  · exact vInt_subset_vLP_initAlternatingMemory
  · exact hSub

/-- Arbitrary sequences of backward-pass visits preserve `mem.vInt ⊆ mem.vLP`. -/
theorem vInt_subset_vLP_alternatingVisitFold
    {mem : AlternatingCutMemory StateId} (hSub : mem.vInt ⊆ mem.vLP) (visits : List StateId) :
    (alternatingVisitFold mem visits).vInt ⊆ (alternatingVisitFold mem visits).vLP := by
  induction visits generalizing mem with
  | nil => exact hSub
  | cons sid rest ih => exact ih (vInt_subset_vLP_alternatingVisitStep hSub sid)

/-- Exact three-phase visit cycle on any fresh state `sid ∉ mem.vLP` (under `mem.vInt ⊆ mem.vLP`):
three consecutive visits to `sid` execute `generateLPCut`, then `generateIntCut`, then
`acceptNoCut`, recording `sid` in `vLP` and `vInt` and incrementing `acceptCount` by `1`. -/
theorem three_visit_cycle_fresh_state
    {mem : AlternatingCutMemory StateId} {sid : StateId}
    (hSub : mem.vInt ⊆ mem.vLP) (hFresh : sid ∉ mem.vLP) :
    (alternatingVisitStep mem sid).1 = .generateLPCut ∧
      (alternatingVisitStep (alternatingVisitStep mem sid).2 sid).1 = .generateIntCut ∧
      alternatingVisitStep (alternatingVisitStep (alternatingVisitStep mem sid).2 sid).2 sid =
        (.acceptNoCut, ⟨insert sid mem.vLP, insert sid mem.vInt, mem.acceptCount + 1⟩) := by
  have hNotInt : sid ∉ mem.vInt := fun h ↦ hFresh (hSub h)
  have h1 := alternatingVisitStep_of_notMem_vLP hFresh
  have h2 : alternatingVisitStep (alternatingVisitStep mem sid).2 sid =
      (.generateIntCut, ⟨insert sid mem.vLP, insert sid mem.vInt, mem.acceptCount⟩) := by
    rw [h1]; exact alternatingVisitStep_of_mem_vLP_notMem_vInt (Set.mem_insert sid mem.vLP) hNotInt
  have h3 : alternatingVisitStep
      (alternatingVisitStep (alternatingVisitStep mem sid).2 sid).2 sid =
      (.acceptNoCut, ⟨insert sid mem.vLP, insert sid mem.vInt, mem.acceptCount + 1⟩) := by
    rw [h2]
    exact alternatingVisitStep_of_mem_vLP_mem_vInt
      (Set.mem_insert sid mem.vLP) (Set.mem_insert sid mem.vInt)
  exact ⟨by rw [h1], by rw [h2], h3⟩

/-- `maybeResetMemory zeta mem = initAlternatingMemory` iff `zeta ≤ mem.acceptCount` or `mem` is
already `initAlternatingMemory`. -/
theorem maybeResetMemory_eq_init_iff (zeta : ℕ) (mem : AlternatingCutMemory StateId) :
    maybeResetMemory zeta mem = initAlternatingMemory ↔
      zeta ≤ mem.acceptCount ∨ mem = initAlternatingMemory := by
  unfold maybeResetMemory; split_ifs with h
  · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ rfl⟩
  · exact ⟨Or.inr, fun hOr ↦ hOr.elim (fun hLe ↦ absurd hLe h) id⟩

/-- A single `alternatingVisitStep` increases `acceptCount` by at most `1`. -/
theorem acceptCount_alternatingVisitStep_le_succ
    (mem : AlternatingCutMemory StateId) (sid : StateId) :
    (alternatingVisitStep mem sid).2.acceptCount ≤ mem.acceptCount + 1 := by
  by_cases hLP : sid ∈ mem.vLP
  · by_cases hInt : sid ∈ mem.vInt
    · rw [alternatingVisitStep_of_mem_vLP_mem_vInt hLP hInt]
    · rw [alternatingVisitStep_of_mem_vLP_notMem_vInt hLP hInt]; dsimp only; omega
  · rw [alternatingVisitStep_of_notMem_vLP hLP]; dsimp only; omega

/-- For `0 < zeta`, if `mem.acceptCount < zeta` before a single visit step, applying
`maybeResetMemory zeta` after that step keeps `acceptCount < zeta`. -/
theorem acceptCount_maybeResetMemory_lt {zeta : ℕ} (hZeta : 0 < zeta)
    {mem : AlternatingCutMemory StateId} (hLt : mem.acceptCount < zeta) (sid : StateId) :
    (maybeResetMemory zeta (alternatingVisitStep mem sid).2).acceptCount < zeta := by
  have hStepLe := (acceptCount_alternatingVisitStep_le_succ mem sid).trans hLt
  unfold maybeResetMemory; split_ifs with hGe
  · simpa using hZeta
  · omega

/-- Once `zeta ≤ mem.acceptCount`, `maybeResetMemory` clears `vLP = ∅`, `vInt = ∅`, and
`acceptCount = 0`, allowing every state `sid` to re-enter LP cut generation. -/
theorem alternatingVisitStep_maybeResetMemory_of_le {zeta : ℕ}
    {mem : AlternatingCutMemory StateId} (hReset : zeta ≤ mem.acceptCount) (sid : StateId) :
    (maybeResetMemory zeta mem).vLP = ∅ ∧ (maybeResetMemory zeta mem).vInt = ∅ ∧
      (maybeResetMemory zeta mem).acceptCount = 0 ∧
      (alternatingVisitStep (maybeResetMemory zeta mem) sid).1 = .generateLPCut := by
  rw [maybeResetMemory_of_le hReset]
  exact ⟨rfl, rfl, rfl, by rw [alternatingVisitStep_of_notMem_vLP (Set.notMem_empty sid)]⟩

/-- Accumulating `k` visits to an already-explored state `sid ∈ mem.vLP ∩ mem.vInt` adds `k` to
`acceptCount`; hence starting from `0`, `zeta` accepted visits trigger a full reset. -/
theorem acceptCount_fold_replicate_accepted {mem : AlternatingCutMemory StateId} {sid : StateId}
    (hLP : sid ∈ mem.vLP) (hInt : sid ∈ mem.vInt) (k : ℕ) :
    alternatingVisitFold mem (List.replicate k sid) =
      { mem with acceptCount := mem.acceptCount + k } := by
  induction k generalizing mem with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, alternatingVisitFold_cons,
        alternatingVisitStep_of_mem_vLP_mem_vInt hLP hInt]; dsimp only
      rw [@ih { mem with acceptCount := mem.acceptCount + 1 } hLP hInt]
      ext <;> simp [Nat.add_assoc, Nat.add_comm 1 k]

/-- Updates a cutting-plane pool `cuts` alongside `mem` upon visiting `sid` (Appendix B,
Algorithm 1, lines 1376–1388): inserts `lpCut sid` on `generateLPCut`, inserts `intCut sid` on
`generateIntCut`, and leaves `cuts` unchanged on `acceptNoCut`. -/
noncomputable def alternatingCutUpdate {Facility Level : Type*}
    (lpCut intCut : StateId → ℝ × NodeState Facility Level)
    (cuts : Finset (ℝ × NodeState Facility Level))
    (mem : AlternatingCutMemory StateId) (sid : StateId) :
    Finset (ℝ × NodeState Facility Level) × AlternatingCutMemory StateId :=
  let step := alternatingVisitStep mem sid
  let instIns : Insert (ℝ × NodeState Facility Level) (Finset (ℝ × NodeState Facility Level)) :=
    @Finset.instInsert _ (Classical.decEq _)
  match step.1 with
  | .generateLPCut => (@insert _ _ instIns (lpCut sid) cuts, step.2)
  | .generateIntCut => (@insert _ _ instIns (intCut sid) cuts, step.2)
  | .acceptNoCut => (cuts, step.2)

/-- Iterates `alternatingCutUpdate` across a list of backward-pass state visits. -/
noncomputable def alternatingCutFold {Facility Level : Type*}
    (lpCut intCut : StateId → ℝ × NodeState Facility Level)
    (cuts : Finset (ℝ × NodeState Facility Level))
    (mem : AlternatingCutMemory StateId) (visits : List StateId) :
    Finset (ℝ × NodeState Facility Level) × AlternatingCutMemory StateId :=
  visits.foldl (fun acc sid ↦ alternatingCutUpdate lpCut intCut acc.1 acc.2 sid) (cuts, mem)

/-- `alternatingCutUpdate` never removes previously generated cuts. -/
theorem cuts_subset_alternatingCutUpdate {Facility Level : Type*}
    (lpCut intCut : StateId → ℝ × NodeState Facility Level)
    (cuts : Finset (ℝ × NodeState Facility Level))
    (mem : AlternatingCutMemory StateId) (sid : StateId) :
    cuts ⊆ (alternatingCutUpdate lpCut intCut cuts mem sid).1 := by
  intro c hc; unfold alternatingCutUpdate; dsimp only; split
  · exact @Finset.mem_insert_of_mem _ (Classical.decEq _) _ _ _ hc
  · exact @Finset.mem_insert_of_mem _ (Classical.decEq _) _ _ _ hc
  · exact hc

private theorem mem_alternatingCutUpdate_cases {Facility Level : Type*}
    {lpCut intCut : StateId → ℝ × NodeState Facility Level}
    {cuts : Finset (ℝ × NodeState Facility Level)}
    {mem : AlternatingCutMemory StateId} {sid : StateId}
    {c : ℝ × NodeState Facility Level}
    (hc : c ∈ (alternatingCutUpdate lpCut intCut cuts mem sid).1) :
    c ∈ cuts ∨ c = lpCut sid ∨ c = intCut sid := by
  unfold alternatingCutUpdate at hc; dsimp only at hc; split at hc
  · exact ((@Finset.mem_insert _ (Classical.decEq _) _ _ _).mp hc).elim
      (fun h ↦ Or.inr (Or.inl h)) Or.inl
  · exact ((@Finset.mem_insert _ (Classical.decEq _) _ _ _).mp hc).elim
      (fun h ↦ Or.inr (Or.inr h)) Or.inl
  · exact Or.inl hc

/-- Monotone tightening of `cuttingPlaneSurrogate` under `alternatingCutUpdate`. -/
theorem cuttingPlaneSurrogate_mono_alternatingCutUpdate
    {Facility Level : Type*} [Fintype Facility] [Fintype Level]
    (L : ℝ) (lpCut intCut : StateId → ℝ × NodeState Facility Level)
    (cuts : Finset (ℝ × NodeState Facility Level))
    (mem : AlternatingCutMemory StateId) (sid : StateId) (y : NodeState Facility Level) :
    cuttingPlaneSurrogate L cuts y ≤
      cuttingPlaneSurrogate L (alternatingCutUpdate lpCut intCut cuts mem sid).1 y :=
  cuttingPlaneSurrogate_mono_cuts L (cuts_subset_alternatingCutUpdate lpCut intCut cuts mem sid) y

/-- Whenever existing cuts in `cuts`, `lpCut sid`, and `intCut sid` validly under-approximate
`P.expectedCostToGo w n` on valid parent states, `alternatingCutUpdate` preserves both cut-pool
validity and under-approximation by `cuttingPlaneSurrogate`. -/
theorem alternatingCutUpdate_preserves_valid_surrogate
    {T : ℕ} {Node DemandLoc Facility Level : Type*}
    [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    {L : ℝ} {lpCut intCut : StateId → ℝ × NodeState Facility Level}
    {cuts : Finset (ℝ × NodeState Facility Level)}
    (mem : AlternatingCutMemory StateId) (sid : StateId)
    (hL : ∀ y, IsValidParentState P y → L ≤ P.expectedCostToGo w n y)
    (hCuts : ∀ c ∈ cuts, ∀ y, IsValidParentState P y →
      c.1 + c.2 ⬝ᵥ y ≤ P.expectedCostToGo w n y)
    (hLP : ∀ y, IsValidParentState P y →
      (lpCut sid).1 + (lpCut sid).2 ⬝ᵥ y ≤ P.expectedCostToGo w n y)
    (hInt : ∀ y, IsValidParentState P y →
      (intCut sid).1 + (intCut sid).2 ⬝ᵥ y ≤ P.expectedCostToGo w n y) :
    (∀ c ∈ (alternatingCutUpdate lpCut intCut cuts mem sid).1,
      ∀ y, IsValidParentState P y → c.1 + c.2 ⬝ᵥ y ≤ P.expectedCostToGo w n y) ∧
    (∀ y, IsValidParentState P y →
      cuttingPlaneSurrogate L (alternatingCutUpdate lpCut intCut cuts mem sid).1 y ≤
        P.expectedCostToGo w n y) := by
  have hPool : ∀ c ∈ (alternatingCutUpdate lpCut intCut cuts mem sid).1,
      ∀ y, IsValidParentState P y → c.1 + c.2 ⬝ᵥ y ≤ P.expectedCostToGo w n y := by
    intro c hc y hy
    rcases mem_alternatingCutUpdate_cases hc with hOld | rfl | rfl
    · exact hCuts c hOld y hy
    · exact hLP y hy
    · exact hInt y hy
  exact ⟨hPool, fun y hy ↦ cuttingPlaneSurrogate_le_of_valid (hL y hy) (fun c hc ↦ hPool c hc y hy)⟩

/-- End-to-end SDDiP lower-bound validity across any backward-pass sequence of Algorithm 1 visits:
if the initial root cut pool and all LP and integer/Lagrangian cuts generated along `visits` are
valid under-estimators of `P.expectedCostToGo w P.tree.root`, then `LB^k ≤ P.zFixedSchedule w`. -/
theorem DSMMCPParams.sddipLowerBound_le_zFixedSchedule_alternatingCutFold
    {T : ℕ} {Node DemandLoc Facility Level : Type*}
    [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t)
    {L : ℝ} {lpCut intCut : StateId → ℝ × NodeState Facility Level}
    {cuts : Finset (ℝ × NodeState Facility Level)}
    (mem : AlternatingCutMemory StateId) (visits : List StateId)
    (hL : ∀ y, IsValidParentState P y → L ≤ P.expectedCostToGo w P.tree.root y)
    (hCuts : ∀ c ∈ cuts, ∀ y, IsValidParentState P y →
      c.1 + c.2 ⬝ᵥ y ≤ P.expectedCostToGo w P.tree.root y)
    (hLP : ∀ sid ∈ visits, ∀ y, IsValidParentState P y →
      (lpCut sid).1 + (lpCut sid).2 ⬝ᵥ y ≤ P.expectedCostToGo w P.tree.root y)
    (hInt : ∀ sid ∈ visits, ∀ y, IsValidParentState P y →
      (intCut sid).1 + (intCut sid).2 ⬝ᵥ y ≤ P.expectedCostToGo w P.tree.root y) :
    P.forwardRootSubproblemVal w
        (cuttingPlaneSurrogate L (alternatingCutFold lpCut intCut cuts mem visits).1) ≤
      P.zFixedSchedule w := by
  have hValidCuts : ∀ c ∈ (alternatingCutFold lpCut intCut cuts mem visits).1,
      ∀ y, IsValidParentState P y → c.1 + c.2 ⬝ᵥ y ≤ P.expectedCostToGo w P.tree.root y := by
    induction visits generalizing cuts mem with
    | nil => exact hCuts
    | cons sid rest ih =>
        have hStep := (alternatingCutUpdate_preserves_valid_surrogate P w P.tree.root mem sid
          hL hCuts (hLP sid List.mem_cons_self) (hInt sid List.mem_cons_self)).1
        exact ih (alternatingCutUpdate lpCut intCut cuts mem sid).2 hStep
          (fun s hs ↦ hLP s (List.mem_cons_of_mem sid hs))
          (fun s hs ↦ hInt s (List.mem_cons_of_mem sid hs))
  exact P.sddipLowerBound_le_zFixedSchedule hCov hCost hw fun y hy ↦
    cuttingPlaneSurrogate_le_of_valid (hL y hy) (fun c hc ↦ hValidCuts c hc y hy)

end AlternatingCutStrategy

/-! ### 2. Parallel SDDiP node partitioning and synchronization equivalence (Appendix C) -/

section ParallelSDDiP

/-- Balanced modulo partitioning of `m` sampled node indices across `numProcs` parallel processes:
process `p : Fin numProcs` receives `{k : Fin m | k.val % numProcs = p.val}` (Appendix C,
Algorithm 2, lines 1422–1424 & 1469). -/
def balancedIndexPartition (numProcs m : ℕ) (p : Fin numProcs) :
    Finset (Fin m) :=
  Finset.univ.filter (fun k : Fin m ↦ k.val % numProcs = p.val)

/-- Membership in `balancedIndexPartition numProcs m p` holds iff `k.val % numProcs = p.val`. -/
@[simp, grind =] theorem mem_balancedIndexPartition_iff {numProcs m : ℕ}
    {p : Fin numProcs} {k : Fin m} :
    k ∈ balancedIndexPartition numProcs m p ↔ k.val % numProcs = p.val := by
  simp [balancedIndexPartition]

/-- Lifts `balancedIndexPartition` along an injection `nodes : Fin m ↪ Node` of sampled stage nodes
to obtain the node subset assigned to process `p : Fin numProcs` (Appendix C, Algorithm 2). -/
def balancedNodePartition {Node : Type*} (numProcs : ℕ) {m : ℕ}
    (nodes : Fin m ↪ Node) (p : Fin numProcs) : Finset Node :=
  (balancedIndexPartition numProcs m p).map nodes

/-- Membership characterization for `balancedNodePartition`. -/
@[simp, grind =] theorem mem_balancedNodePartition_iff {Node : Type*} {numProcs : ℕ}
    {m : ℕ} {nodes : Fin m ↪ Node} {p : Fin numProcs} {n : Node} :
    n ∈ balancedNodePartition numProcs nodes p ↔
      ∃ k : Fin m, k.val % numProcs = p.val ∧ nodes k = n := by
  simp [balancedNodePartition]

/-- Distinct processes receive disjoint index subsets under `balancedIndexPartition`. -/
theorem pairwiseDisjoint_balancedIndexPartition (numProcs m : ℕ) :
    (Set.univ : Set (Fin numProcs)).PairwiseDisjoint (balancedIndexPartition numProcs m) := by
  intro p₁ _ p₂ _ hNe; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro k hk₁ hk₂; apply hNe; ext
  exact (mem_balancedIndexPartition_iff.mp hk₁).symm.trans (mem_balancedIndexPartition_iff.mp hk₂)

/-- Distinct processes receive disjoint scenario-node subsets under `balancedNodePartition`. -/
theorem pairwiseDisjoint_balancedNodePartition {Node : Type*}
    (numProcs : ℕ) {m : ℕ} (nodes : Fin m ↪ Node) :
    (Set.univ : Set (Fin numProcs)).PairwiseDisjoint (balancedNodePartition numProcs nodes) := by
  intro p₁ hp₁ p₂ hp₂ hNe; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_map.mp hn₁
  obtain ⟨k₂, hk₂, hEq⟩ := Finset.mem_map.mp hn₂
  cases nodes.injective hEq
  exact Finset.disjoint_left.mp
    (pairwiseDisjoint_balancedIndexPartition numProcs m hp₁ hp₂ hNe) hk₁ hk₂

/-- The union of `balancedIndexPartition numProcs m p` over `p : Fin numProcs` is `Finset.univ`. -/
theorem biUnion_balancedIndexPartition (numProcs m : ℕ) [NeZero numProcs] :
    Finset.univ.biUnion (balancedIndexPartition numProcs m) = Finset.univ := by
  ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_balancedIndexPartition_iff, true_and,
    iff_true]
  exact ⟨⟨k.val % numProcs, Nat.mod_lt k.val (NeZero.pos numProcs)⟩, rfl⟩

/-- The union of `balancedNodePartition numProcs nodes p` across `p : Fin numProcs` equals the full
sampled stage-node set `Finset.univ.map nodes`. -/
theorem biUnion_balancedNodePartition {Node : Type*} [DecidableEq Node]
    (numProcs : ℕ) [NeZero numProcs] {m : ℕ} (nodes : Fin m ↪ Node) :
    Finset.univ.biUnion (balancedNodePartition numProcs nodes) = Finset.univ.map nodes := by
  ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_balancedNodePartition_iff, true_and,
    Finset.mem_map]
  exact ⟨fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨⟨k.val % numProcs, Nat.mod_lt k.val (NeZero.pos numProcs)⟩, k, rfl, hk⟩⟩

/-- Exact workload formula for `balancedIndexPartition`: process `p` receives `m / numProcs + 1`
indices if `p.val < m % numProcs`, and `m / numProcs` indices otherwise. -/
theorem card_balancedIndexPartition_eq (numProcs m : ℕ) (p : Fin numProcs) :
    (balancedIndexPartition numProcs m p).card =
      m / numProcs + if p.val < m % numProcs then 1 else 0 := by
  set q := m / numProcs + if p.val < m % numProcs then 1 else 0
  have hPos : 0 < numProcs := p.pos
  have hDivMod : numProcs * (m / numProcs) + m % numProcs = m := Nat.div_add_mod m numProcs
  have hModLt : m % numProcs < numProcs := Nat.mod_lt m hPos
  have hIndexLt : ∀ a : ℕ, a < q → numProcs * a + p.val < m := by
    intro a ha; dsimp [q] at ha; split_ifs at ha with hRem
    · have hMul := Nat.mul_le_mul_left numProcs (by omega : a ≤ m / numProcs); omega
    · have hMul := Nat.mul_le_mul_left numProcs (by omega : a + 1 ≤ m / numProcs)
      have hExpand : numProcs * a + numProcs ≤ numProcs * (m / numProcs) := by
        simpa [Nat.mul_add, Nat.mul_one] using hMul
      have hpLt := p.isLt; omega
  symm; rw [← Finset.card_range q]
  refine Finset.card_bij
    (fun a ha ↦ ⟨numProcs * a + p.val, hIndexLt a (Finset.mem_range.mp ha)⟩)
    (fun a _ ↦ ?_) (fun a₁ _ a₂ _ hEq ↦ ?_) (fun k hk ↦ ?_)
  · rw [mem_balancedIndexPartition_iff]; dsimp only
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
  · have hVal : numProcs * a₁ + p.val = numProcs * a₂ + p.val := congrArg Fin.val hEq
    exact Nat.eq_of_mul_eq_mul_left hPos (by omega)
  · have hkMod : k.val % numProcs = p.val := mem_balancedIndexPartition_iff.mp hk
    refine ⟨k.val / numProcs, Finset.mem_range.mpr ?_, ?_⟩
    · by_contra hNotLt
      have hGe : q ≤ k.val / numProcs := Nat.le_of_not_lt hNotLt
      have hkEq : numProcs * (k.val / numProcs) + p.val = k.val := by
        rw [← hkMod, Nat.div_add_mod]
      have hkLt := k.isLt; dsimp [q] at hGe; split_ifs at hGe with hRem
      · have hMul := Nat.mul_le_mul_left numProcs hGe
        have hExpand : numProcs * (m / numProcs) + numProcs ≤ numProcs * (k.val / numProcs) := by
          simpa [Nat.mul_add, Nat.mul_one] using hMul
        omega
      · have hMul : numProcs * (m / numProcs) ≤ numProcs * (k.val / numProcs) :=
          Nat.mul_le_mul_left numProcs (by omega)
        omega
    · ext; dsimp only; rw [← hkMod, Nat.div_add_mod]

/-- Workload balance across processors (Appendix C, p. 29, line 1469): every process receives
`m / numProcs` or `m / numProcs + 1` nodes, so any two processes differ by at most `1` node. -/
theorem card_balancedNodePartition_diff_le_one {Node : Type*}
    (numProcs : ℕ) {m : ℕ} (nodes : Fin m ↪ Node)
    (p₁ p₂ : Fin numProcs) :
    (balancedNodePartition numProcs nodes p₁).card ≤
      (balancedNodePartition numProcs nodes p₂).card + 1 := by
  rw [balancedNodePartition, balancedNodePartition, Finset.card_map, Finset.card_map,
    card_balancedIndexPartition_eq, card_balancedIndexPartition_eq]
  split_ifs <;> omega

/-- Origin-node master assignment in Parallel SDDiP (Appendix C, Algorithm 2, lines 1432–1434,
1457–1460, & 1469): assigns `{tree.root}` exclusively to the master process `0 : Fin numProcs` and
`∅` to all other processes. -/
def masterOriginAssignment {T : ℕ} {Node : Type*} [NeZero T] [Fintype Node]
    (numProcs : ℕ) [NeZero numProcs] (tree : ScenarioTree T Node)
    (p : Fin numProcs) : Finset Node :=
  if p = 0 then {tree.root} else ∅

/-- Master process `0` receives `{tree.root}` under `masterOriginAssignment`. -/
@[simp, grind =] theorem masterOriginAssignment_zero {T : ℕ} {Node : Type*}
    [NeZero T] [Fintype Node] (numProcs : ℕ) [NeZero numProcs] (tree : ScenarioTree T Node) :
    masterOriginAssignment numProcs tree 0 = {tree.root} := by simp [masterOriginAssignment]

/-- Any worker process `p ≠ 0` receives `∅` at stage `0` under `masterOriginAssignment`. -/
theorem masterOriginAssignment_ne_zero {T : ℕ} {Node : Type*} [NeZero T] [Fintype Node]
    (numProcs : ℕ) [NeZero numProcs] (tree : ScenarioTree T Node)
    {p : Fin numProcs} (hp : p ≠ 0) :
    masterOriginAssignment numProcs tree p = ∅ := by simp [masterOriginAssignment, hp]

/-- `masterOriginAssignment` partitions the entire stage-`0` node set `tree.stageNodes 0` across
`Fin numProcs` with pairwise disjointness. -/
theorem biUnion_masterOriginAssignment {T : ℕ} {Node : Type*} [NeZero T] [Fintype Node]
    [DecidableEq Node] (numProcs : ℕ) [NeZero numProcs] (tree : ScenarioTree T Node) :
    (Set.univ : Set (Fin numProcs)).PairwiseDisjoint (masterOriginAssignment numProcs tree) ∧
      Finset.univ.biUnion (masterOriginAssignment numProcs tree) = tree.stageNodes 0 := by
  refine ⟨fun p₁ _ p₂ _ hNe ↦ ?_, ?_⟩
  · dsimp only [Function.onFun, masterOriginAssignment]; split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hNe
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  · ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ScenarioTree.mem_stageNodes_iff,
      ScenarioTree.stage_eq_zero_iff]
    refine ⟨fun ⟨p, hn⟩ ↦ ?_, fun hEq ↦ ⟨0, by simp [hEq]⟩⟩
    unfold masterOriginAssignment at hn; split_ifs at hn
    · exact Finset.mem_singleton.mp hn
    · exact False.elim (Finset.notMem_empty n hn)

/-- Parallel-vs-sequential backward cut aggregation identity (Appendix C, Algorithm 2,
lines 1450–1455): aggregating per-process cut sets across all `p : Fin numProcs` after the stage
barrier yields the exact same `Finset` of cuts as sequential cut generation. -/
theorem biUnion_parallel_cuts_eq_sequential {Node Cut : Type*} [DecidableEq Cut]
    (numProcs : ℕ) [NeZero numProcs] {m : ℕ}
    (nodes : Fin m ↪ Node) (nodeCuts : Node → Finset Cut) :
    Finset.univ.biUnion
        (fun p : Fin numProcs ↦ (balancedNodePartition numProcs nodes p).biUnion nodeCuts) =
      (Finset.univ.map nodes).biUnion nodeCuts := by
  ext c; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_balancedNodePartition_iff,
    Finset.mem_map, true_and]
  exact ⟨fun ⟨_, _, ⟨k, _, rfl⟩, hc⟩ ↦ ⟨nodes k, ⟨k, rfl⟩, hc⟩,
    fun ⟨_, ⟨k, rfl⟩, hc⟩ ↦
      ⟨⟨k.val % numProcs, Nat.mod_lt k.val (NeZero.pos numProcs)⟩, nodes k, ⟨k, rfl, rfl⟩, hc⟩⟩

/-- Cut set collected by process `p : Fin numProcs` over its assigned backward-pass nodes
(Appendix C, Algorithm 2, lines 1450–1452). -/
noncomputable def parallelProcCuts {Node Facility Level : Type*}
    (numProcs : ℕ) {m : ℕ} (nodes : Fin m ↪ Node)
    (nodeCuts : Node → Finset (ℝ × NodeState Facility Level))
    (p : Fin numProcs) : Finset (ℝ × NodeState Facility Level) :=
  @Finset.biUnion _ _ (Classical.decEq _) (balancedNodePartition numProcs nodes p) nodeCuts

/-- Stage-wise barrier-aggregated cut set across all `numProcs` parallel processes (Appendix C,
Algorithm 2, lines 1453–1455). -/
noncomputable def parallelStageCuts {Node Facility Level : Type*}
    (numProcs : ℕ) {m : ℕ} (nodes : Fin m ↪ Node)
    (nodeCuts : Node → Finset (ℝ × NodeState Facility Level)) :
    Finset (ℝ × NodeState Facility Level) :=
  @Finset.biUnion _ _ (Classical.decEq _) Finset.univ (parallelProcCuts numProcs nodes nodeCuts)

/-- Sequential backward-pass cut set generated directly over all sampled stage nodes
`Finset.univ.map nodes`. -/
noncomputable def sequentialStageCuts {Node Facility Level : Type*} {m : ℕ}
    (nodes : Fin m ↪ Node) (nodeCuts : Node → Finset (ℝ × NodeState Facility Level)) :
    Finset (ℝ × NodeState Facility Level) :=
  @Finset.biUnion _ _ (Classical.decEq _) (Finset.univ.map nodes) nodeCuts

/-- `parallelStageCuts` equals `sequentialStageCuts` as a `Finset` of affine cuts, and induces the
exact same `cuttingPlaneSurrogate` function on every state `y` (Algorithm 2, lines 1453–1455). -/
theorem cuttingPlaneSurrogate_parallel_eq_sequential
    {Node Facility Level : Type*} [Fintype Facility] [Fintype Level]
    (numProcs : ℕ) [NeZero numProcs] {m : ℕ} (L : ℝ) (nodes : Fin m ↪ Node)
    (nodeCuts : Node → Finset (ℝ × NodeState Facility Level)) :
    parallelStageCuts numProcs nodes nodeCuts = sequentialStageCuts nodes nodeCuts ∧
      cuttingPlaneSurrogate L (parallelStageCuts numProcs nodes nodeCuts) =
        cuttingPlaneSurrogate L (sequentialStageCuts nodes nodeCuts) := by
  have hCuts : parallelStageCuts numProcs nodes nodeCuts = sequentialStageCuts nodes nodeCuts :=
    @biUnion_parallel_cuts_eq_sequential _ _ (Classical.decEq _) numProcs _ _ nodes nodeCuts
  exact ⟨hCuts, congrArg (cuttingPlaneSurrogate L) hCuts⟩

end ParallelSDDiP

/-! ### 3. Relative optimality gap termination criterion and concrete witness (Appendix D.8) -/

section TerminationCriterion

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- General relative-optimality-gap stopping certificate for SDDiP bridged to
`Optimization.relativeOptimalityGap` and `Optimization.eps_optimal_of_relativeOptimalityGap_le`:
whenever `0 < UB`, `LB ≤ P.zFixedSchedule w ≤ UB`, and `relativeOptimalityGap UB LB ≤ tol`, the
incumbent bound `UB` is within `tol * UB` of the optimal PAMSSP value `P.zFixedSchedule w`. -/
theorem sddip_termination_eps_optimal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ)
    (UB LB tol : ℝ) (hUBPos : 0 < UB)
    (hLB : LB ≤ P.zFixedSchedule w) (hUB : P.zFixedSchedule w ≤ UB)
    (hGap : relativeOptimalityGap UB LB ≤ tol) :
    (1 - tol) * UB ≤ P.zFixedSchedule w ∧
      UB - P.zFixedSchedule w ≤ tol * UB ∧
      0 ≤ UB - P.zFixedSchedule w := by
  have h1 : (1 - tol) * UB ≤ P.zFixedSchedule w :=
    one_sub_mul_inc_le_of_relativeOptimalityGap_le hUBPos hLB hGap
  refine ⟨h1, ?_, sub_nonneg.mpr hUB⟩
  linarith [show (1 - tol) * UB = UB - tol * UB by ring]

/-- Soundness of the `1%` relative optimality gap termination criterion
`(UB^k - LB^k) / UB^k ≤ 1 / 100` (Appendix D.8, p. 33, line 1629): if `0 < UB`,
`LB ≤ P.zFixedSchedule w ≤ UB`, and `relativeOptimalityGap UB LB ≤ 1 / 100`, then
`(99 / 100) * UB ≤ P.zFixedSchedule w` and `UB - P.zFixedSchedule w ≤ (1 / 100) * UB`. -/
theorem sddip_termination_one_percent_sound
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ)
    (UB LB : ℝ) (hUBPos : 0 < UB)
    (hLB : LB ≤ P.zFixedSchedule w) (hUB : P.zFixedSchedule w ≤ UB)
    (hGap : relativeOptimalityGap UB LB ≤ 1 / 100) :
    (99 / 100) * UB ≤ P.zFixedSchedule w ∧
      UB - P.zFixedSchedule w ≤ (1 / 100) * UB ∧
      0 ≤ UB - P.zFixedSchedule w := by
  have hEps := sddip_termination_eps_optimal P w UB LB (1 / 100) hUBPos hLB hUB hGap
  have hCoeff : (99 / 100 : ℝ) = 1 - 1 / 100 := by norm_num
  exact ⟨by rw [hCoeff]; exact hEps.1, hEps.2.1, hEps.2.2⟩

/-- End-to-end SDDiP termination soundness with root surrogate lower bound
`LB^k = P.forwardRootSubproblemVal w (cuttingPlaneSurrogate L rootCuts)`: valid root cuts guarantee
`LB^k ≤ P.zFixedSchedule w`, so `(UB - LB^k) / UB ≤ 1 / 100` certifies `1%`-optimality of `UB`. -/
theorem DSMMCPParams.sddip_rootSurrogate_termination_one_percent_sound
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t)
    {L : ℝ} {rootCuts : Finset (ℝ × NodeState Facility Level)}
    (hL : ∀ y, IsValidParentState P y → L ≤ P.expectedCostToGo w P.tree.root y)
    (hCuts : ∀ c ∈ rootCuts, ∀ y, IsValidParentState P y →
      c.1 + c.2 ⬝ᵥ y ≤ P.expectedCostToGo w P.tree.root y)
    {UB : ℝ} (hUBPos : 0 < UB) (hUB : P.zFixedSchedule w ≤ UB)
    (hGap : relativeOptimalityGap UB
      (P.forwardRootSubproblemVal w (cuttingPlaneSurrogate L rootCuts)) ≤ 1 / 100) :
    (99 / 100) * UB ≤ P.zFixedSchedule w ∧
      UB - P.zFixedSchedule w ≤ (1 / 100) * UB ∧
      0 ≤ UB - P.zFixedSchedule w := by
  have hLB : P.forwardRootSubproblemVal w (cuttingPlaneSurrogate L rootCuts) ≤
      P.zFixedSchedule w :=
    P.sddipLowerBound_le_zFixedSchedule hCov hCost hw fun y hy ↦
      cuttingPlaneSurrogate_le_of_valid (hL y hy) (fun c hc ↦ hCuts c hc y hy)
  exact sddip_termination_one_percent_sound P w UB
    (P.forwardRootSubproblemVal w (cuttingPlaneSurrogate L rootCuts)) hUBPos hLB hUB hGap

end TerminationCriterion

/-- Concrete non-vacuity witness on `twoStageCounterexampleParams` and the `4`-processor setup of
Appendix D.8 (line 1623): exhibits a concrete `StateVisitId` undergoing the three-visit cycle and
`zeta = 1` reset, verifies `3, 3, 2, 2` node-count balance for `10` sampled nodes across `4`
processes, and inhabits the `1%` optimality-gap certificate on `twoStageCounterexampleParams`. -/
theorem twoStageParams_enhancements_nonvacuous :
    let P := twoStageCounterexampleParams
    let sid : StateVisitId 2 (Fin 2) Unit (Fin 2) := P.tree.stateVisitId 0 0
    let mem₃ := alternatingVisitFold initAlternatingMemory [sid, sid, sid]
    (alternatingVisitStep (maybeResetMemory 1 mem₃) sid).1 = .generateLPCut ∧
      (balancedIndexPartition 4 10 0).card = 3 ∧ (balancedIndexPartition 4 10 1).card = 3 ∧
      (balancedIndexPartition 4 10 2).card = 2 ∧ (balancedIndexPartition 4 10 3).card = 2 ∧
      ∃ UB LB : ℝ, 0 < UB ∧ LB ≤ P.zFixedSchedule (msspSchedule 2) ∧
        P.zFixedSchedule (msspSchedule 2) ≤ UB ∧ relativeOptimalityGap UB LB ≤ 1 / 100 ∧
        UB - P.zFixedSchedule (msspSchedule 2) ≤ (1 / 100) * UB := by
  refine ⟨?_, by rw [card_balancedIndexPartition_eq]; decide,
    by rw [card_balancedIndexPartition_eq]; decide,
    by rw [card_balancedIndexPartition_eq]; decide,
    by rw [card_balancedIndexPartition_eq]; decide, ?_⟩
  · let sid : StateVisitId 2 (Fin 2) Unit (Fin 2) :=
      twoStageCounterexampleParams.tree.stateVisitId 0 0
    have hCyc := three_visit_cycle_fresh_state (sid := sid)
      vInt_subset_vLP_initAlternatingMemory (Set.notMem_empty sid)
    have hMem₃ : alternatingVisitFold initAlternatingMemory [sid, sid, sid] =
        ⟨{sid}, {sid}, 1⟩ := by
      simp only [alternatingVisitFold_cons, alternatingVisitFold_nil]
      simpa using congrArg Prod.snd hCyc.2.2
    change (alternatingVisitStep (maybeResetMemory 1
      (alternatingVisitFold initAlternatingMemory [sid, sid, sid])) sid).1 = .generateLPCut
    rw [hMem₃]; exact (alternatingVisitStep_maybeResetMemory_of_le (Nat.le_refl 1) sid).2.2.2
  · obtain ⟨_, hCost, ⟨traj, ⟨hFeas0, _, hFeas1, _, hTrueEq, _⟩, _⟩⟩ :=
      twoStageCounterexample_trajectory_cost
    let P := twoStageCounterexampleParams
    set zStar := P.zFixedSchedule (msspSchedule 2)
    have hCap (j : Unit) (l₁ l₂ n : Fin 2) : 0 ≤ P.capCost j l₁ l₂ n := by
      change 0 ≤ (if l₂ = 1 then (10 : ℝ) else 0); split_ifs <;> norm_num
    have hNonnegStep (n : Fin 2) (loc : NodeLocalDecision Unit Unit (Fin 2))
        (hY : IsBinaryVec loc.Y) (hX : ∀ i j, 0 ≤ loc.X i j) (hR : ∀ j, 0 ≤ loc.R j) :
        (∑ i : Unit, ∑ j : Unit, @ite ℝ (P.servicePairs i j) (Classical.propDecidable _)
          (P.transCost i j n * loc.X i j) 0) ≤ nodeStepCost P n loc := by
      rw [nodeStepCost_def]
      have h1 : 0 ≤ ∑ j : Unit, ∑ l₁ : Fin 2, ∑ l₂ : Fin 2,
          P.capCost j l₁ l₂ n * loc.Y (j, l₁, l₂) :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l₁ _ ↦ Finset.sum_nonneg fun l₂ _ ↦
          mul_nonneg (hCap j l₁ l₂ n) (hY (j, l₁, l₂)).nonneg
      have h2 : 0 ≤ ∑ a : Option Unit, ∑ b : Option Unit,
          @ite ℝ (P.relocPairs a b) (Classical.propDecidable _)
            (P.relocCost a b n * (loc.F a b : ℝ)) 0 :=
        Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
          split_ifs
          · exact mul_nonneg (hCost.1 a b n) (Nat.cast_nonneg _)
          · exact le_rfl
      have h4 : 0 ≤ ∑ j : Unit, P.outsourceCost n * loc.R j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCost.2.2 n) (hR j)
      linarith
    have hSum : nodeStepCost P 0 traj.1 + nodeStepCost P 1 traj.2 = zStar := by
      have hImm := trueTrajectoryCost_eq_sum_immediate
        (zStage := ![nodeStepCost P 0 traj.1 + P.expectedCostToGo (msspSchedule 2) 0 traj.1.Y,
          nodeStepCost P 1 traj.2])
        (immCost := ![nodeStepCost P 0 traj.1, nodeStepCost P 1 traj.2])
        (thetaHat := ![P.expectedCostToGo (msspSchedule 2) 0 traj.1.Y, 0])
        (fun t ↦ by fin_cases t <;> simp)
      rw [Fin.sum_univ_two] at hImm; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hImm
      exact hImm.symm.trans hTrueEq
    have hCost0 : 0 ≤ nodeStepCost P 0 traj.1 := by
      have hX0 : 0 ≤ ∑ i : Unit, ∑ j : Unit, @ite ℝ (P.servicePairs i j)
          (Classical.propDecidable _) (P.transCost i j 0 * traj.1.X i j) 0 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · exact mul_nonneg (hCost.2.1 i j 0) (hFeas0.x_nonneg i j)
          · exact le_rfl
      exact hX0.trans (hNonnegStep 0 traj.1 hFeas0.y_binary hFeas0.x_nonneg hFeas0.r_nonneg)
    have hCost1 : 1 ≤ nodeStepCost P 1 traj.2 := by
      have hSP (i j : Unit) : P.servicePairs i j := trivial
      have hDem : 1 ≤ traj.2.X () () := by
        have hd := hFeas1.demand_sat ()
        change 1 ≤ ∑ j : Unit, @ite ℝ (P.servicePairs () j) (Classical.propDecidable _)
          (traj.2.X () j) 0 at hd
        simpa [hSP] using hd
      have hX1 : 1 ≤ ∑ i : Unit, ∑ j : Unit, @ite ℝ (P.servicePairs i j)
          (Classical.propDecidable _) (P.transCost i j 1 * traj.2.X i j) 0 := by
        have hTVal (i j : Unit) : P.transCost i j 1 = 1 := rfl
        simpa [hSP, hTVal] using hDem
      exact hX1.trans (hNonnegStep 1 traj.2 hFeas1.y_binary hFeas1.x_nonneg hFeas1.r_nonneg)
    have hzPos : 0 < zStar := by linarith
    have hGap : relativeOptimalityGap zStar ((99 / 100) * zStar) ≤ 1 / 100 := by
      rw [relativeOptimalityGap_le_iff hzPos]
      have hCoeff : (1 - 1 / 100 : ℝ) = 99 / 100 := by norm_num
      rw [hCoeff]
    refine ⟨zStar, (99 / 100) * zStar, hzPos, by linarith, le_rfl, hGap,
      (sddip_termination_one_percent_sound P (msspSchedule 2) zStar ((99 / 100) * zStar)
        hzPos (by linarith) le_rfl hGap).2.1⟩

end

end Papers.arxiv_2601_11107
