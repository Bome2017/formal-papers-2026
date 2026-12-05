module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Walid Klibi, Benoit Montreuil,
"Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks",
arXiv:2601.11107 (v1), https://arxiv.org/abs/2601.11107. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_11107.PAMSSPModel
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Reformulation and Bellman Equivalence for DSMMCP

This module formalizes the nodewise dynamic programming reformulation, verification of the
Stochastic Dual Dynamic integer Programming (SDDiP) structural assumptions, Bellman recursion
equivalence, and stage-wise independence invariance under standard Lean axioms for *Modular and
Mobile Capacity Planning for Hyperconnected Supply Chain Networks* (`arXiv:2601.11107v1`).

## Main declarations

- **Binary state carrier and node-local decomposition**:
  - `Papers.arxiv_2601_11107.StateIdx`, `NodeState`, `decNodeState`, `modulesFromState`, and
    `IsValidParentState`: binary state vector $Y_n \in \{0, 1\}^{\boldsymbol{J} \times
    \boldsymbol{L} \times \boldsymbol{L}}$ and parent module-count elimination via equation (6).
  - `Papers.arxiv_2601_11107.NodeLocalDecision`, `extractNodeLocalDecision`, `assembleDecision`,
    `nodeStepCost`, `DSMMCPParams.IsRootStepFeasible`, `DSMMCPParams.IsChildStepFeasible`, and
    `DSMMCPParams.isScheduleFeasible_iff_nodewise`: nodewise Markovian factorization of PAMSSP.
- **SDDiP structural assumptions and Bellman value equivalence**:
  - `Papers.arxiv_2601_11107.DSMMCPParams.rootStepFeasible_nonempty`,
    `DSMMCPParams.childStepFeasible_nonempty`, and `nodeStepCostLowerBound_le`: binary state
    preservation, complete continuous recourse, and step-cost lower-boundedness.
  - `Papers.arxiv_2601_11107.DSMMCPParams.dpNodeVal`, `DSMMCPParams.expectedCostToGo`,
    `DSMMCPParams.dpRootVal`, `DSMMCPParams.dpNodeVal_eq`,
    `DSMMCPParams.dpRootVal_eq_zFixedSchedule`,
    `DSMMCPParams.dpNodeVal_eq_of_stagewiseIndependent`, and
    `DSMMCPParams.expectedCostToGo_eq_of_stagewiseIndependent`: recursive Bellman value functions,
    equivalence $z_{\mathrm{DP}}^* = z^*(\boldsymbol{w})$, and stage-wise independence invariance
    of node value and expected cost-to-go functions.

## Source correspondence

- **Section 4.1 (, –)**: `StateIdx`, `NodeState`,
  `modulesFromState`, `IsValidParentState`, `NodeLocalDecision`, `nodeStepCost`,
  `DSMMCPParams.IsRootStepFeasible`, `DSMMCPParams.IsChildStepFeasible`,
  `DSMMCPParams.isScheduleFeasible_iff_nodewise`, `DSMMCPParams.dpNodeVal`,
  `DSMMCPParams.expectedCostToGo`, `DSMMCPParams.dpRootVal`, `DSMMCPParams.dpNodeVal_eq`, and
  `DSMMCPParams.dpRootVal_eq_zFixedSchedule`.
- **Section 4.2 (`SDDiP Algorithm` assumptions 1–5) & Section 4.2.1 (line 737)**:
  `DSMMCPParams.rootStepFeasible_nonempty`, `DSMMCPParams.childStepFeasible_nonempty`,
  `nodeStepCostLowerBound_le`, `DSMMCPParams.SubtreeIsomorphism`,
  `DSMMCPParams.dpNodeVal_eq_of_stagewiseIndependent`, and
  `DSMMCPParams.expectedCostToGo_eq_of_stagewiseIndependent`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_11107

open Optimization

@[expose] public section

/-! ### 1. Binary state carrier and node-local decomposition (Section 4.1) -/

/-- Triple index `(j, l₁, l₂)` of binary facility capacity-level transition state variables. -/
abbrev StateIdx (Facility Level : Type*) : Type _ := Facility × Level × Level

/-- Node binary-state vector $Y_n : \boldsymbol{J} \times \boldsymbol{L} \times \boldsymbol{L} \to
\mathbb{R}$, represented as `StateIdx Facility Level → ℝ` for direct compatibility with
`Optimization.IsBinaryVec`, `Optimization.IsUnitIntervalVec`, `dotProduct`, and
`Optimization.copySubproblemVal`. -/
abbrev NodeState (Facility Level : Type*) : Type _ := StateIdx Facility Level → ℝ

/-- Extracts the state vector $Y_n$ of a global DSMMCP decision `dec` at scenario node `n`. -/
def decNodeState {Node DemandLoc Facility Level : Type*}
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (n : Node) :
    NodeState Facility Level :=
  fun ⟨j, l₁, l₂⟩ ↦ dec.Y j l₁ l₂ n

@[simp, grind =]
theorem decNodeState_apply {Node DemandLoc Facility Level : Type*}
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (n : Node)
    (j : Facility) (l₁ l₂ : Level) :
    decNodeState dec n (j, l₁, l₂) = dec.Y j l₁ l₂ n := rfl

/-- Single-node decision tuple `(Y, F, S, X, R)` separating the binary capacity-transition state
`Y` from the node-local operational variables `(F, S, X, R)`. -/
@[ext]
structure NodeLocalDecision (DemandLoc Facility Level : Type*) where
  /-- Binary capacity-level transition state vector $Y_n$. -/
  Y : NodeState Facility Level
  /-- Nonnegative integer module relocation/rental/return flow $F_{a, b, n}$. -/
  F : Option Facility → Option Facility → ℕ
  /-- Nonnegative integer number of deployed capacity modules $S_{j, n}$. -/
  S : Facility → ℕ
  /-- Continuous customer demand assignment volume $X_{i, j, n}$. -/
  X : DemandLoc → Facility → ℝ
  /-- Continuous outsourced demand volume $R_{j, n}$. -/
  R : Facility → ℝ

/-- Extracts the node-local decision tuple of `dec` at scenario node `n`. -/
def extractNodeLocalDecision {Node DemandLoc Facility Level : Type*}
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (n : Node) :
    NodeLocalDecision DemandLoc Facility Level where
  Y := decNodeState dec n
  F a b := dec.F a b n
  S j := dec.S j n
  X i j := dec.X i j n
  R j := dec.R j n

/-- Assembles a global `DSMMCPDecision` from node-local decisions across `Node`. -/
def assembleDecision {Node DemandLoc Facility Level : Type*}
    (locs : Node → NodeLocalDecision DemandLoc Facility Level) :
    DSMMCPDecision Node DemandLoc Facility Level where
  Y j l₁ l₂ n := (locs n).Y (j, l₁, l₂)
  F a b n := (locs n).F a b
  S j n := (locs n).S j
  X i j n := (locs n).X i j
  R j n := (locs n).R j

@[simp, grind =]
theorem extractNodeLocalDecision_assembleDecision {Node DemandLoc Facility Level : Type*}
    (locs : Node → NodeLocalDecision DemandLoc Facility Level) (n : Node) :
    extractNodeLocalDecision (assembleDecision locs) n = locs n := rfl

@[simp, grind =]
theorem assembleDecision_extractNodeLocalDecision {Node DemandLoc Facility Level : Type*}
    (dec : DSMMCPDecision Node DemandLoc Facility Level) :
    assembleDecision (extractNodeLocalDecision dec) = dec := rfl

@[simp, grind =]
theorem decNodeState_assembleDecision {Node DemandLoc Facility Level : Type*}
    (locs : Node → NodeLocalDecision DemandLoc Facility Level) (n : Node) :
    decNodeState (assembleDecision locs) n = (locs n).Y := rfl

/-- Every real-valued function on `NodeState Facility Level` is bounded below across the finite set
of binary state vectors `{y | IsBinaryVec y}`. -/
theorem exists_lowerBound_isBinaryVec {Facility Level : Type*} [Finite Facility] [Finite Level]
    (phi : NodeState Facility Level → ℝ) :
    ∃ B : ℝ, ∀ y : NodeState Facility Level, IsBinaryVec y → B ≤ phi y := by
  classical
  let _ := Fintype.ofFinite Facility
  let _ := Fintype.ofFinite Level
  let decode : (StateIdx Facility Level → Bool) → NodeState Facility Level :=
    fun b p ↦ if b p then 1 else 0
  let vals : Finset ℝ := Finset.univ.image (fun b ↦ phi (decode b))
  have hNe : vals.Nonempty :=
    ⟨phi (decode fun _ ↦ false), Finset.mem_image.mpr ⟨fun _ ↦ false, Finset.mem_univ _, rfl⟩⟩
  refine ⟨vals.min' hNe, fun y hy ↦ ?_⟩
  let b : StateIdx Facility Level → Bool := fun p ↦ decide (y p = 1)
  have hEq : decode b = y := by
    ext p
    rcases (isBinary_iff _).mp (hy p) with h0 | h1 <;> simp [decode, b, *]
  rw [← hEq]
  exact Finset.min'_le vals _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)

section NodeDecomposition

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Eliminates the deployed module count $S_{j, a(n)}$ in terms of the state vector $y = Y_{a(n)}$
via $\sum_{l_1, l_2 \in \boldsymbol{L}} u_{j, l_2} y_{j, l_1, l_2}$ (Section 4.1, eq. 6). -/
noncomputable def modulesFromState
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (y : NodeState Facility Level) (j : Facility) : ℝ :=
  ∑ l₁ : Level, ∑ l₂ : Level, (P.modulesAtLevel j l₂ : ℝ) * y (j, l₁, l₂)

theorem modulesFromState_def
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (y : NodeState Facility Level) (j : Facility) :
    modulesFromState P y j =
      ∑ l₁ : Level, ∑ l₂ : Level, (P.modulesAtLevel j l₂ : ℝ) * y (j, l₁, l₂) := rfl

/-- Valid binary parent state predicate requiring `y ∈ {0, 1}^{J × L × L}` and exactly one
selected transition pair `(l₁, l₂)` at every facility `j`. -/
structure IsValidParentState
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (y : NodeState Facility Level) : Prop where
  y_binary : IsBinaryVec y
  unique_transition : ∀ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, y (j, l₁, l₂) = 1

theorem isValidParentState_iff
    (P : DSMMCPParams T Node DemandLoc Facility Level) (y : NodeState Facility Level) :
    IsValidParentState P y ↔
      IsBinaryVec y ∧ ∀ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, y (j, l₁, l₂) = 1 :=
  ⟨fun h ↦ ⟨h.y_binary, h.unique_transition⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every valid parent state determines an active capacity level `l : Level` at facility `j` whose
column sum is `1` (with all other columns summing to `0`) and whose module count equals
`modulesFromState P y j`. -/
theorem IsValidParentState.exists_activeLevel
    {P : DSMMCPParams T Node DemandLoc Facility Level}
    {y : NodeState Facility Level} (hy : IsValidParentState P y) (j : Facility) :
    ∃ l : Level,
      (∀ l₂ : Level, (∑ l₁ : Level, y (j, l₁, l₂)) =
        @ite ℝ (l₂ = l) (Classical.propDecidable _) 1 0) ∧
        modulesFromState P y j = (P.modulesAtLevel j l : ℝ) := by
  classical
  have hNonneg (l₁ l₂ : Level) : 0 ≤ y (j, l₁, l₂) := (hy.y_binary (j, l₁, l₂)).nonneg
  have hColSum : ∑ l₂ : Level, ∑ l₁ : Level, y (j, l₁, l₂) = 1 := by
    rw [Finset.sum_comm, hy.unique_transition j]
  have hColNonneg (l₂ : Level) : 0 ≤ ∑ l₁ : Level, y (j, l₁, l₂) :=
    Finset.sum_nonneg fun l₁ _ ↦ hNonneg l₁ l₂
  obtain ⟨l, hlPos⟩ : ∃ l : Level, 0 < ∑ l₁ : Level, y (j, l₁, l) := by
    by_contra hAll; push Not at hAll
    have hZero := Finset.sum_eq_zero fun l₂ (_ : l₂ ∈ Finset.univ) ↦
      le_antisymm (hAll l₂) (hColNonneg l₂)
    linarith
  obtain ⟨l₁₀, hl₁₀Pos⟩ : ∃ l₁₀ : Level, 0 < y (j, l₁₀, l) := by
    by_contra hAll; push Not at hAll
    have hZero := Finset.sum_eq_zero fun l₁ (_ : l₁ ∈ Finset.univ) ↦
      le_antisymm (hAll l₁) (hNonneg l₁ l)
    linarith
  have hyOne : y (j, l₁₀, l) = 1 :=
    ((isBinary_iff _).mp (hy.y_binary (j, l₁₀, l))).resolve_left (by linarith)
  have hColGe : 1 ≤ ∑ l₁ : Level, y (j, l₁, l) :=
    hyOne ▸ Finset.single_le_sum (fun l₁ _ ↦ hNonneg l₁ l) (Finset.mem_univ l₁₀)
  have hSplit := (Finset.add_sum_erase Finset.univ
    (fun l₂ ↦ ∑ l₁ : Level, y (j, l₁, l₂)) (Finset.mem_univ l)).symm
  have hRestNonneg : 0 ≤ ∑ l₂ ∈ Finset.univ.erase l, ∑ l₁ : Level, y (j, l₁, l₂) :=
    Finset.sum_nonneg fun l₂ _ ↦ hColNonneg l₂
  have hColEqOne : ∑ l₁ : Level, y (j, l₁, l) = 1 := by linarith
  have hRestZero : ∑ l₂ ∈ Finset.univ.erase l, ∑ l₁ : Level, y (j, l₁, l₂) = 0 := by linarith
  have hInd (l₂ : Level) :
      (∑ l₁ : Level, y (j, l₁, l₂)) = @ite ℝ (l₂ = l) (Classical.propDecidable _) 1 0 := by
    by_cases hl₂ : l₂ = l
    · simp only [hl₂, ↓reduceIte, hColEqOne]
    · simp only [hl₂, ↓reduceIte]
      have hLe := Finset.single_le_sum (fun l₂' _ ↦ hColNonneg l₂')
        (Finset.mem_erase.mpr ⟨hl₂, Finset.mem_univ l₂⟩)
      exact le_antisymm (hLe.trans hRestZero.le) (hColNonneg l₂)
  refine ⟨l, hInd, ?_⟩
  rw [modulesFromState_def, Finset.sum_comm]
  calc
    ∑ l₂ : Level, ∑ l₁ : Level, (P.modulesAtLevel j l₂ : ℝ) * y (j, l₁, l₂)
      = ∑ l₂ : Level, (P.modulesAtLevel j l₂ : ℝ) *
          @ite ℝ (l₂ = l) (Classical.propDecidable _) 1 0 :=
        Finset.sum_congr rfl fun l₂ _ ↦ by rw [← Finset.mul_sum, hInd l₂]
    _ = (P.modulesAtLevel j l : ℝ) := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro l₂ _ hl₂; simp [hl₂]
        · intro hnot; exact (hnot (Finset.mem_univ l)).elim

/-- Net module relocation inflow into facility `j` for a node-local decision `loc`. -/
noncomputable def netLocalRelocInflow
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (loc : NodeLocalDecision DemandLoc Facility Level) (j : Facility) : ℝ :=
  (∑ a : Option Facility,
      @ite ℝ (P.relocPairs a (some j)) (Classical.propDecidable _) (loc.F a (some j) : ℝ) 0) -
    (∑ b : Option Facility,
      @ite ℝ (P.relocPairs (some j) b) (Classical.propDecidable _) (loc.F (some j) b : ℝ) 0)

theorem netLocalRelocInflow_def
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (loc : NodeLocalDecision DemandLoc Facility Level) (j : Facility) :
    netLocalRelocInflow P loc j =
      (∑ a : Option Facility,
          @ite ℝ (P.relocPairs a (some j)) (Classical.propDecidable _)
            (loc.F a (some j) : ℝ) 0) -
        (∑ b : Option Facility,
          @ite ℝ (P.relocPairs (some j) b) (Classical.propDecidable _)
            (loc.F (some j) b : ℝ) 0) := rfl

@[simp, grind =]
theorem netLocalRelocInflow_extractNodeLocalDecision
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (n : Node) (j : Facility) :
    netLocalRelocInflow P (extractNodeLocalDecision dec n) j = netRelocInflow P dec j n := rfl

/-- Single-node immediate cost of a node-local decision `loc` at scenario node `n`. -/
noncomputable def nodeStepCost
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (loc : NodeLocalDecision DemandLoc Facility Level) : ℝ :=
  (∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, P.capCost j l₁ l₂ n * loc.Y (j, l₁, l₂)) +
    (∑ a : Option Facility, ∑ b : Option Facility,
      @ite ℝ (P.relocPairs a b) (Classical.propDecidable _)
        (P.relocCost a b n * (loc.F a b : ℝ)) 0) +
    (∑ i : DemandLoc, ∑ j : Facility,
      @ite ℝ (P.servicePairs i j) (Classical.propDecidable _)
        (P.transCost i j n * loc.X i j) 0) +
    (∑ j : Facility, P.outsourceCost n * loc.R j)

theorem nodeStepCost_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (loc : NodeLocalDecision DemandLoc Facility Level) :
    nodeStepCost P n loc =
      (∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, P.capCost j l₁ l₂ n * loc.Y (j, l₁, l₂)) +
        (∑ a : Option Facility, ∑ b : Option Facility,
          @ite ℝ (P.relocPairs a b) (Classical.propDecidable _)
            (P.relocCost a b n * (loc.F a b : ℝ)) 0) +
        (∑ i : DemandLoc, ∑ j : Facility,
          @ite ℝ (P.servicePairs i j) (Classical.propDecidable _)
            (P.transCost i j n * loc.X i j) 0) +
        (∑ j : Facility, P.outsourceCost n * loc.R j) := rfl

@[simp, grind =]
theorem nodeStepCost_extractNodeLocalDecision
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (n : Node) :
    nodeStepCost P n (extractNodeLocalDecision dec n) = nodeCost P dec n := rfl

@[simp, grind =]
theorem nodeStepCost_assembleDecision
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (locs : Node → NodeLocalDecision DemandLoc Facility Level) (n : Node) :
    nodeCost P (assembleDecision locs) n = nodeStepCost P n (locs n) := rfl

/-- Nodewise feasibility of a local decision `loc` at `P.tree.root` under revision schedule `w`. -/
structure DSMMCPParams.IsRootStepFeasible
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ)
    (loc : NodeLocalDecision DemandLoc Facility Level) : Prop where
  demand_sat :
    ∀ i, P.demand i P.tree.root ≤
      ∑ j : Facility, @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0
  cap_outsource :
    ∀ j, (∑ i : DemandLoc,
        @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0) ≤
      P.throughput j P.tree.root * (loc.S j : ℝ) + loc.R j
  flow_root :
    ∀ j, (loc.S j : ℝ) = (P.modulesAtLevel j (P.initLevel j) : ℝ) + netLocalRelocInflow P loc j
  modules_link : ∀ j, (loc.S j : ℝ) = modulesFromState P loc.Y j
  init_transition : ∀ j, ∑ l : Level, loc.Y (j, P.initLevel j, l) = 1
  unique_transition : ∀ j, ∑ l₁ : Level, ∑ l₂ : Level, loc.Y (j, l₁, l₂) = 1
  revision_bound : ∀ j l₁ l₂, l₁ ≠ l₂ → loc.Y (j, l₁, l₂) ≤ w (P.tree.stage P.tree.root)
  y_binary : IsBinaryVec loc.Y
  f_support : ∀ a b, ¬ P.relocPairs a b → loc.F a b = 0
  x_support : ∀ i j, ¬ P.servicePairs i j → loc.X i j = 0
  x_nonneg : ∀ i j, 0 ≤ loc.X i j
  r_nonneg : ∀ j, 0 ≤ loc.R j

/-- Nodewise feasibility of a local decision `loc` at a non-root node `n` given parent state
`yParent` under revision schedule `w` (eliminating $S_{a(n)}$ via `modulesFromState P yParent`). -/
structure DSMMCPParams.IsChildStepFeasible
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (yParent : NodeState Facility Level)
    (loc : NodeLocalDecision DemandLoc Facility Level) : Prop where
  demand_sat :
    ∀ i, P.demand i n ≤
      ∑ j : Facility, @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0
  cap_outsource :
    ∀ j, (∑ i : DemandLoc,
        @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0) ≤
      P.throughput j n * (loc.S j : ℝ) + loc.R j
  flow_step : ∀ j, (loc.S j : ℝ) = modulesFromState P yParent j + netLocalRelocInflow P loc j
  modules_link : ∀ j, (loc.S j : ℝ) = modulesFromState P loc.Y j
  level_conservation : ∀ j l, ∑ l₁ : Level, yParent (j, l₁, l) = ∑ l₂ : Level, loc.Y (j, l, l₂)
  unique_transition : ∀ j, ∑ l₁ : Level, ∑ l₂ : Level, loc.Y (j, l₁, l₂) = 1
  revision_bound : ∀ j l₁ l₂, l₁ ≠ l₂ → loc.Y (j, l₁, l₂) ≤ w (P.tree.stage n)
  y_binary : IsBinaryVec loc.Y
  f_support : ∀ a b, ¬ P.relocPairs a b → loc.F a b = 0
  x_support : ∀ i j, ¬ P.servicePairs i j → loc.X i j = 0
  x_nonneg : ∀ i j, 0 ≤ loc.X i j
  r_nonneg : ∀ j, 0 ≤ loc.R j

/-- Global PAMSSP schedule feasibility factors into root-step feasibility at `P.tree.root` and
Markovian child-step feasibility at every non-root node `n ≠ P.tree.root` coupled solely through
the parent binary state `decNodeState dec (P.tree.parent n)`. -/
theorem DSMMCPParams.isScheduleFeasible_iff_nodewise
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) :
    P.IsScheduleFeasible w dec ↔
      P.IsRootStepFeasible w (extractNodeLocalDecision dec P.tree.root) ∧
        ∀ n : Node, n ≠ P.tree.root →
          P.IsChildStepFeasible w n (decNodeState dec (P.tree.parent n))
            (extractNodeLocalDecision dec n) := by
  constructor
  · intro h
    refine ⟨⟨fun i ↦ h.demand_sat i _, fun j ↦ h.cap_outsource j _, h.flow_root,
        fun j ↦ h.modules_link j _, h.init_transition, fun j ↦ h.unique_transition j _,
        fun j l₁ l₂ ↦ h.revision_bound j l₁ l₂ _, fun ⟨j, l₁, l₂⟩ ↦ h.y_binary j l₁ l₂ _,
        fun a b ↦ h.f_support a b _, fun i j ↦ h.x_support i j _,
        fun i j ↦ h.x_nonneg i j _, fun j ↦ h.r_nonneg j _⟩,
      fun n hn ↦ ⟨fun i ↦ h.demand_sat i n, fun j ↦ h.cap_outsource j n, fun j ↦ ?_,
        fun j ↦ h.modules_link j n, fun j l ↦ h.level_conservation j l n hn,
        fun j ↦ h.unique_transition j n, fun j l₁ l₂ ↦ h.revision_bound j l₁ l₂ n,
        fun ⟨j, l₁, l₂⟩ ↦ h.y_binary j l₁ l₂ n, fun a b ↦ h.f_support a b n,
        fun i j ↦ h.x_support i j n, fun i j ↦ h.x_nonneg i j n, fun j ↦ h.r_nonneg j n⟩⟩
    change (dec.S j n : ℝ) = modulesFromState P (decNodeState dec (P.tree.parent n)) j +
      netLocalRelocInflow P (extractNodeLocalDecision dec n) j
    rw [netLocalRelocInflow_extractNodeLocalDecision, h.flow_step j n hn,
      h.modules_link j (P.tree.parent n)]
    rfl
  · rintro ⟨hRoot, hChild⟩
    classical
    have hMod : ∀ j n, (dec.S j n : ℝ) = modulesFromState P (decNodeState dec n) j := fun j n ↦
      if hn : n = P.tree.root then hn ▸ hRoot.modules_link j else (hChild n hn).modules_link j
    exact
      { demand_sat := fun i n ↦
          if hn : n = P.tree.root then hn ▸ hRoot.demand_sat i else (hChild n hn).demand_sat i
        cap_outsource := fun j n ↦
          if hn : n = P.tree.root then hn ▸ hRoot.cap_outsource j else (hChild n hn).cap_outsource j
        flow_root := hRoot.flow_root
        flow_step := fun j n hn ↦ hMod j (P.tree.parent n) ▸ (hChild n hn).flow_step j
        modules_link := hMod
        init_transition := hRoot.init_transition
        level_conservation := fun j l n hn ↦ (hChild n hn).level_conservation j l
        unique_transition := fun j n ↦
          if hn : n = P.tree.root then hn ▸ hRoot.unique_transition j
          else (hChild n hn).unique_transition j
        revision_bound := fun j l₁ l₂ n hne ↦
          if hn : n = P.tree.root then hn ▸ hRoot.revision_bound j l₁ l₂ hne
          else (hChild n hn).revision_bound j l₁ l₂ hne
        y_binary := fun j l₁ l₂ n ↦
          if hn : n = P.tree.root then hn ▸ hRoot.y_binary (j, l₁, l₂)
          else (hChild n hn).y_binary (j, l₁, l₂)
        f_support := fun a b n hab ↦
          if hn : n = P.tree.root then hn ▸ hRoot.f_support a b hab
          else (hChild n hn).f_support a b hab
        x_support := fun i j n hij ↦
          if hn : n = P.tree.root then hn ▸ hRoot.x_support i j hij
          else (hChild n hn).x_support i j hij
        x_nonneg := fun i j n ↦
          if hn : n = P.tree.root then hn ▸ hRoot.x_nonneg i j else (hChild n hn).x_nonneg i j
        r_nonneg := fun j n ↦
          if hn : n = P.tree.root then hn ▸ hRoot.r_nonneg j else (hChild n hn).r_nonneg j }

/-! ### 2. Verification of SDDiP structural assumptions (Section 4.2) -/

/-- Any root-feasible local decision produces a valid binary parent state (`IsBinaryVec loc.Y`). -/
theorem DSMMCPParams.IsRootStepFeasible.isValidParentState
    {P : DSMMCPParams T Node DemandLoc Facility Level} {w : Fin T → ℝ}
    {loc : NodeLocalDecision DemandLoc Facility Level}
    (h : P.IsRootStepFeasible w loc) : IsValidParentState P loc.Y :=
  ⟨h.y_binary, h.unique_transition⟩

/-- Any child-feasible local decision produces a valid binary parent state (`IsBinaryVec loc.Y`). -/
theorem DSMMCPParams.IsChildStepFeasible.isValidParentState
    {P : DSMMCPParams T Node DemandLoc Facility Level} {w : Fin T → ℝ} {n : Node}
    {yParent : NodeState Facility Level} {loc : NodeLocalDecision DemandLoc Facility Level}
    (h : P.IsChildStepFeasible w n yParent loc) : IsValidParentState P loc.Y :=
  ⟨h.y_binary, h.unique_transition⟩

private noncomputable def stationaryStepDecision
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (n : Node) (lvl : Facility → Level) :
    NodeLocalDecision DemandLoc Facility Level := by
  classical
  let chosenFac : DemandLoc → Facility := fun i ↦ (hCov i).choose
  let Xval : DemandLoc → Facility → ℝ :=
    fun i j ↦ if j = chosenFac i then max (P.demand i n) 0 else 0
  exact
    { Y := fun ⟨j, l₁, l₂⟩ ↦ if l₁ = lvl j ∧ l₂ = lvl j then 1 else 0
      F := fun _ _ ↦ 0
      S := fun j ↦ P.modulesAtLevel j (lvl j)
      X := Xval
      R := fun j ↦ max 0 ((∑ i : DemandLoc,
        @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (Xval i j) 0) -
        P.throughput j n * (P.modulesAtLevel j (lvl j) : ℝ)) }

private theorem stationaryStepDecision_base
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (n : Node) (lvl : Facility → Level) :
    let loc := stationaryStepDecision P hCov n lvl
    (∀ i, P.demand i n ≤
        ∑ j : Facility, @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0) ∧
      (∀ j, (∑ i : DemandLoc,
          @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0) ≤
        P.throughput j n * (loc.S j : ℝ) + loc.R j) ∧
      (∀ j, netLocalRelocInflow P loc j = 0) ∧
      (∀ j, (loc.S j : ℝ) = modulesFromState P loc.Y j) ∧
      (∀ j, ∑ l₁ : Level, ∑ l₂ : Level, loc.Y (j, l₁, l₂) = 1) ∧
      (∀ j l₁ l₂, l₁ ≠ l₂ → loc.Y (j, l₁, l₂) = 0) ∧
      IsBinaryVec loc.Y ∧
      (∀ i j, ¬ P.servicePairs i j → loc.X i j = 0) ∧
      (∀ i j, 0 ≤ loc.X i j) ∧
      (∀ j, 0 ≤ loc.R j) := by
  classical
  set loc := stationaryStepDecision P hCov n lvl
  let chosenFac : DemandLoc → Facility := fun i ↦ (hCov i).choose
  have hChosen (i : DemandLoc) : P.servicePairs i (chosenFac i) := (hCov i).choose_spec
  have hX (i : DemandLoc) (j : Facility) :
      loc.X i j = if j = chosenFac i then max (P.demand i n) 0 else 0 := rfl
  have hY (j : Facility) (l₁ l₂ : Level) :
      loc.Y (j, l₁, l₂) = if l₁ = lvl j ∧ l₂ = lvl j then 1 else 0 := rfl
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun j l₁ l₂ hne ↦ ?_, fun ⟨j, l₁, l₂⟩ ↦ ?_, fun i j hnot ↦ ?_, fun i j ↦ ?_,
    fun _ ↦ le_max_left 0 _⟩
  · rw [Finset.sum_eq_single (chosenFac i)]
    · simp [hX, hChosen i]
    · intro j _ hj; simp [hX, hj]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · linarith [show (∑ i : DemandLoc,
        @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0) -
      P.throughput j n * (loc.S j : ℝ) ≤ loc.R j from le_max_right 0 _]
  · simp [netLocalRelocInflow, loc, stationaryStepDecision]
  · rw [modulesFromState_def, Finset.sum_eq_single (lvl j)]
    · rw [Finset.sum_eq_single (lvl j)]
      · simp [hY]; rfl
      · intro l₂ _ hl₂; simp [hY, hl₂]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro l₁ _ hl₁; exact Finset.sum_eq_zero fun l₂ _ ↦ by simp [hY, hl₁]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single (lvl j)]
    · rw [Finset.sum_eq_single (lvl j)]
      · simp [hY]
      · intro l₂ _ hl₂; simp [hY, hl₂]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro l₁ _ hl₁; exact Finset.sum_eq_zero fun l₂ _ ↦ by simp [hY, hl₁]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [hY, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hne rfl).elim
  · rw [hY]; split_ifs; exacts [isBinary_one, isBinary_zero]
  · rw [hX, ite_eq_right_iff]; rintro rfl; exact (hnot (hChosen i)).elim
  · rw [hX]; split_ifs; exacts [le_max_right _ _, le_rfl]

/-- Complete continuous recourse at the root node under `HasCompleteServiceCoverage` and `0 ≤ w 0`.
-/
theorem DSMMCPParams.rootStepFeasible_nonempty
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) {w : Fin T → ℝ} (hw0 : 0 ≤ w 0) :
    {loc | P.IsRootStepFeasible w loc}.Nonempty := by
  classical
  obtain ⟨hDem, hCap, hFlow0, hMod, hUniq, hOff, hBin, hXSup, hX0, hR0⟩ :=
    stationaryStepDecision_base P hCov P.tree.root P.initLevel
  refine ⟨stationaryStepDecision P hCov P.tree.root P.initLevel,
    ⟨hDem, hCap, fun j ↦ by rw [hFlow0 j, add_zero]; rfl, hMod, fun j ↦ ?_, hUniq,
      fun j l₁ l₂ hne ↦ by rw [hOff j l₁ l₂ hne, P.tree.stage_root]; exact hw0,
      hBin, fun _ _ _ ↦ rfl, hXSup, hX0, hR0⟩⟩
  rw [Finset.sum_eq_single (P.initLevel j)]
  · change (if P.initLevel j = P.initLevel j ∧ P.initLevel j = P.initLevel j
      then (1 : ℝ) else 0) = 1
    simp
  · intro l _ hl
    change (if P.initLevel j = P.initLevel j ∧ l = P.initLevel j then (1 : ℝ) else 0) = 0
    simp [hl]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Complete continuous recourse at every child node `n`: for any valid binary parent state
`yParent` and `0 ≤ w (P.tree.stage n)`, `{loc | P.IsChildStepFeasible w n yParent loc}` is
nonempty. -/
theorem DSMMCPParams.childStepFeasible_nonempty
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) {w : Fin T → ℝ} {n : Node}
    (hwn : 0 ≤ w (P.tree.stage n)) {yParent : NodeState Facility Level}
    (hy : IsValidParentState P yParent) :
    {loc | P.IsChildStepFeasible w n yParent loc}.Nonempty := by
  classical
  let lPar : Facility → Level := fun j ↦ (hy.exists_activeLevel j).choose
  have hlPar : ∀ j,
      (∀ l₂, (∑ l₁, yParent (j, l₁, l₂)) = @ite ℝ (l₂ = lPar j) (Classical.propDecidable _) 1 0) ∧
        modulesFromState P yParent j = (P.modulesAtLevel j (lPar j) : ℝ) :=
    fun j ↦ (hy.exists_activeLevel j).choose_spec
  obtain ⟨hDem, hCap, hFlow0, hMod, hUniq, hOff, hBin, hXSup, hX0, hR0⟩ :=
    stationaryStepDecision_base P hCov n lPar
  refine ⟨stationaryStepDecision P hCov n lPar,
    ⟨hDem, hCap, fun j ↦ ?_, hMod, fun j l ↦ ?_, hUniq,
      fun j l₁ l₂ hne ↦ by rw [hOff j l₁ l₂ hne]; exact hwn,
      hBin, fun _ _ _ ↦ rfl, hXSup, hX0, hR0⟩⟩
  · change (P.modulesAtLevel j (lPar j) : ℝ) =
      modulesFromState P yParent j + netLocalRelocInflow P (stationaryStepDecision P hCov n lPar) j
    rw [(hlPar j).2, hFlow0 j, add_zero]
  · rw [(hlPar j).1 l]
    by_cases hl : l = lPar j
    · simp only [hl, ↓reduceIte]; subst hl; symm
      rw [Finset.sum_eq_single (lPar j)]
      · change (if lPar j = lPar j ∧ lPar j = lPar j then (1 : ℝ) else 0) = 1; simp
      · intro l₂ _ hl₂
        change (if lPar j = lPar j ∧ l₂ = lPar j then (1 : ℝ) else 0) = 0; simp [hl₂]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · simp only [hl, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
      change (if l = lPar j ∧ l₂ = lPar j then (1 : ℝ) else 0) = 0; simp [hl]

/-- Explicit lower bound $-\sum_{j, l_1, l_2} |c^F_{j, l_1, l_2, n}|$ on `nodeStepCost P n`. -/
noncomputable def nodeStepCostLowerBound
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node) : ℝ :=
  -(∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, |P.capCost j l₁ l₂ n|)

/-- Under `HasNonnegVariableCosts`, `nodeStepCost P n loc` is bounded below by
`nodeStepCostLowerBound P n` whenever `loc.Y ∈ [0, 1]^{J × L × L}`, `loc.X ≥ 0`, and `loc.R ≥ 0`. -/
theorem nodeStepCostLowerBound_le
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCost : P.HasNonnegVariableCosts) (n : Node)
    {loc : NodeLocalDecision DemandLoc Facility Level}
    (hY : IsUnitIntervalVec loc.Y) (hX : ∀ i j, 0 ≤ loc.X i j) (hR : ∀ j, 0 ≤ loc.R j) :
    nodeStepCostLowerBound P n ≤ nodeStepCost P n loc := by
  obtain ⟨hReloc, hTrans, hOut⟩ := hCost
  rw [nodeStepCostLowerBound, nodeStepCost_def]
  have hCapGe :
      -(∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, |P.capCost j l₁ l₂ n|) ≤
        ∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, P.capCost j l₁ l₂ n * loc.Y (j, l₁, l₂) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun l₁ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun l₂ _ ↦ ?_
    obtain ⟨hy0, hy1⟩ := hY (j, l₁, l₂)
    by_cases hc : 0 ≤ P.capCost j l₁ l₂ n
    · linarith [mul_nonneg hc hy0, abs_nonneg (P.capCost j l₁ l₂ n)]
    · push Not at hc; nlinarith [abs_of_neg hc]
  have hRelGe : 0 ≤ ∑ a : Option Facility, ∑ b : Option Facility,
      @ite ℝ (P.relocPairs a b) (Classical.propDecidable _)
        (P.relocCost a b n * (loc.F a b : ℝ)) 0 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
      split_ifs; exacts [mul_nonneg (hReloc a b n) (Nat.cast_nonneg _), le_rfl]
  have hTrGe : 0 ≤ ∑ i : DemandLoc, ∑ j : Facility,
      @ite ℝ (P.servicePairs i j) (Classical.propDecidable _)
        (P.transCost i j n * loc.X i j) 0 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs; exacts [mul_nonneg (hTrans i j n) (hX i j), le_rfl]
  have hOutGe : 0 ≤ ∑ j : Facility, P.outsourceCost n * loc.R j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hOut n) (hR j)
  linarith

/-! ### 3. Bellman value functions and DP equivalence theorem (Section 4.1 & 4.2.1) -/

/-- Stage-bounded recursive Bellman value function accumulating `k` remaining child transitions
starting at scenario node `n` from parent state `yParent`. -/
noncomputable def dpNodeValSteps
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) :
    ℕ → Node → NodeState Facility Level → ℝ
  | 0, n, yParent =>
    sInf ((fun loc ↦ nodeStepCost P n loc) '' {loc | P.IsChildStepFeasible w n yParent loc})
  | k + 1, n, yParent =>
    sInf ((fun loc ↦ nodeStepCost P n loc +
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * dpNodeValSteps P w k ν loc.Y) ''
      {loc | P.IsChildStepFeasible w n yParent loc})

/-- Optimal Bellman value function $Q_n(Y_{a(n)})$ at scenario node `n` given parent state
`yParent` under revision schedule `w` (Section 4.1, eq. 19). -/
noncomputable def DSMMCPParams.dpNodeVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (yParent : NodeState Facility Level) : ℝ :=
  dpNodeValSteps P w (T - 1 - (P.tree.stage n).val) n yParent

/-- Expected cost-to-go $\phi_n(Y_n) = \sum_{\nu \in \mathcal{C}(n)} p_{n, \nu} Q_\nu(Y_n)$ at
scenario node `n` (Section 4.1, line 713). -/
noncomputable def DSMMCPParams.expectedCostToGo
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (y : NodeState Facility Level) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * P.dpNodeVal w ν y

theorem DSMMCPParams.expectedCostToGo_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (y : NodeState Facility Level) :
    P.expectedCostToGo w n y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * P.dpNodeVal w ν y := rfl

/-- Exact Bellman recursion (eq. 19) at every scenario node `n : Node` (both leaf and non-leaf). -/
theorem DSMMCPParams.dpNodeVal_eq
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (yParent : NodeState Facility Level) :
    P.dpNodeVal w n yParent =
      sInf ((fun loc ↦ nodeStepCost P n loc + P.expectedCostToGo w n loc.Y) ''
        {loc | P.IsChildStepFeasible w n yParent loc}) := by
  have hlt := (P.tree.stage n).isLt
  by_cases hleaf : (P.tree.stage n).val + 1 = T
  · have hrem : T - 1 - (P.tree.stage n).val = 0 := by omega
    rw [DSMMCPParams.dpNodeVal, hrem, dpNodeValSteps]
    congr 1; ext v
    simp only [Set.mem_image, DSMMCPParams.expectedCostToGo_def,
      P.tree.children_eq_empty_of_stage_succ_eq hleaf, Finset.sum_empty, add_zero]
  · obtain ⟨rem, hrem⟩ : ∃ rem, T - 1 - (P.tree.stage n).val = rem + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [DSMMCPParams.dpNodeVal, hrem, dpNodeValSteps]
    congr 1; ext v; simp only [Set.mem_image, DSMMCPParams.expectedCostToGo_def]
    refine exists_congr fun loc ↦ and_congr_right fun _ ↦ ?_
    have hSum : ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * dpNodeValSteps P w rem ν loc.Y =
        ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * P.dpNodeVal w ν loc.Y :=
      Finset.sum_congr rfl fun ν hν ↦ by
        have hst := P.tree.stage_of_mem_children hν
        have hremν : T - 1 - (P.tree.stage ν).val = rem := by omega
        rw [DSMMCPParams.dpNodeVal, hremν]
    rw [hSum]

/-- Optimal root-stage dynamic programming value $z^*$ (Section 4.1, eq. 18). -/
noncomputable def DSMMCPParams.dpRootVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) : ℝ :=
  sInf ((fun loc ↦ nodeStepCost P P.tree.root loc + P.expectedCostToGo w P.tree.root loc.Y) ''
    {loc | P.IsRootStepFeasible w loc})

theorem DSMMCPParams.dpRootVal_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) :
    P.dpRootVal w =
      sInf ((fun loc ↦ nodeStepCost P P.tree.root loc + P.expectedCostToGo w P.tree.root loc.Y) ''
        {loc | P.IsRootStepFeasible w loc}) := rfl

/-- Under `HasNonnegVariableCosts`, the child Bellman objective at `n` is bounded below. -/
theorem bddBelow_childBellmanObj
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCost : P.HasNonnegVariableCosts) (w : Fin T → ℝ) (n : Node)
    (yParent : NodeState Facility Level) :
    BddBelow ((fun loc ↦ nodeStepCost P n loc + P.expectedCostToGo w n loc.Y) ''
      {loc | P.IsChildStepFeasible w n yParent loc}) := by
  obtain ⟨B, hB⟩ := exists_lowerBound_isBinaryVec (P.expectedCostToGo w n)
  refine ⟨nodeStepCostLowerBound P n + B, ?_⟩
  rintro _ ⟨loc, hloc, rfl⟩
  exact add_le_add (nodeStepCostLowerBound_le P hCost n hloc.y_binary.isUnitIntervalVec
    hloc.x_nonneg hloc.r_nonneg) (hB loc.Y hloc.y_binary)

/-- Under `HasNonnegVariableCosts`, the root Bellman objective is bounded below. -/
theorem bddBelow_rootBellmanObj
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCost : P.HasNonnegVariableCosts) (w : Fin T → ℝ) :
    BddBelow ((fun loc ↦ nodeStepCost P P.tree.root loc + P.expectedCostToGo w P.tree.root loc.Y) ''
      {loc | P.IsRootStepFeasible w loc}) := by
  obtain ⟨B, hB⟩ := exists_lowerBound_isBinaryVec (P.expectedCostToGo w P.tree.root)
  refine ⟨nodeStepCostLowerBound P P.tree.root + B, ?_⟩
  rintro _ ⟨loc, hloc, rfl⟩
  exact add_le_add (nodeStepCostLowerBound_le P hCost P.tree.root hloc.y_binary.isUnitIntervalVec
    hloc.x_nonneg hloc.r_nonneg) (hB loc.Y hloc.y_binary)

private noncomputable def epsOptStageMap
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (locRoot : NodeLocalDecision DemandLoc Facility Level)
    (hRootValid : IsValidParentState P locRoot.Y)
    (locChild : Node → ∀ yPar : NodeState Facility Level, IsValidParentState P yPar →
      {loc : NodeLocalDecision DemandLoc Facility Level // IsValidParentState P loc.Y}) :
    ℕ → Node → {loc : NodeLocalDecision DemandLoc Facility Level // IsValidParentState P loc.Y}
  | 0, _ => ⟨locRoot, hRootValid⟩
  | s + 1, n =>
    let par := epsOptStageMap P locRoot hRootValid locChild s (P.tree.parent n)
    locChild n par.1.Y par.2

private theorem sum_children_condSubtreeSum_le
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ)
    (g : Node → ℝ) (m : Node) (y : NodeState Facility Level) {s : ℝ} (hs : 0 ≤ s)
    (hCh : ∀ ν ∈ P.tree.children m, P.tree.condSubtreeSum g ν ≤ P.dpNodeVal w ν y + s) :
    ∑ ν ∈ P.tree.children m, P.tree.transProb m ν * P.tree.condSubtreeSum g ν ≤
      P.expectedCostToGo w m y + s := by
  have h1 :
      ∑ ν ∈ P.tree.children m, P.tree.transProb m ν * P.tree.condSubtreeSum g ν ≤
        P.expectedCostToGo w m y + (∑ ν ∈ P.tree.children m, P.tree.transProb m ν) * s := by
    calc
      ∑ ν ∈ P.tree.children m, P.tree.transProb m ν * P.tree.condSubtreeSum g ν
        ≤ ∑ ν ∈ P.tree.children m, P.tree.transProb m ν * (P.dpNodeVal w ν y + s) :=
          Finset.sum_le_sum fun ν hν ↦
            mul_le_mul_of_nonneg_left (hCh ν hν) (P.tree.transProb_nonneg m ν)
      _ = P.expectedCostToGo w m y + (∑ ν ∈ P.tree.children m, P.tree.transProb m ν) * s := by
          simp [DSMMCPParams.expectedCostToGo_def, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  nlinarith [P.tree.sum_transProb_children_le_one m]

/-- Dynamic Programming Equivalence Theorem (Section 4.1, eqs. 18–19 vs. eqs. 1–17): under
`HasCompleteServiceCoverage`, `HasNonnegVariableCosts`, and `∀ t, 0 ≤ w t`, the nested Bellman
value `P.dpRootVal w` equals the global PAMSSP optimal value `P.zFixedSchedule w`. -/
theorem DSMMCPParams.dpRootVal_eq_zFixedSchedule
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage)
    (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) :
    P.dpRootVal w = P.zFixedSchedule w := by
  change P.dpRootVal w = sInf (P.expectedTotalCost '' P.scheduleFeasibleSet w)
  apply le_antisymm
  · refine le_csInf ((P.scheduleFeasibleSet_nonempty hCov hw).image _) ?_
    rintro _ ⟨dec, hFeas, rfl⟩
    obtain ⟨hRoot, hChild⟩ := (P.isScheduleFeasible_iff_nodewise w dec).mp hFeas
    let g : Node → ℝ := nodeCost P dec
    have hSub : ∀ rem : ℕ, ∀ n : Node, n ≠ P.tree.root → T - 1 - (P.tree.stage n).val = rem →
        P.dpNodeVal w n (decNodeState dec (P.tree.parent n)) ≤ P.tree.condSubtreeSum g n := by
      intro rem
      induction rem using Nat.strong_induction_on with
      | ind rem ih =>
        intro n hn hrem
        rw [P.dpNodeVal_eq, P.tree.condSubtreeSum_eq]
        refine (csInf_le (bddBelow_childBellmanObj P hCost w n _)
          ⟨extractNodeLocalDecision dec n, hChild n hn, rfl⟩).trans ?_
        dsimp only; rw [nodeStepCost_extractNodeLocalDecision]
        refine add_le_add le_rfl ?_
        rw [DSMMCPParams.expectedCostToGo_def]
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        obtain ⟨hνNe, hνPar⟩ := (P.tree.mem_children_iff n ν).mp hν
        have hst := P.tree.stage_of_mem_children hν
        have hlt := (P.tree.stage ν).isLt
        have hStep := ih (T - 1 - (P.tree.stage ν).val) (by omega) ν hνNe rfl
        rw [hνPar] at hStep
        exact mul_le_mul_of_nonneg_left hStep (P.tree.transProb_nonneg n ν)
    rw [DSMMCPParams.expectedTotalCost_def, ← P.tree.condSubtreeSum_root g,
      P.tree.condSubtreeSum_eq, P.dpRootVal_def]
    refine (csInf_le (bddBelow_rootBellmanObj P hCost w)
      ⟨extractNodeLocalDecision dec P.tree.root, hRoot, rfl⟩).trans ?_
    dsimp only; rw [nodeStepCost_extractNodeLocalDecision]
    refine add_le_add le_rfl ?_
    rw [DSMMCPParams.expectedCostToGo_def]
    refine Finset.sum_le_sum fun ν hν ↦ ?_
    obtain ⟨hνNe, hνPar⟩ := (P.tree.mem_children_iff P.tree.root ν).mp hν
    have hStep := hSub (T - 1 - (P.tree.stage ν).val) ν hνNe rfl
    rw [hνPar] at hStep
    exact mul_le_mul_of_nonneg_left hStep (P.tree.transProb_nonneg P.tree.root ν)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hTPos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
    let ε : ℝ := δ / (T : ℝ)
    have hε : 0 < ε := div_pos hδ hTPos
    obtain ⟨_, ⟨locRoot, hRootFeas, rfl⟩, hRootLt⟩ :=
      exists_lt_of_csInf_lt ((P.rootStepFeasible_nonempty hCov (hw 0)).image _)
        (lt_add_of_pos_right (P.dpRootVal w) hε)
    have hChildEx :
        ∀ (n : Node) (yPar : NodeState Facility Level), IsValidParentState P yPar →
          ∃ loc, P.IsChildStepFeasible w n yPar loc ∧
            nodeStepCost P n loc + P.expectedCostToGo w n loc.Y < P.dpNodeVal w n yPar + ε := by
      intro n yPar hyPar
      obtain ⟨_, ⟨loc, hloc, rfl⟩, hv⟩ := exists_lt_of_csInf_lt
        ((P.childStepFeasible_nonempty hCov (hw (P.tree.stage n)) hyPar).image _)
        (by rw [← P.dpNodeVal_eq]; exact lt_add_of_pos_right _ hε)
      exact ⟨loc, hloc, hv⟩
    let locChild : Node → ∀ yPar : NodeState Facility Level, IsValidParentState P yPar →
        {loc : NodeLocalDecision DemandLoc Facility Level // IsValidParentState P loc.Y} :=
      fun n yPar hyPar ↦
        ⟨(hChildEx n yPar hyPar).choose, (hChildEx n yPar hyPar).choose_spec.1.isValidParentState⟩
    let stagePick (n : Node) :=
      epsOptStageMap P locRoot hRootFeas.isValidParentState locChild (P.tree.stage n).val n
    let locs (n : Node) := (stagePick n).1
    let dec := assembleDecision locs
    have hLocRoot : locs P.tree.root = locRoot := by
      dsimp only [locs, stagePick]; rw [P.tree.stage_root, Fin.val_zero]; rfl
    have hLocChild : ∀ n : Node, n ≠ P.tree.root →
        P.IsChildStepFeasible w n (locs (P.tree.parent n)).Y (locs n) ∧
          nodeStepCost P n (locs n) + P.expectedCostToGo w n (locs n).Y ≤
            P.dpNodeVal w n (locs (P.tree.parent n)).Y + ε := by
      intro n hn
      have hEq : locs n =
          (locChild n (locs (P.tree.parent n)).Y (stagePick (P.tree.parent n)).2).1 := by
        dsimp only [locs, stagePick]; rw [← P.tree.stage_parent n hn]; rfl
      have hSpec :=
        (hChildEx n (locs (P.tree.parent n)).Y (stagePick (P.tree.parent n)).2).choose_spec
      rw [hEq]; exact ⟨hSpec.1, hSpec.2.le⟩
    have hDecFeas : P.IsScheduleFeasible w dec :=
      (P.isScheduleFeasible_iff_nodewise w dec).mpr
        ⟨by simpa [dec, hLocRoot] using hRootFeas,
          fun n hn ↦ by simpa [dec] using (hLocChild n hn).1⟩
    have hSubBound : ∀ rem : ℕ, ∀ n : Node, n ≠ P.tree.root → T - 1 - (P.tree.stage n).val = rem →
        P.tree.condSubtreeSum (nodeCost P dec) n ≤
          P.dpNodeVal w n (locs (P.tree.parent n)).Y + ((rem + 1 : ℕ) : ℝ) * ε := by
      intro rem
      induction rem with
      | zero =>
        intro n hn hrem
        have hlt := (P.tree.stage n).isLt
        have hleaf : (P.tree.stage n).val + 1 = T := by omega
        rw [P.tree.condSubtreeSum_eq, P.tree.children_eq_empty_of_stage_succ_eq hleaf,
          Finset.sum_empty, add_zero]
        simpa [dec, DSMMCPParams.expectedCostToGo_def,
          P.tree.children_eq_empty_of_stage_succ_eq hleaf] using (hLocChild n hn).2
      | succ rem ih =>
        intro n hn hrem
        rw [P.tree.condSubtreeSum_eq]
        have hCh := sum_children_condSubtreeSum_le P w (nodeCost P dec) n (locs n).Y
          (mul_nonneg (Nat.cast_nonneg _) hε.le) fun ν hν ↦ by
            obtain ⟨hνNe, hνPar⟩ := (P.tree.mem_children_iff n ν).mp hν
            have hst := P.tree.stage_of_mem_children hν
            have hIH := ih ν hνNe (by omega)
            rwa [hνPar] at hIH
        have hStep := (hLocChild n hn).2
        have hNodeCost : nodeCost P dec n = nodeStepCost P n (locs n) := rfl
        have hCast : ((rem + 1 + 1 : ℕ) : ℝ) * ε = ε + ((rem + 1 : ℕ) : ℝ) * ε := by
          push_cast; ring
        linarith
    have hRootTot : P.expectedTotalCost dec ≤ P.dpRootVal w + δ := by
      rw [DSMMCPParams.expectedTotalCost_def, ← P.tree.condSubtreeSum_root,
        P.tree.condSubtreeSum_eq]
      have hCh := sum_children_condSubtreeSum_le P w (nodeCost P dec) P.tree.root
        (locs P.tree.root).Y (mul_nonneg (Nat.cast_nonneg (n := T - 1)) hε.le) fun ν hν ↦ by
          obtain ⟨hνNe, hνPar⟩ := (P.tree.mem_children_iff P.tree.root ν).mp hν
          have hst := P.tree.stage_of_mem_children hν
          have hlt := P.tree.stage_lt_of_mem_children hν
          rw [P.tree.stage_root, Fin.val_zero] at hst hlt
          have hIH := hSubBound (T - 2) ν hνNe (by omega)
          have hEqRem : T - 2 + 1 = T - 1 := by omega
          rwa [hνPar, hEqRem] at hIH
      have hRootStep :
          nodeCost P dec P.tree.root + P.expectedCostToGo w P.tree.root (locs P.tree.root).Y ≤
            P.dpRootVal w + ε := by simpa [dec, hLocRoot] using hRootLt.le
      have hCast : (1 : ℝ) + ((T - 1 : ℕ) : ℝ) = (T : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le (NeZero.one_le : 1 ≤ T)
      have hSumEps : ε + ((T - 1 : ℕ) : ℝ) * ε = δ := by
        calc
          ε + ((T - 1 : ℕ) : ℝ) * ε = ((1 : ℝ) + ((T - 1 : ℕ) : ℝ)) * ε := by ring
          _ = (T : ℝ) * (δ / (T : ℝ)) := by rw [hCast]
          _ = δ := mul_div_cancel₀ δ hTPos.ne'
      linarith
    have hBddGlobal : BddBelow (P.expectedTotalCost '' P.scheduleFeasibleSet w) :=
      P.bddBelow_expectedTotalCost_of_nonnegVariableCosts hCost (P.scheduleFeasibleSet w)
        fun _ hd ↦ ⟨hd.y_binary, hd.x_nonneg, hd.r_nonneg⟩
    exact (csInf_le hBddGlobal ⟨dec, hDecFeas, rfl⟩).trans hRootTot

/-- Stage-preserving parameter-and-transition isomorphism from the subtree rooted at `n₁` onto the
subtree rooted at `n₂`, formalizing the stage-wise independence symmetry of Section 4.2.1. -/
structure DSMMCPParams.SubtreeIsomorphism
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n₁ n₂ : Node) where
  /-- Forward node bijection mapping the subtree at `n₁` to the subtree at `n₂`. -/
  toFun : Node → Node
  /-- Inverse node bijection mapping the subtree at `n₂` back to the subtree at `n₁`. -/
  invFun : Node → Node
  map_root : toFun n₁ = n₂
  stage_eq : ∀ m ∈ P.tree.subtreeNodes n₁, P.tree.stage (toFun m) = P.tree.stage m
  children_to : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ ν ∈ P.tree.children m,
    toFun ν ∈ P.tree.children (toFun m)
  children_inv : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ ν' ∈ P.tree.children (toFun m),
    invFun ν' ∈ P.tree.children m
  left_inv : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ ν ∈ P.tree.children m, invFun (toFun ν) = ν
  right_inv : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ ν' ∈ P.tree.children (toFun m),
    toFun (invFun ν') = ν'
  transProb_eq : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ ν ∈ P.tree.children m,
    P.tree.transProb (toFun m) (toFun ν) = P.tree.transProb m ν
  demand_eq : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ i, P.demand i (toFun m) = P.demand i m
  throughput_eq : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ j, P.throughput j (toFun m) = P.throughput j m
  capCost_eq : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ j l₁ l₂,
    P.capCost j l₁ l₂ (toFun m) = P.capCost j l₁ l₂ m
  relocCost_eq : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ a b,
    P.relocCost a b (toFun m) = P.relocCost a b m
  transCost_eq : ∀ m ∈ P.tree.subtreeNodes n₁, ∀ i j,
    P.transCost i j (toFun m) = P.transCost i j m
  outsourceCost_eq : ∀ m ∈ P.tree.subtreeNodes n₁, P.outsourceCost (toFun m) = P.outsourceCost m

/-- Reflexive subtree isomorphism at any node `n`. -/
def DSMMCPParams.SubtreeIsomorphism.refl
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node) :
    P.SubtreeIsomorphism n n :=
  ⟨id, id, rfl, fun _ _ ↦ rfl, fun _ _ _ h ↦ h, fun _ _ _ h ↦ h, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Stage-wise independence of Bellman value functions (Section 4.2.1, line 737): if `n₁` and `n₂`
admit a stage-preserving subtree parameter isomorphism, then `P.dpNodeVal w n₁ = P.dpNodeVal w n₂`.
-/
theorem DSMMCPParams.dpNodeVal_eq_of_stagewiseIndependent
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) {n₁ n₂ : Node}
    (iso : P.SubtreeIsomorphism n₁ n₂) :
    P.dpNodeVal w n₁ = P.dpNodeVal w n₂ := by
  suffices ∀ rem : ℕ, ∀ m ∈ P.tree.subtreeNodes n₁,
      T - 1 - (P.tree.stage m).val = rem → P.dpNodeVal w (iso.toFun m) = P.dpNodeVal w m by
    have hEq := this (T - 1 - (P.tree.stage n₁).val) n₁ (by simp) rfl
    rw [iso.map_root] at hEq; exact hEq.symm
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro m hm hrem; ext yPar
    rw [P.dpNodeVal_eq, P.dpNodeVal_eq]; congr 1; ext v; simp only [Set.mem_image]
    refine exists_congr fun loc ↦ and_congr ?_ ?_
    · constructor <;> intro h <;> exact
        { h with
          demand_sat := fun i ↦ by simpa [iso.demand_eq m hm i] using h.demand_sat i
          cap_outsource := fun j ↦ by simpa [iso.throughput_eq m hm j] using h.cap_outsource j
          revision_bound := fun j l₁ l₂ hne ↦ by
            simpa [iso.stage_eq m hm] using h.revision_bound j l₁ l₂ hne }
    · have hStepEq : nodeStepCost P (iso.toFun m) loc = nodeStepCost P m loc := by
        simp only [nodeStepCost_def, iso.capCost_eq m hm, iso.relocCost_eq m hm,
          iso.transCost_eq m hm, iso.outsourceCost_eq m hm]
      have hGoEq :
          P.expectedCostToGo w (iso.toFun m) loc.Y = P.expectedCostToGo w m loc.Y := by
        rw [DSMMCPParams.expectedCostToGo_def, DSMMCPParams.expectedCostToGo_def]
        symm
        refine Finset.sum_nbij iso.toFun (fun ν hν ↦ iso.children_to m hm ν hν)
          (fun ν₁ h₁ ν₂ h₂ hEq ↦ by rw [← iso.left_inv m hm ν₁ h₁, hEq, iso.left_inv m hm ν₂ h₂])
          (fun ν' hν' ↦ ⟨iso.invFun ν', iso.children_inv m hm ν' hν', iso.right_inv m hm ν' hν'⟩)
          fun ν hν ↦ ?_
        have hνMem : ν ∈ P.tree.subtreeNodes n₁ := by
          rw [ScenarioTree.mem_subtreeNodes_iff] at hm ⊢
          exact P.tree.isDescendant_trans hm (P.tree.isDescendant_of_mem_children hν)
        have hst := P.tree.stage_of_mem_children hν
        have hlt := (P.tree.stage ν).isLt
        rw [iso.transProb_eq m hm ν hν, ih (T - 1 - (P.tree.stage ν).val) (by omega) ν hνMem rfl]
      rw [hStepEq, hGoEq]

/-- Stage-wise independence of expected cost-to-go functions $\phi_{n_1} = \phi_{n_2}$ across nodes
whose immediate realizations may differ: if `n₁` and `n₂` admit a transition-probability-preserving
bijection between `P.tree.children n₁` and `P.tree.children n₂` pairing each child `ν` with a
`SubtreeIsomorphism`-equivalent child `(e ν).1`, then
`P.expectedCostToGo w n₁ = P.expectedCostToGo w n₂`. -/
theorem DSMMCPParams.expectedCostToGo_eq_of_stagewiseIndependent
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) {n₁ n₂ : Node}
    (e : {ν // ν ∈ P.tree.children n₁} ≃ {ν' // ν' ∈ P.tree.children n₂})
    (hProb : ∀ ν : {ν // ν ∈ P.tree.children n₁},
      P.tree.transProb n₂ (e ν).1 = P.tree.transProb n₁ ν.1)
    (hIso : ∀ ν : {ν // ν ∈ P.tree.children n₁}, P.SubtreeIsomorphism ν.1 (e ν).1) :
    P.expectedCostToGo w n₁ = P.expectedCostToGo w n₂ := by
  ext y
  rw [DSMMCPParams.expectedCostToGo_def, DSMMCPParams.expectedCostToGo_def,
    ← Finset.sum_coe_sort (P.tree.children n₁), ← Finset.sum_coe_sort (P.tree.children n₂)]
  refine Fintype.sum_equiv e _ _ fun ν ↦ ?_
  rw [hProb ν, P.dpNodeVal_eq_of_stagewiseIndependent w (hIso ν)]

end NodeDecomposition

end

end Papers.arxiv_2601_11107
