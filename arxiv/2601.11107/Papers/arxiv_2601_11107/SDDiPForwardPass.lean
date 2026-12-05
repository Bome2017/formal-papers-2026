module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Walid Klibi, Benoit Montreuil,
"Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks",
arXiv:2601.11107 (v1), https://arxiv.org/abs/2601.11107. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_11107.DynamicProgramming
public import Papers.arxiv_2601_11107.ScenarioGeneration
public import PaperLib.Optimization.Benders.MagnantiWong
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SDDiP Forward Pass, Copy-Variable Subproblems, and Statistical Upper Bound

This module formalizes the Stochastic Dual Dynamic integer Programming (SDDiP) forward-pass
subproblems, polyhedral cutting-plane lower surrogates, lower-bound validity, scenario trajectory
cost evaluation, and Monte Carlo statistical upper bound under standard Lean axioms for *Modular
and Mobile Capacity Planning for Hyperconnected Supply Chain Networks* (`arXiv:2601.11107v1`).

## Main declarations

- **Cutting-plane surrogate and copy-variable forward subproblems**:
  - `Papers.arxiv_2601_11107.cuttingPlaneSurrogate`, `le_cuttingPlaneSurrogate`,
    `cut_le_cuttingPlaneSurrogate`, `cuttingPlaneSurrogate_mono_cuts`, and
    `cuttingPlaneSurrogate_le_of_valid`: polyhedral cutting-plane lower-approximation surrogate
    $\underline{\phi}^k_t(Y_t)$.
  - `Papers.arxiv_2601_11107.DSMMCPParams.copyChildFeasibleSet`,
    `DSMMCPParams.forwardChildSubproblemVal`, `DSMMCPParams.forwardChildSubproblemVal_eq_dpNodeVal`,
    `DSMMCPParams.forwardRootSubproblemVal`, `DSMMCPParams.sddipLowerBound_le_dpRootVal`, and
    `DSMMCPParams.sddipLowerBound_le_zFixedSchedule`: continuous copy-variable forward subproblems
    built on `Optimization.copySubproblemVal` and validity of the SDDiP lower bound $LB^k \le z^*$.
- **Stage-wise independence on uniform-branching scenario trees**:
  - `Papers.arxiv_2601_11107.swapHistoryPrefix`,
    `DSMMCPParams.IsStagewiseIndependentUniform`,
    `DSMMCPParams.subtreeIsomorphism_of_sameStageShock`,
    `DSMMCPParams.expectedCostToGo_eq_of_sameStage`, `fourStageIndepParams`, and
    `exists_nonleaf_subtreeIsomorphism_fourStageIndep`: ancestor-prefix swapping on
    `uniformBranchingTree T b`, subtree isomorphism across distinct histories sharing a stage shock,
    stage-shared expected cost-to-go $\phi_{n_1} = \phi_{n_2} \equiv \phi_t$ across distinct
    stage-$t$ realizations, and a 4-stage internal-node non-leaf witness.
- **Scenario trajectory evaluation and Monte Carlo statistical upper bound**:
  - `Papers.arxiv_2601_11107.trueTrajectoryCost`, `paperModifiedTrajectoryCost`,
    `trueTrajectoryCost_eq_sum_immediate`, `paperModifiedTrajectoryCost_eq`,
    `twoStageCounterexampleParams`, and `twoStageCounterexample_trajectory_cost`.
  - `Papers.arxiv_2601_11107.sampleMean`, `sampleVariance`, `statisticalUpperBound`,
    `sampleMean_le_statisticalUpperBound`, and `statisticalUpperBound_const`.

## Source correspondence

- **Section 4.2.1 (, –, pp. 16–17) & Appendix B
  (`Algorithm 1`, lines 1357–1364 & 1392–1393)**: `cuttingPlaneSurrogate`,
  `DSMMCPParams.copyChildFeasibleSet`, `DSMMCPParams.forwardChildSubproblemVal`,
  `DSMMCPParams.forwardRootSubproblemVal`, `DSMMCPParams.sddipLowerBound_le_dpRootVal`,
  `DSMMCPParams.sddipLowerBound_le_zFixedSchedule`, `DSMMCPParams.IsStagewiseIndependentUniform`,
  `DSMMCPParams.subtreeIsomorphism_of_sameStageShock`,
  `DSMMCPParams.expectedCostToGo_eq_of_sameStage`, `trueTrajectoryCost`,
  `paperModifiedTrajectoryCost`, `sampleMean`, `sampleVariance`, and `statisticalUpperBound`.

## Formalization Notes

- **Section 4.2.1 (p. 17, line 842) and Appendix B, Algorithm 1 (line 1361) of
  `arXiv:2601.11107v1`**: The forward-pass scenario objective is written as
  $z^k_m = \sum_{t \in \boldsymbol{T}} (z^k_{t m} + \hat{\theta}^k_{t m})$, where $z^k_{t m}$ is
  the optimal objective value of the forward subproblem (eq. 20), which already includes the
  cost-to-go surrogate value $\hat{\theta}^k_{t m} = \underline{\phi}^k_t(\hat{Y}^k_{t m})$. Adding
  $\hat{\theta}^k_{t m}$ rather than subtracting it counts each stage surrogate twice
  (`paperModifiedTrajectoryCost_eq`). Theorem `twoStageCounterexample_trajectory_cost` provides a
  concrete 2-stage DSMMCP instance on `deterministicChain 2` with exact surrogates where the unique
  optimal forward trajectory satisfies
  `trueTrajectoryCost zStage thetaHat = P.zFixedSchedule (msspSchedule 2)` while
  `paperModifiedTrajectoryCost zStage thetaHat > P.zFixedSchedule (msspSchedule 2)`.
-/

namespace Papers.arxiv_2601_11107

open Optimization
open scoped Matrix

@[expose] public section

/-! ### 1. Cutting-plane lower-approximation surrogate (eq. 22.5) -/

section CuttingPlaneSurrogate

variable {Facility Level : Type*} [Fintype Facility] [Fintype Level]

/-- Polyhedral cutting-plane lower-approximation surrogate $\underline{\phi}(y) = \min \{\theta :
L \le \theta,\ \forall (\alpha, \beta) \in \text{cuts},\ \alpha + \beta^\top y \le \theta\}$
(Section 4.2.1, eq. 22.5). -/
noncomputable def cuttingPlaneSurrogate
    (L : ℝ) (cuts : Finset (ℝ × NodeState Facility Level))
    (y : NodeState Facility Level) : ℝ :=
  sInf {θ : ℝ | L ≤ θ ∧ ∀ c ∈ cuts, c.1 + c.2 ⬝ᵥ y ≤ θ}

theorem cuttingPlaneSurrogate_def
    (L : ℝ) (cuts : Finset (ℝ × NodeState Facility Level))
    (y : NodeState Facility Level) :
    cuttingPlaneSurrogate L cuts y =
      sInf {θ : ℝ | L ≤ θ ∧ ∀ c ∈ cuts, c.1 + c.2 ⬝ᵥ y ≤ θ} := rfl

private theorem epigraph_cuttingPlane_nonempty
    (L : ℝ) (cuts : Finset (ℝ × NodeState Facility Level))
    (y : NodeState Facility Level) :
    {θ : ℝ | L ≤ θ ∧ ∀ c ∈ cuts, c.1 + c.2 ⬝ᵥ y ≤ θ}.Nonempty := by
  refine ⟨L + ∑ c ∈ cuts, max (0 : ℝ) (c.1 + c.2 ⬝ᵥ y - L), ?_, fun c hc ↦ ?_⟩
  · have hSum : 0 ≤ ∑ c ∈ cuts, max (0 : ℝ) (c.1 + c.2 ⬝ᵥ y - L) :=
      Finset.sum_nonneg fun c _ ↦ le_max_left (0 : ℝ) (c.1 + c.2 ⬝ᵥ y - L)
    linarith
  · have hSingle := Finset.single_le_sum (fun (c' : ℝ × NodeState Facility Level) _ ↦
      le_max_left (0 : ℝ) (c'.1 + c'.2 ⬝ᵥ y - L)) hc
    linarith [le_max_right (0 : ℝ) (c.1 + c.2 ⬝ᵥ y - L)]

private theorem epigraph_cuttingPlane_bddBelow
    (L : ℝ) (cuts : Finset (ℝ × NodeState Facility Level))
    (y : NodeState Facility Level) :
    BddBelow {θ : ℝ | L ≤ θ ∧ ∀ c ∈ cuts, c.1 + c.2 ⬝ᵥ y ≤ θ} :=
  ⟨L, fun _ hθ ↦ hθ.1⟩

/-- The lower floor `L` bounds `cuttingPlaneSurrogate L cuts y` from below. -/
theorem le_cuttingPlaneSurrogate
    (L : ℝ) (cuts : Finset (ℝ × NodeState Facility Level))
    (y : NodeState Facility Level) :
    L ≤ cuttingPlaneSurrogate L cuts y :=
  le_csInf (epigraph_cuttingPlane_nonempty L cuts y) fun _ hθ ↦ hθ.1

/-- Every affine cut `c ∈ cuts` underestimates `cuttingPlaneSurrogate L cuts y`. -/
theorem cut_le_cuttingPlaneSurrogate
    {L : ℝ} {cuts : Finset (ℝ × NodeState Facility Level)}
    {c : ℝ × NodeState Facility Level} (hc : c ∈ cuts) (y : NodeState Facility Level) :
    c.1 + c.2 ⬝ᵥ y ≤ cuttingPlaneSurrogate L cuts y :=
  le_csInf (epigraph_cuttingPlane_nonempty L cuts y) fun _ hθ ↦ hθ.2 c hc

/-- With no cuts, `cuttingPlaneSurrogate L ∅ y` equals `L`. -/
@[simp, grind =]
theorem cuttingPlaneSurrogate_empty (L : ℝ) (y : NodeState Facility Level) :
    cuttingPlaneSurrogate L ∅ y = L :=
  le_antisymm (csInf_le (epigraph_cuttingPlane_bddBelow L ∅ y) ⟨le_rfl, by simp⟩)
    (le_cuttingPlaneSurrogate L ∅ y)

/-- Adding cuts to `cuts` monotonically tightens `cuttingPlaneSurrogate`. -/
theorem cuttingPlaneSurrogate_mono_cuts
    (L : ℝ) {cuts₁ cuts₂ : Finset (ℝ × NodeState Facility Level)}
    (hSub : cuts₁ ⊆ cuts₂) (y : NodeState Facility Level) :
    cuttingPlaneSurrogate L cuts₁ y ≤ cuttingPlaneSurrogate L cuts₂ y :=
  csInf_le_csInf (epigraph_cuttingPlane_bddBelow L cuts₁ y)
    (epigraph_cuttingPlane_nonempty L cuts₂ y) fun _ hθ ↦ ⟨hθ.1, fun c hc ↦ hθ.2 c (hSub hc)⟩

/-- Whenever `L` and every cut in `cuts` underestimate a target function `phi` at `y`,
`cuttingPlaneSurrogate L cuts y ≤ phi y`. -/
theorem cuttingPlaneSurrogate_le_of_valid
    {L : ℝ} {cuts : Finset (ℝ × NodeState Facility Level)}
    {phi : NodeState Facility Level → ℝ} {y : NodeState Facility Level}
    (hL : L ≤ phi y) (hCuts : ∀ c ∈ cuts, c.1 + c.2 ⬝ᵥ y ≤ phi y) :
    cuttingPlaneSurrogate L cuts y ≤ phi y :=
  csInf_le (epigraph_cuttingPlane_bddBelow L cuts y) ⟨hL, hCuts⟩

end CuttingPlaneSurrogate

/-! ### 2. Copy-variable forward subproblems and lower-bound theorem (eqs. 20–22) -/

section CopyForwardPass

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Joint feasible set of `(loc, yP)` for the SDDiP copy-variable child subproblem at node `n`
(Section 4.2.1, eqs. 5.5, 8.5, and 22), relaxing the auxiliary parent copy `yP` to `[0, 1]^ι`
while requiring `(loc.S j : ℝ) = modulesFromState P yP j + netLocalRelocInflow P loc j`. -/
def DSMMCPParams.copyChildFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node) :
    Set (NodeLocalDecision DemandLoc Facility Level × NodeState Facility Level) :=
  {p | IsUnitIntervalVec p.2 ∧ P.IsChildStepFeasible w n p.2 p.1}

@[simp, grind =]
theorem DSMMCPParams.mem_copyChildFeasibleSet_iff
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    {p : NodeLocalDecision DemandLoc Facility Level × NodeState Facility Level} :
    p ∈ P.copyChildFeasibleSet w n ↔
      IsUnitIntervalVec p.2 ∧ P.IsChildStepFeasible w n p.2 p.1 := Iff.rfl

/-- SDDiP forward child subproblem optimal value $\underline{Q}_n(\hat{Y}, \underline{\phi})$
defined via `Optimization.copySubproblemVal` (Section 4.2.1, eqs. 20–21). -/
noncomputable def DSMMCPParams.forwardChildSubproblemVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (phi : NodeState Facility Level → ℝ) (yHat : NodeState Facility Level) : ℝ :=
  copySubproblemVal (P.copyChildFeasibleSet w n)
    (fun loc ↦ nodeStepCost P n loc + phi loc.Y) yHat

theorem DSMMCPParams.forwardChildSubproblemVal_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (phi : NodeState Facility Level → ℝ) (yHat : NodeState Facility Level) :
    P.forwardChildSubproblemVal w n phi yHat =
      copySubproblemVal (P.copyChildFeasibleSet w n)
        (fun loc ↦ nodeStepCost P n loc + phi loc.Y) yHat := rfl

/-- Fiber equivalence: for any `yHat ∈ [0, 1]^ι`, `(loc, yHat)` lies in `P.copyChildFeasibleSet w n`
if and only if `P.IsChildStepFeasible w n yHat loc`. -/
theorem DSMMCPParams.copyChildFeasibleSet_fiber_iff
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    {yHat : NodeState Facility Level} (hy : IsUnitIntervalVec yHat)
    (loc : NodeLocalDecision DemandLoc Facility Level) :
    (loc, yHat) ∈ P.copyChildFeasibleSet w n ↔ P.IsChildStepFeasible w n yHat loc :=
  ⟨And.right, fun h ↦ ⟨hy, h⟩⟩

/-- When `phi = P.expectedCostToGo w n` and `yHat ∈ [0, 1]^ι`, the copy-variable forward subproblem
recovers the exact Bellman value `P.dpNodeVal w n yHat`. -/
theorem DSMMCPParams.forwardChildSubproblemVal_eq_dpNodeVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    {yHat : NodeState Facility Level} (hy : IsUnitIntervalVec yHat) :
    P.forwardChildSubproblemVal w n (P.expectedCostToGo w n) yHat = P.dpNodeVal w n yHat := by
  rw [DSMMCPParams.forwardChildSubproblemVal_def, copySubproblemVal_apply, P.dpNodeVal_eq]
  congr 2; ext loc; exact P.copyChildFeasibleSet_fiber_iff w n hy loc

/-- Root-stage SDDiP forward subproblem optimal value $\underline{Q}_1(v, \underline{\phi}_1)$
under cost-to-go surrogate `phiRoot` (Section 4.2.2, line 854 & Algorithm 1 line 1392). -/
noncomputable def DSMMCPParams.forwardRootSubproblemVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ)
    (phiRoot : NodeState Facility Level → ℝ) : ℝ :=
  sInf ((fun loc ↦ nodeStepCost P P.tree.root loc + phiRoot loc.Y) ''
    {loc | P.IsRootStepFeasible w loc})

theorem DSMMCPParams.forwardRootSubproblemVal_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ)
    (phiRoot : NodeState Facility Level → ℝ) :
    P.forwardRootSubproblemVal w phiRoot =
      sInf ((fun loc ↦ nodeStepCost P P.tree.root loc + phiRoot loc.Y) ''
        {loc | P.IsRootStepFeasible w loc}) := rfl

@[simp, grind =]
theorem DSMMCPParams.forwardRootSubproblemVal_expectedCostToGo
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) :
    P.forwardRootSubproblemVal w (P.expectedCostToGo w P.tree.root) = P.dpRootVal w := rfl

/-- SDDiP Lower Bound Theorem: whenever `phiRoot` under-approximates `P.expectedCostToGo w
P.tree.root` on valid root states, `P.forwardRootSubproblemVal w phiRoot ≤ P.dpRootVal w`. -/
theorem DSMMCPParams.sddipLowerBound_le_dpRootVal
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage)
    (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw0 : 0 ≤ w 0)
    {phiRoot : NodeState Facility Level → ℝ}
    (hUnder : ∀ y, IsValidParentState P y → phiRoot y ≤ P.expectedCostToGo w P.tree.root y) :
    P.forwardRootSubproblemVal w phiRoot ≤ P.dpRootVal w := by
  rw [DSMMCPParams.forwardRootSubproblemVal_def, DSMMCPParams.dpRootVal_def]
  obtain ⟨B, hB⟩ := exists_lowerBound_isBinaryVec phiRoot
  have hBdd : BddBelow ((fun loc ↦ nodeStepCost P P.tree.root loc + phiRoot loc.Y) ''
      {loc | P.IsRootStepFeasible w loc}) :=
    ⟨nodeStepCostLowerBound P P.tree.root + B, by
      rintro _ ⟨loc, hloc, rfl⟩
      exact add_le_add (nodeStepCostLowerBound_le P hCost P.tree.root
        hloc.y_binary.isUnitIntervalVec hloc.x_nonneg hloc.r_nonneg) (hB loc.Y hloc.y_binary)⟩
  refine le_csInf ((P.rootStepFeasible_nonempty hCov hw0).image _) ?_
  rintro _ ⟨loc, hloc, rfl⟩
  exact (csInf_le hBdd ⟨loc, hloc, rfl⟩).trans
    (add_le_add le_rfl (hUnder loc.Y hloc.isValidParentState))

/-- SDDiP lower bound relative to `zFixedSchedule`: under `∀ t, 0 ≤ w t`, any valid root surrogate
yields `P.forwardRootSubproblemVal w phiRoot ≤ P.zFixedSchedule w`. -/
theorem DSMMCPParams.sddipLowerBound_le_zFixedSchedule
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage)
    (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t)
    {phiRoot : NodeState Facility Level → ℝ}
    (hUnder : ∀ y, IsValidParentState P y → phiRoot y ≤ P.expectedCostToGo w P.tree.root y) :
    P.forwardRootSubproblemVal w phiRoot ≤ P.zFixedSchedule w := by
  rw [← P.dpRootVal_eq_zFixedSchedule hCov hCost hw]
  exact P.sddipLowerBound_le_dpRootVal hCov hCost (hw 0) hUnder

end CopyForwardPass

/-! ### 3. Forward trajectory evaluation, sign erratum counterexample, and statistical UB -/

section TrajectoryAndStatisticalUB

/-- Exact SDDiP forward-pass scenario trajectory cost $\sum_t (z_t - \hat{\theta}_t)$, subtracting
the stage cost-to-go surrogate $\hat{\theta}_t$ already included inside $z_t$. -/
def trueTrajectoryCost {T : ℕ} (zStage thetaHat : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, (zStage t - thetaHat t)

/-- Modified scenario trajectory expression $\sum_t (z_t + \hat{\theta}_t)$ as printed in
Section 4.2.1 (line 842) and Algorithm 1 (line 1361) of `arXiv:2601.11107v1`. -/
def paperModifiedTrajectoryCost {T : ℕ} (zStage thetaHat : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, (zStage t + thetaHat t)

/-- When each forward subproblem objective decomposes as `zStage t = immCost t + thetaHat t`,
`trueTrajectoryCost` recovers the exact sum of immediate stage costs `∑ t, immCost t`. -/
theorem trueTrajectoryCost_eq_sum_immediate {T : ℕ}
    {zStage immCost thetaHat : Fin T → ℝ}
    (hz : ∀ t : Fin T, zStage t = immCost t + thetaHat t) :
    trueTrajectoryCost zStage thetaHat = ∑ t : Fin T, immCost t := by
  simp [trueTrajectoryCost, hz]

/-- When `zStage t = immCost t + thetaHat t`, `paperModifiedTrajectoryCost` adds twice the sum of
cost-to-go surrogates `2 * ∑ t, thetaHat t`. -/
theorem paperModifiedTrajectoryCost_eq {T : ℕ}
    {zStage immCost thetaHat : Fin T → ℝ}
    (hz : ∀ t : Fin T, zStage t = immCost t + thetaHat t) :
    paperModifiedTrajectoryCost zStage thetaHat =
      (∑ t : Fin T, immCost t) + 2 * ∑ t : Fin T, thetaHat t := by
  calc
    paperModifiedTrajectoryCost zStage thetaHat
      = ∑ t : Fin T, (immCost t + 2 * thetaHat t) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [hz t]; ring
    _ = (∑ t : Fin T, immCost t) + 2 * ∑ t : Fin T, thetaHat t := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Concrete 2-stage DSMMCP instance on `deterministicChain 2` with `DemandLoc = Unit`,
`Facility = Unit`, `Level = Fin 2` (`0` = closed, `1` = 1 module), depot rental/return, zero
stage-1 demand, unit stage-2 demand, and strictly positive capacity/operational costs. -/
def twoStageCounterexampleParams : DSMMCPParams 2 (Fin 2) Unit Unit (Fin 2) where
  tree := deterministicChain 2
  servicePairs _ _ := True
  relocPairs a b := (a = none ∧ b = some ()) ∨ (a = some () ∧ b = none)
  modulesAtLevel _ l := l.val
  initLevel _ := 0
  demand _ n := if n = 0 then 0 else 1
  throughput _ _ := 1
  capCost _ _ l₂ _ := if l₂ = 1 then 10 else 0
  relocCost _ _ _ := 5
  transCost _ _ _ := 1
  outsourceCost _ := 2

/-- `twoStageCounterexampleParams` satisfies `HasCompleteServiceCoverage` and
`HasNonnegVariableCosts`, and under exact cost-to-go surrogates (`expectedCostToGo` at stage `0`
and `0` at stage `1`) admits a unique optimal forward trajectory `(loc₀, loc₁)` whose true
trajectory cost equals `P.zFixedSchedule (msspSchedule 2) = 3` while
`paperModifiedTrajectoryCost` strictly overestimates it (`9 > 3`). -/
theorem twoStageCounterexample_trajectory_cost :
    let P := twoStageCounterexampleParams
    let w := msspSchedule 2
    P.HasCompleteServiceCoverage ∧
      P.HasNonnegVariableCosts ∧
      ∃! traj : NodeLocalDecision Unit Unit (Fin 2) × NodeLocalDecision Unit Unit (Fin 2),
        P.IsRootStepFeasible w traj.1 ∧
          nodeStepCost P 0 traj.1 + P.expectedCostToGo w 0 traj.1.Y =
            P.forwardRootSubproblemVal w (P.expectedCostToGo w 0) ∧
          P.IsChildStepFeasible w 1 traj.1.Y traj.2 ∧
          nodeStepCost P 1 traj.2 = P.forwardChildSubproblemVal w 1 (fun _ ↦ 0) traj.1.Y ∧
          let zStage : Fin 2 → ℝ :=
            ![nodeStepCost P 0 traj.1 + P.expectedCostToGo w 0 traj.1.Y, nodeStepCost P 1 traj.2]
          let thetaHat : Fin 2 → ℝ := ![P.expectedCostToGo w 0 traj.1.Y, 0]
          trueTrajectoryCost zStage thetaHat = P.zFixedSchedule w ∧
            P.zFixedSchedule w < paperModifiedTrajectoryCost zStage thetaHat := by
  let P := twoStageCounterexampleParams
  let w := msspSchedule 2
  have hCov : P.HasCompleteServiceCoverage := fun _ ↦ ⟨(), trivial⟩
  have hCost : P.HasNonnegVariableCosts :=
    ⟨fun _ _ _ ↦ by norm_num [P, twoStageCounterexampleParams],
      fun _ _ _ ↦ by norm_num [P, twoStageCounterexampleParams],
      fun _ ↦ by norm_num [P, twoStageCounterexampleParams]⟩
  have hw1 (t : Fin 2) : w t = 1 := rfl
  have hw (t : Fin 2) : 0 ≤ w t := by rw [hw1]; norm_num
  have hRoot0 : P.tree.root = 0 := rfl
  have hPar1 : P.tree.parent 1 = 0 := rfl
  refine ⟨hCov, hCost, ?_⟩
  let yClosed : NodeState Unit (Fin 2) := fun ⟨_, l₁, l₂⟩ ↦ if l₁ = 0 ∧ l₂ = 0 then 1 else 0
  let loc₀ : NodeLocalDecision Unit Unit (Fin 2) :=
    { Y := yClosed, F := fun _ _ ↦ 0, S := fun _ ↦ 0, X := fun _ _ ↦ 0, R := fun _ ↦ 0 }
  let loc₁ : NodeLocalDecision Unit Unit (Fin 2) :=
    { Y := yClosed, F := fun _ _ ↦ 0, S := fun _ ↦ 0, X := fun _ _ ↦ 1, R := fun _ ↦ 1 }
  have hChildren0 : P.tree.children 0 = {1} := by
    ext ν; rw [ScenarioTree.mem_children_iff, Finset.mem_singleton, hRoot0]
    fin_cases ν
    · simp
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, hPar1⟩⟩
  have hChildren1 : P.tree.children 1 = ∅ := P.tree.children_eq_empty_of_stage_succ_eq rfl
  have hTrans01 : P.tree.transProb 0 1 = 1 := rfl
  have hStepCost (n : Fin 2) (loc : NodeLocalDecision Unit Unit (Fin 2)) :
      nodeStepCost P n loc =
        10 * (loc.Y ((), 0, 1) + loc.Y ((), 1, 1)) +
          5 * ((loc.F none (some ()) : ℝ) + (loc.F (some ()) none : ℝ)) +
          loc.X () () + 2 * loc.R () := by
    rw [nodeStepCost_def]
    simp [P, twoStageCounterexampleParams, Fin.sum_univ_two, Fintype.sum_option]; ring
  have hModState (y : NodeState Unit (Fin 2)) :
      modulesFromState P y () = y ((), 0, 1) + y ((), 1, 1) := by
    rw [modulesFromState_def]; simp [P, twoStageCounterexampleParams, Fin.sum_univ_two]
  have hNetFlow (loc : NodeLocalDecision Unit Unit (Fin 2)) :
      netLocalRelocInflow P loc () =
        (loc.F none (some ()) : ℝ) - (loc.F (some ()) none : ℝ) := by
    rw [netLocalRelocInflow_def]; simp [P, twoStageCounterexampleParams]
  have hYClosedBin : IsBinaryVec yClosed := by
    rintro ⟨_, l₁, l₂⟩
    fin_cases l₁ <;> fin_cases l₂ <;>
      [exact isBinary_one; exact isBinary_zero; exact isBinary_zero; exact isBinary_zero]
  have hYClosedUniq : ∑ l₁ : Fin 2, ∑ l₂ : Fin 2, yClosed ((), l₁, l₂) = 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [yClosed]
  have hYClosedRev (n : Fin 2) (l₁ l₂ : Fin 2) : yClosed ((), l₁, l₂) ≤ w (P.tree.stage n) := by
    rw [hw1]; fin_cases l₁ <;> fin_cases l₂ <;> simp [yClosed]
  have hLoc₀Feas : P.IsRootStepFeasible w loc₀ :=
    ⟨fun _ ↦ by rw [hRoot0]; simp [P, twoStageCounterexampleParams, loc₀],
      fun _ ↦ by rw [hRoot0]; simp [P, twoStageCounterexampleParams, loc₀],
      fun _ ↦ by rw [hNetFlow]; simp [P, twoStageCounterexampleParams, loc₀],
      fun _ ↦ by simp [hModState, loc₀, yClosed],
      fun _ ↦ by rw [Fin.sum_univ_two]; simp [P, twoStageCounterexampleParams, loc₀, yClosed],
      fun _ ↦ hYClosedUniq, fun _ l₁ l₂ _ ↦ hYClosedRev P.tree.root l₁ l₂, hYClosedBin,
      fun _ _ _ ↦ rfl, fun _ _ h ↦ (h trivial).elim, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hLoc₁Feas : P.IsChildStepFeasible w 1 yClosed loc₁ :=
    ⟨fun _ ↦ by simp [P, twoStageCounterexampleParams, loc₁],
      fun _ ↦ by simp [P, twoStageCounterexampleParams, loc₁],
      fun _ ↦ by simp [hModState, hNetFlow, loc₁, yClosed],
      fun _ ↦ by simp [hModState, loc₁, yClosed],
      fun _ l ↦ by rw [Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases l <;> simp [loc₁, yClosed],
      fun _ ↦ hYClosedUniq, fun _ l₁ l₂ _ ↦ hYClosedRev 1 l₁ l₂, hYClosedBin,
      fun _ _ _ ↦ rfl, fun _ _ h ↦ (h trivial).elim,
      fun _ _ ↦ by norm_num [loc₁], fun _ ↦ by norm_num [loc₁]⟩
  have hStage1Bound (yPar : NodeState Unit (Fin 2)) (loc : NodeLocalDecision Unit Unit (Fin 2))
      (hFeas : P.IsChildStepFeasible w 1 yPar loc) : 3 ≤ nodeStepCost P 1 loc := by
    have hXGe : 1 ≤ loc.X () () := by
      simpa [P, twoStageCounterexampleParams] using hFeas.demand_sat ()
    have hNonneg : 0 ≤ loc.R () ∧ 0 ≤ (loc.F none (some ()) : ℝ) ∧
        0 ≤ (loc.F (some ()) none : ℝ) ∧ 0 ≤ loc.Y ((), 0, 1) ∧ 0 ≤ loc.Y ((), 1, 1) :=
      ⟨hFeas.r_nonneg (), Nat.cast_nonneg _, Nat.cast_nonneg _,
        (hFeas.y_binary ((), 0, 1)).nonneg, (hFeas.y_binary ((), 1, 1)).nonneg⟩
    rcases Nat.eq_zero_or_pos (loc.S ()) with hS0 | hSPos
    · have hCap : loc.X () () ≤ loc.R () := by
        simpa [P, twoStageCounterexampleParams, hS0] using hFeas.cap_outsource ()
      rw [hStepCost]; linarith
    · have hSGe1 : (1 : ℝ) ≤ (loc.S () : ℝ) := by exact_mod_cast hSPos
      have hMod := hFeas.modules_link (); rw [hModState] at hMod; rw [hStepCost]; linarith
  have hDp1Ge3 (yPar : NodeState Unit (Fin 2)) (hyPar : IsValidParentState P yPar) :
      3 ≤ P.dpNodeVal w 1 yPar := by
    rw [P.dpNodeVal_eq]
    refine le_csInf ((P.childStepFeasible_nonempty hCov (hw 1) hyPar).image _) ?_
    rintro _ ⟨loc, hloc, rfl⟩
    have hGo0 : P.expectedCostToGo w 1 loc.Y = 0 := by
      simp [DSMMCPParams.expectedCostToGo_def, hChildren1]
    linarith [hStage1Bound yPar loc hloc]
  have hCost0 : nodeStepCost P 0 loc₀ = 0 := by rw [hStepCost]; norm_num [loc₀, yClosed]
  have hCost1 : nodeStepCost P 1 loc₁ = 3 := by rw [hStepCost]; norm_num [loc₁, yClosed]
  have hDp1Closed : P.dpNodeVal w 1 yClosed = 3 := by
    apply le_antisymm
    · rw [P.dpNodeVal_eq]
      have hLe := csInf_le (bddBelow_childBellmanObj P hCost w 1 yClosed) ⟨loc₁, hLoc₁Feas, rfl⟩
      dsimp only at hLe
      have hGo1 : P.expectedCostToGo w 1 loc₁.Y = 0 := by
        simp [DSMMCPParams.expectedCostToGo_def, hChildren1]
      linarith
    · exact hDp1Ge3 yClosed hLoc₀Feas.isValidParentState
  have hGo0Eq (y : NodeState Unit (Fin 2)) : P.expectedCostToGo w 0 y = P.dpNodeVal w 1 y := by
    simp [DSMMCPParams.expectedCostToGo_def, hChildren0, hTrans01]
  have hDpRoot : P.dpRootVal w = 3 := by
    rw [P.dpRootVal_def, hRoot0]
    have hBdd0 : BddBelow ((fun loc ↦ nodeStepCost P 0 loc + P.expectedCostToGo w 0 loc.Y) ''
        {loc | P.IsRootStepFeasible w loc}) := by
      rw [← hRoot0]; exact bddBelow_rootBellmanObj P hCost w
    apply le_antisymm
    · have hLe := csInf_le hBdd0 ⟨loc₀, hLoc₀Feas, rfl⟩
      dsimp only at hLe
      have hGoClosed : P.expectedCostToGo w 0 loc₀.Y = 3 := by
        change P.expectedCostToGo w 0 yClosed = 3; rw [hGo0Eq, hDp1Closed]
      linarith
    · refine le_csInf ((P.rootStepFeasible_nonempty hCov (hw 0)).image _) ?_
      rintro _ ⟨loc, hloc, rfl⟩
      have hCost0Ge : 0 ≤ nodeStepCost P 0 loc := by
        rw [hStepCost]
        linarith [(hloc.y_binary ((), 0, 1)).nonneg, (hloc.y_binary ((), 1, 1)).nonneg,
          (Nat.cast_nonneg (loc.F none (some ())) : (0 : ℝ) ≤ _),
          (Nat.cast_nonneg (loc.F (some ()) none) : (0 : ℝ) ≤ _),
          hloc.x_nonneg () (), hloc.r_nonneg ()]
      linarith [hGo0Eq loc.Y, hDp1Ge3 loc.Y hloc.isValidParentState]
  have hZFixed : P.zFixedSchedule w = 3 := by
    rw [← P.dpRootVal_eq_zFixedSchedule hCov hCost hw, hDpRoot]
  have hFwdRoot : P.forwardRootSubproblemVal w (P.expectedCostToGo w 0) = 3 := by
    rw [← hRoot0, P.forwardRootSubproblemVal_expectedCostToGo, hDpRoot]
  have hFwdChildClosed : P.forwardChildSubproblemVal w 1 (fun _ ↦ 0) yClosed = 3 := by
    have hZeroGo : (fun _ : NodeState Unit (Fin 2) ↦ (0 : ℝ)) = P.expectedCostToGo w 1 := by
      ext y; simp [DSMMCPParams.expectedCostToGo_def, hChildren1]
    rw [hZeroGo, P.forwardChildSubproblemVal_eq_dpNodeVal w 1
      hLoc₀Feas.y_binary.isUnitIntervalVec, hDp1Closed]
  refine ⟨(loc₀, loc₁), ?_, ?_⟩
  · dsimp only
    have hGoClosed : P.expectedCostToGo w 0 loc₀.Y = 3 := by
      change P.expectedCostToGo w 0 yClosed = 3; rw [hGo0Eq, hDp1Closed]
    refine ⟨hLoc₀Feas, by linarith, hLoc₁Feas, by rw [hCost1]; exact hFwdChildClosed.symm, ?_, ?_⟩
    · rw [trueTrajectoryCost, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · rw [paperModifiedTrajectoryCost, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · rintro ⟨c₀, c₁⟩ hc; dsimp only at hc
    rcases hc with ⟨hc₀Feas, hc₀Opt, hc₁Feas, hc₁Opt, -, -⟩
    rw [hFwdRoot] at hc₀Opt
    have hc₀GoGe : 3 ≤ P.expectedCostToGo w 0 c₀.Y := by
      rw [hGo0Eq]; exact hDp1Ge3 c₀.Y hc₀Feas.isValidParentState
    have hc₀Step0 : nodeStepCost P 0 c₀ ≤ 0 := by linarith
    rw [hStepCost] at hc₀Step0
    have hYFZero (c : NodeLocalDecision Unit Unit (Fin 2))
        (hBin : IsBinaryVec c.Y) (hUniqC : ∑ l₁ : Fin 2, ∑ l₂ : Fin 2, c.Y ((), l₁, l₂) = 1)
        (hRow0 : c.Y ((), 0, 0) + c.Y ((), 0, 1) = 1)
        (hFSup : ∀ a b, ¬ P.relocPairs a b → c.F a b = 0)
        (h01 : c.Y ((), 0, 1) = 0) (h11 : c.Y ((), 1, 1) = 0)
        (hFN : (c.F none (some ()) : ℝ) = 0) (hFS : (c.F (some ()) none : ℝ) = 0) :
        c.Y = yClosed ∧ c.F = fun _ _ ↦ 0 := by
      have hU := hUniqC; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hU
      have h00 : c.Y ((), 0, 0) = 1 := by linarith
      have h10 : c.Y ((), 1, 0) = 0 := by linarith
      refine ⟨by ext ⟨⟨⟩, l₁, l₂⟩; fin_cases l₁ <;> fin_cases l₂ <;>
        simp [yClosed, h00, h01, h10, h11], ?_⟩
      ext a b; cases a <;> cases b
      · exact hFSup none none (by simp [P, twoStageCounterexampleParams])
      · exact_mod_cast hFN
      · exact_mod_cast hFS
      · exact hFSup (some ()) (some ()) (by simp [P, twoStageCounterexampleParams])
    have hc₀Y01 := (hc₀Feas.y_binary ((), 0, 1)).nonneg
    have hc₀Y11 := (hc₀Feas.y_binary ((), 1, 1)).nonneg
    have hc₀FN : 0 ≤ (c₀.F none (some ()) : ℝ) := Nat.cast_nonneg _
    have hc₀FS : 0 ≤ (c₀.F (some ()) none : ℝ) := Nat.cast_nonneg _
    have hc₀X0 := hc₀Feas.x_nonneg () ()
    have hc₀R0 := hc₀Feas.r_nonneg ()
    have hc₀Init := hc₀Feas.init_transition (); rw [Fin.sum_univ_two] at hc₀Init
    obtain ⟨hc₀Y, hc₀F⟩ := hYFZero c₀ hc₀Feas.y_binary (hc₀Feas.unique_transition ()) hc₀Init
      hc₀Feas.f_support (by linarith) (by linarith) (by linarith) (by linarith)
    have hc₀Eq : c₀ = loc₀ := by
      have hm := hc₀Feas.modules_link (); rw [hModState] at hm
      ext : 1
      exacts [hc₀Y, hc₀F, funext fun _ ↦ by exact_mod_cast (by linarith : (c₀.S () : ℝ) = 0),
        funext fun _ ↦ funext fun _ ↦ by linarith, funext fun _ ↦ by linarith]
    subst hc₀Eq
    change nodeStepCost P 1 c₁ = P.forwardChildSubproblemVal w 1 (fun _ ↦ 0) yClosed at hc₁Opt
    rw [hFwdChildClosed, hStepCost] at hc₁Opt
    have hc₁XGe : 1 ≤ c₁.X () () := by
      simpa [P, twoStageCounterexampleParams] using hc₁Feas.demand_sat ()
    have hc₁R0 := hc₁Feas.r_nonneg ()
    have hc₁FN : 0 ≤ (c₁.F none (some ()) : ℝ) := Nat.cast_nonneg _
    have hc₁FS : 0 ≤ (c₁.F (some ()) none : ℝ) := Nat.cast_nonneg _
    have hc₁Y01 := (hc₁Feas.y_binary ((), 0, 1)).nonneg
    have hc₁Y11 := (hc₁Feas.y_binary ((), 1, 1)).nonneg
    have hc₁S0 : c₁.S () = 0 := by
      by_contra hNe0
      have hSGe1 : (1 : ℝ) ≤ (c₁.S () : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNe0
      have hm := hc₁Feas.modules_link (); rw [hModState] at hm; linarith
    have hc₁Cap : c₁.X () () ≤ c₁.R () := by
      simpa [P, twoStageCounterexampleParams, hc₁S0] using hc₁Feas.cap_outsource ()
    have hCons0 := hc₁Feas.level_conservation () 0
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hCons0
    have hRow0 : c₁.Y ((), 0, 0) + c₁.Y ((), 0, 1) = 1 := by
      have : yClosed ((), 0, 0) + yClosed ((), 1, 0) = 1 := by simp [yClosed]
      linarith
    obtain ⟨hc₁Y, hc₁F⟩ := hYFZero c₁ hc₁Feas.y_binary (hc₁Feas.unique_transition ()) hRow0
      hc₁Feas.f_support (by linarith) (by linarith) (by linarith) (by linarith)
    have hc₁Eq : c₁ = loc₁ := by
      ext : 1
      exacts [hc₁Y, hc₁F, funext fun _ ↦ hc₁S0,
        funext fun _ ↦ funext fun _ ↦ (by change c₁.X () () = 1; linarith),
        funext fun _ ↦ (by change c₁.R () = 1; linarith)]
    rw [hc₁Eq]

/-- Monte Carlo forward-pass sample mean $\bar{z}^k = \frac{1}{M} \sum_{m=1}^M z^k_m$
(Section 4.2.1, eq. 25, line 847). -/
noncomputable def sampleMean {M : ℕ} (z : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, z m) / (M : ℝ)

/-- Unbiased Monte Carlo forward-pass sample variance $(\sigma^k)^2 = \frac{1}{M - 1}
\sum_{m=1}^M (z^k_m - \bar{z}^k)^2$ (Section 4.2.1, eq. 26, line 848). -/
noncomputable def sampleVariance {M : ℕ} (z : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, (z m - sampleMean z) ^ 2) / ((M : ℝ) - 1)

/-- SDDiP statistical upper bound $UB^k = \bar{z}^k + z_{\alpha/2} \cdot \frac{\sigma^k}{\sqrt{M}}$
(Section 4.2.1, eq. 25, line 847 & Algorithm 1 line 1364). -/
noncomputable def statisticalUpperBound {M : ℕ} (zCrit : ℝ) (z : Fin M → ℝ) : ℝ :=
  sampleMean z + zCrit * (Real.sqrt (sampleVariance z) / Real.sqrt (M : ℝ))

/-- Whenever the critical multiplier satisfies `0 ≤ zCrit`, `sampleMean z` never exceeds
`statisticalUpperBound zCrit z`. -/
theorem sampleMean_le_statisticalUpperBound {M : ℕ} {zCrit : ℝ} (hz : 0 ≤ zCrit)
    (z : Fin M → ℝ) :
    sampleMean z ≤ statisticalUpperBound zCrit z := by
  rw [statisticalUpperBound]
  linarith [mul_nonneg hz (div_nonneg (Real.sqrt_nonneg (sampleVariance z))
    (Real.sqrt_nonneg (M : ℝ)))]

/-- On a constant scenario sample `fun _ : Fin M ↦ c` (`M ≥ 1`), the sample variance vanishes and
`statisticalUpperBound zCrit` equals `c`. -/
theorem statisticalUpperBound_const {M : ℕ} [NeZero M] (zCrit c : ℝ) :
    statisticalUpperBound zCrit (fun _ : Fin M ↦ c) = c := by
  have hMPos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMean : sampleMean (fun _ : Fin M ↦ c) = c := by
    simp [sampleMean, mul_div_cancel_left₀ c hMPos]
  have hVar : sampleVariance (fun _ : Fin M ↦ c) = 0 := by simp [sampleVariance, hMean]
  simp [statisticalUpperBound, hMean, hVar]

end TrajectoryAndStatisticalUB

end

/-! ### 4. Stage-wise independence on uniform-branching scenario trees (Section 4.2.1) -/

public section StagewiseIndependentUniform

private lemma sigma_uniform_ext {T b : ℕ} {x y : Σ t : Fin T, Fin t.val → Fin b}
    (ht : x.1 = y.1)
    (hf : ∀ (i : ℕ) (hx : i < x.1.val) (hy : i < y.1.val), x.2 ⟨i, hx⟩ = y.2 ⟨i, hy⟩) :
    x = y := by
  rcases x with ⟨tx, fx⟩
  rcases y with ⟨ty, fy⟩
  dsimp only at ht hf
  subst ht
  congr 1
  funext i
  exact hf i.val i.isLt i.isLt

private lemma sigma_uniform_apply_eq {T b : ℕ} {x y : Σ t : Fin T, Fin t.val → Fin b}
    (hxy : x = y) (i : ℕ) (hx : i < x.1.val) (hy : i < y.1.val) :
    x.2 ⟨i, hx⟩ = y.2 ⟨i, hy⟩ := by
  subst hxy
  rfl

private lemma ancestorIter_uniformBranchingTree {T b : ℕ} [NeZero T] [NeZero b]
    (m : Σ t : Fin T, Fin t.val → Fin b) {k : ℕ} (hk : k ≤ m.1.val) :
    (uniformBranchingTree T b).ancestorIter k m =
      ⟨⟨m.1.val - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.1.isLt⟩,
        fun i ↦ m.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩⟩ := by
  induction k with
  | zero => exact sigma_uniform_ext (by ext; simp) fun _ _ _ ↦ rfl
  | succ k ih =>
    rw [ScenarioTree.ancestorIter_succ', ih (Nat.le_of_succ_le hk)]
    have hpos : m.1.val - k ≠ 0 := by omega
    have hne0 : (⟨m.1.val - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.1.isLt⟩ : Fin T) ≠ 0 :=
      fun h ↦ hpos (congrArg Fin.val h)
    change (if (⟨m.1.val - k, _⟩ : Fin T) = 0 then _ else _) = _
    simp only [hne0, ↓reduceIte]
    exact sigma_uniform_ext (by ext; dsimp; omega) fun _ _ _ ↦ rfl

private lemma mem_subtreeNodes_uniformBranchingTree_iff {T b : ℕ} [NeZero T] [NeZero b]
    (x m : Σ t : Fin T, Fin t.val → Fin b) :
    m ∈ (uniformBranchingTree T b).subtreeNodes x ↔
      x.1.val ≤ m.1.val ∧
        ∀ (i : ℕ) (hx : i < x.1.val) (hm : i < m.1.val), m.2 ⟨i, hm⟩ = x.2 ⟨i, hx⟩ := by
  rw [ScenarioTree.mem_subtreeNodes_iff, ScenarioTree.isDescendant_iff]
  simp only [stage_uniformBranchingTree]
  constructor
  · rintro ⟨hle, hanc⟩
    rw [ancestorIter_uniformBranchingTree m (Nat.sub_le _ _)] at hanc
    exact ⟨hle, fun i hx _ ↦ sigma_uniform_apply_eq hanc i (by dsimp; omega) hx⟩
  · rintro ⟨hle, hpref⟩
    refine ⟨hle, ?_⟩
    rw [ancestorIter_uniformBranchingTree m (Nat.sub_le _ _)]
    exact sigma_uniform_ext (by ext; dsimp; omega) fun i _ h2 ↦ hpref i h2 (by omega)

private lemma mem_children_uniformBranchingTree_iff {T b : ℕ} [NeZero T] [NeZero b]
    (m ν : Σ t : Fin T, Fin t.val → Fin b) :
    ν ∈ (uniformBranchingTree T b).children m ↔
      ν.1.val = m.1.val + 1 ∧
        ∀ (i : ℕ) (hm : i < m.1.val) (hν : i < ν.1.val), ν.2 ⟨i, hν⟩ = m.2 ⟨i, hm⟩ := by
  rw [ScenarioTree.mem_children_iff]
  constructor
  · rintro ⟨hne, hpar⟩
    have hst := (uniformBranchingTree T b).stage_of_mem_children
      ((ScenarioTree.mem_children_iff _ m ν).mpr ⟨hne, hpar⟩)
    simp only [stage_uniformBranchingTree] at hst
    have hν0 : ν.1 ≠ 0 := by intro h0; rw [h0, Fin.val_zero] at hst; omega
    change (if ν.1 = 0 then ν else _) = m at hpar
    simp only [hν0, ↓reduceIte] at hpar
    exact ⟨hst, fun i hm _ ↦ sigma_uniform_apply_eq hpar i (by dsimp; omega) hm⟩
  · rintro ⟨hst, hpref⟩
    have hν0 : ν.1 ≠ 0 := by intro h0; rw [h0, Fin.val_zero] at hst; omega
    refine ⟨fun hr ↦ hν0 (congrArg Sigma.fst hr), ?_⟩
    change (if ν.1 = 0 then ν else _) = m
    simp only [hν0, ↓reduceIte]
    exact sigma_uniform_ext (by ext; dsimp; omega) fun i _ h2 ↦ hpref i h2 (by omega)

/-- Replaces the ancestor-history prefix `< xTarget.1.val` of a node `m` in `uniformBranchingTree`
with `xTarget.2`, preserving all current and future stage shocks at indices `≥ xTarget.1.val`. -/
@[expose] def swapHistoryPrefix {T b : ℕ}
    (xTarget m : Σ t : Fin T, Fin t.val → Fin b) : Σ t : Fin T, Fin t.val → Fin b :=
  ⟨m.1, fun i ↦ if hi : i.val < xTarget.1.val then xTarget.2 ⟨i.val, hi⟩ else m.2 i⟩

theorem swapHistoryPrefix_def {T b : ℕ}
    (xTarget m : Σ t : Fin T, Fin t.val → Fin b) :
    swapHistoryPrefix xTarget m =
      ⟨m.1, fun i ↦ if hi : i.val < xTarget.1.val then xTarget.2 ⟨i.val, hi⟩ else m.2 i⟩ := rfl

/-- Stage-wise independence of a DSMMCP model on `uniformBranchingTree T b`: at every non-root
stage `t > 0`, all stochastic node parameters depend only on `(t, ω_t)` where
`ω_t = m.2 ⟨t.val - 1, _⟩` is the current-stage shock, independent of earlier history. -/
structure DSMMCPParams.IsStagewiseIndependentUniform
    {T b : ℕ} {DemandLoc Facility Level : Type*}
    [NeZero T] [NeZero b] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]
    (P : DSMMCPParams T (Σ t : Fin T, Fin t.val → Fin b) DemandLoc Facility Level) : Prop where
  /-- The underlying scenario tree is `uniformBranchingTree T b`. -/
  tree_eq : P.tree = uniformBranchingTree T b
  /-- Demand at non-root stage `t` depends only on the stage-`t` shock. -/
  demand_indep : ∀ (m₁ m₂ : Σ t : Fin T, Fin t.val → Fin b) (h₁ : 0 < m₁.1.val)
    (h₂ : 0 < m₂.1.val), m₁.1 = m₂.1 →
    m₁.2 ⟨m₁.1.val - 1, Nat.sub_lt h₁ zero_lt_one⟩ =
      m₂.2 ⟨m₂.1.val - 1, Nat.sub_lt h₂ zero_lt_one⟩ →
    ∀ i, P.demand i m₁ = P.demand i m₂
  /-- Module throughput at non-root stage `t` depends only on the stage-`t` shock. -/
  throughput_indep : ∀ (m₁ m₂ : Σ t : Fin T, Fin t.val → Fin b) (h₁ : 0 < m₁.1.val)
    (h₂ : 0 < m₂.1.val), m₁.1 = m₂.1 →
    m₁.2 ⟨m₁.1.val - 1, Nat.sub_lt h₁ zero_lt_one⟩ =
      m₂.2 ⟨m₂.1.val - 1, Nat.sub_lt h₂ zero_lt_one⟩ →
    ∀ j, P.throughput j m₁ = P.throughput j m₂
  /-- Facility transition cost at non-root stage `t` depends only on the stage-`t` shock. -/
  capCost_indep : ∀ (m₁ m₂ : Σ t : Fin T, Fin t.val → Fin b) (h₁ : 0 < m₁.1.val)
    (h₂ : 0 < m₂.1.val), m₁.1 = m₂.1 →
    m₁.2 ⟨m₁.1.val - 1, Nat.sub_lt h₁ zero_lt_one⟩ =
      m₂.2 ⟨m₂.1.val - 1, Nat.sub_lt h₂ zero_lt_one⟩ →
    ∀ j l₁ l₂, P.capCost j l₁ l₂ m₁ = P.capCost j l₁ l₂ m₂
  /-- Module relocation cost at non-root stage `t` depends only on the stage-`t` shock. -/
  relocCost_indep : ∀ (m₁ m₂ : Σ t : Fin T, Fin t.val → Fin b) (h₁ : 0 < m₁.1.val)
    (h₂ : 0 < m₂.1.val), m₁.1 = m₂.1 →
    m₁.2 ⟨m₁.1.val - 1, Nat.sub_lt h₁ zero_lt_one⟩ =
      m₂.2 ⟨m₂.1.val - 1, Nat.sub_lt h₂ zero_lt_one⟩ →
    ∀ a c, P.relocCost a c m₁ = P.relocCost a c m₂
  /-- Transportation cost at non-root stage `t` depends only on the stage-`t` shock. -/
  transCost_indep : ∀ (m₁ m₂ : Σ t : Fin T, Fin t.val → Fin b) (h₁ : 0 < m₁.1.val)
    (h₂ : 0 < m₂.1.val), m₁.1 = m₂.1 →
    m₁.2 ⟨m₁.1.val - 1, Nat.sub_lt h₁ zero_lt_one⟩ =
      m₂.2 ⟨m₂.1.val - 1, Nat.sub_lt h₂ zero_lt_one⟩ →
    ∀ i j, P.transCost i j m₁ = P.transCost i j m₂
  /-- Outsourcing penalty cost at non-root stage `t` depends only on the stage-`t` shock. -/
  outsourceCost_indep : ∀ (m₁ m₂ : Σ t : Fin T, Fin t.val → Fin b) (h₁ : 0 < m₁.1.val)
    (h₂ : 0 < m₂.1.val), m₁.1 = m₂.1 →
    m₁.2 ⟨m₁.1.val - 1, Nat.sub_lt h₁ zero_lt_one⟩ =
      m₂.2 ⟨m₂.1.val - 1, Nat.sub_lt h₂ zero_lt_one⟩ →
    P.outsourceCost m₁ = P.outsourceCost m₂

/-- Under `IsStagewiseIndependentUniform`, any two non-root nodes `x₁` and `x₂` at the same stage
sharing the same current-stage shock admit an explicit prefix-swapping `SubtreeIsomorphism`. -/
noncomputable def DSMMCPParams.subtreeIsomorphism_of_sameStageShock
    {T b : ℕ} {DemandLoc Facility Level : Type*}
    [NeZero T] [NeZero b] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]
    {P : DSMMCPParams T (Σ t : Fin T, Fin t.val → Fin b) DemandLoc Facility Level}
    (hIndep : P.IsStagewiseIndependentUniform)
    {x₁ x₂ : Σ t : Fin T, Fin t.val → Fin b}
    (hst : x₁.1 = x₂.1) (hpos : 0 < x₁.1.val)
    (hshock : x₁.2 ⟨x₁.1.val - 1, Nat.sub_lt hpos zero_lt_one⟩ =
      x₂.2 ⟨x₂.1.val - 1, by rw [← hst]; exact Nat.sub_lt hpos zero_lt_one⟩) :
    P.SubtreeIsomorphism x₁ x₂ := by
  have hst_val : x₁.1.val = x₂.1.val := congrArg Fin.val hst
  have hShockEq : ∀ m (hm : m ∈ P.tree.subtreeNodes x₁),
      0 < m.1.val ∧ 0 < (swapHistoryPrefix x₂ m).1.val ∧
      (swapHistoryPrefix x₂ m).1 = m.1 ∧
      (swapHistoryPrefix x₂ m).2 ⟨(swapHistoryPrefix x₂ m).1.val - 1, by
        rw [hIndep.tree_eq, mem_subtreeNodes_uniformBranchingTree_iff] at hm
        change m.1.val - 1 < m.1.val; omega⟩ =
        m.2 ⟨m.1.val - 1, by
          rw [hIndep.tree_eq, mem_subtreeNodes_uniformBranchingTree_iff] at hm; omega⟩ := by
    intro m hm
    rw [hIndep.tree_eq, mem_subtreeNodes_uniformBranchingTree_iff] at hm
    have hmpos : 0 < m.1.val := lt_of_lt_of_le hpos hm.1
    refine ⟨hmpos, hmpos, rfl, ?_⟩
    dsimp [swapHistoryPrefix]
    split_ifs with hlt
    · have hmx₁ : m.2 ⟨m.1.val - 1, Nat.sub_lt hmpos zero_lt_one⟩ =
          x₁.2 ⟨x₁.1.val - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
        (hm.2 (m.1.val - 1) (by omega) (Nat.sub_lt hmpos zero_lt_one)).trans
          (congrArg x₁.2 (Fin.ext (by dsimp; omega)))
      have hx₂_idx : x₂.2 ⟨m.1.val - 1, hlt⟩ =
          x₂.2 ⟨x₂.1.val - 1, by rw [← hst]; exact Nat.sub_lt hpos zero_lt_one⟩ :=
        congrArg x₂.2 (Fin.ext (by dsimp; omega))
      rw [hx₂_idx, ← hshock, ← hmx₁]
    · rfl
  have hChildTo : ∀ m ∈ P.tree.subtreeNodes x₁, ∀ ν ∈ P.tree.children m,
      swapHistoryPrefix x₂ ν ∈ P.tree.children (swapHistoryPrefix x₂ m) := by
    intro m hm ν hν
    rw [hIndep.tree_eq, mem_subtreeNodes_uniformBranchingTree_iff] at hm
    rw [hIndep.tree_eq, mem_children_uniformBranchingTree_iff] at hν ⊢
    refine ⟨hν.1, fun i hm' hν' ↦ ?_⟩
    dsimp [swapHistoryPrefix] at hm' hν' ⊢
    split_ifs with hi
    · rfl
    · exact hν.2 i hm' hν'
  refine
    { toFun := swapHistoryPrefix x₂
      invFun := swapHistoryPrefix x₁
      map_root := sigma_uniform_ext hst fun i _ hx₂ ↦ by dsimp [swapHistoryPrefix]; simp [hx₂]
      stage_eq := fun _ _ ↦ by rw [hIndep.tree_eq]; rfl
      children_to := hChildTo
      children_inv := fun m hm ν' hν' ↦ by
        rw [hIndep.tree_eq, mem_subtreeNodes_uniformBranchingTree_iff] at hm
        rw [hIndep.tree_eq, mem_children_uniformBranchingTree_iff] at hν' ⊢
        refine ⟨hν'.1, fun i hm' hν'' ↦ ?_⟩
        dsimp [swapHistoryPrefix] at hν' hν'' ⊢
        split_ifs with hi
        · exact (hm.2 i hi hm').symm
        · have h := hν'.2 i hm' hν''
          have hi2 : ¬ i < x₂.1.val := by omega
          simpa [swapHistoryPrefix, hi2] using h
      left_inv := fun m hm ν hν ↦ by
        rw [hIndep.tree_eq, mem_subtreeNodes_uniformBranchingTree_iff] at hm
        rw [hIndep.tree_eq, mem_children_uniformBranchingTree_iff] at hν
        refine sigma_uniform_ext rfl fun i h1 h2 ↦ ?_
        dsimp [swapHistoryPrefix] at h1 ⊢
        split_ifs with hi1 hi2
        · have hm_lt : i < m.1.val := lt_of_lt_of_le hi1 hm.1
          rw [hν.2 i hm_lt h2, hm.2 i hi1 hm_lt]
        · omega
        · rfl
      right_inv := fun m hm ν' hν' ↦ by
        rw [hIndep.tree_eq, mem_subtreeNodes_uniformBranchingTree_iff] at hm
        rw [hIndep.tree_eq, mem_children_uniformBranchingTree_iff] at hν'
        refine sigma_uniform_ext rfl fun i h1 h2 ↦ ?_
        dsimp [swapHistoryPrefix] at h1 ⊢
        split_ifs with hi2 hi1
        · have hm_lt : i < m.1.val := by omega
          have h := hν'.2 i hm_lt h2
          simpa [swapHistoryPrefix, hi2] using h.symm
        · omega
        · rfl
      transProb_eq := fun m hm ν hν ↦ by
        have hνTo := hChildTo m hm ν hν
        rw [hIndep.tree_eq] at hν hνTo ⊢
        rw [transProb_uniformBranchingTree_of_mem_children hνTo,
          transProb_uniformBranchingTree_of_mem_children hν]
      demand_eq := fun m hm i ↦ by
        obtain ⟨hp1, hp2, hst_m, hsh⟩ := hShockEq m hm
        exact hIndep.demand_indep _ _ hp2 hp1 hst_m hsh i
      throughput_eq := fun m hm j ↦ by
        obtain ⟨hp1, hp2, hst_m, hsh⟩ := hShockEq m hm
        exact hIndep.throughput_indep _ _ hp2 hp1 hst_m hsh j
      capCost_eq := fun m hm j l₁ l₂ ↦ by
        obtain ⟨hp1, hp2, hst_m, hsh⟩ := hShockEq m hm
        exact hIndep.capCost_indep _ _ hp2 hp1 hst_m hsh j l₁ l₂
      relocCost_eq := fun m hm a c ↦ by
        obtain ⟨hp1, hp2, hst_m, hsh⟩ := hShockEq m hm
        exact hIndep.relocCost_indep _ _ hp2 hp1 hst_m hsh a c
      transCost_eq := fun m hm i j ↦ by
        obtain ⟨hp1, hp2, hst_m, hsh⟩ := hShockEq m hm
        exact hIndep.transCost_indep _ _ hp2 hp1 hst_m hsh i j
      outsourceCost_eq := fun m hm ↦ by
        obtain ⟨hp1, hp2, hst_m, hsh⟩ := hShockEq m hm
        exact hIndep.outsourceCost_indep _ _ hp2 hp1 hst_m hsh }

/-- Under `IsStagewiseIndependentUniform`, any two same-stage nodes `n₁` and `n₂` — even when their
current-stage shocks and immediate parameters differ — share the exact same expected cost-to-go
function `P.expectedCostToGo w n₁ = P.expectedCostToGo w n₂` ($\phi_{n_1} = \phi_{n_2} \equiv
\phi_t$). -/
theorem DSMMCPParams.expectedCostToGo_eq_of_sameStage
    {T b : ℕ} {DemandLoc Facility Level : Type*}
    [NeZero T] [NeZero b] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]
    {P : DSMMCPParams T (Σ t : Fin T, Fin t.val → Fin b) DemandLoc Facility Level}
    (hIndep : P.IsStagewiseIndependentUniform) (w : Fin T → ℝ)
    {n₁ n₂ : Σ t : Fin T, Fin t.val → Fin b} (hst : n₁.1 = n₂.1) :
    P.expectedCostToGo w n₁ = P.expectedCostToGo w n₂ := by
  have hst_val : n₁.1.val = n₂.1.val := congrArg Fin.val hst
  have hMap : ∀ {a c : Σ t : Fin T, Fin t.val → Fin b}, a.1 = c.1 →
      ∀ ν ∈ P.tree.children a, swapHistoryPrefix c ν ∈ P.tree.children c := by
    intro a c hac ν hν
    have hac_val : a.1.val = c.1.val := congrArg Fin.val hac
    rw [hIndep.tree_eq, mem_children_uniformBranchingTree_iff] at hν ⊢
    refine ⟨by dsimp [swapHistoryPrefix]; omega, fun i hc' _ ↦ ?_⟩
    dsimp [swapHistoryPrefix]
    simp [hc']
  let e : {ν // ν ∈ P.tree.children n₁} ≃ {ν' // ν' ∈ P.tree.children n₂} :=
    { toFun := fun ν ↦ ⟨swapHistoryPrefix n₂ ν.1, hMap hst ν.1 ν.2⟩
      invFun := fun ν' ↦ ⟨swapHistoryPrefix n₁ ν'.1, hMap hst.symm ν'.1 ν'.2⟩
      left_inv := fun ⟨ν, hν⟩ ↦ by
        ext1
        rw [hIndep.tree_eq, mem_children_uniformBranchingTree_iff] at hν
        refine sigma_uniform_ext rfl fun i _ h2 ↦ ?_
        dsimp [swapHistoryPrefix]
        split_ifs with hi1 hi2
        · exact (hν.2 i hi1 h2).symm
        · omega
        · rfl
      right_inv := fun ⟨ν', hν'⟩ ↦ by
        ext1
        rw [hIndep.tree_eq, mem_children_uniformBranchingTree_iff] at hν'
        refine sigma_uniform_ext rfl fun i _ h2 ↦ ?_
        dsimp [swapHistoryPrefix]
        split_ifs with hi2 hi1
        · exact (hν'.2 i hi2 h2).symm
        · omega
        · rfl }
  refine P.expectedCostToGo_eq_of_stagewiseIndependent w e (fun ⟨ν, hν⟩ ↦ ?_)
    fun ⟨ν, hν⟩ ↦ ?_
  · have hν_ch : ν ∈ (uniformBranchingTree T b).children n₁ := hIndep.tree_eq ▸ hν
    have hν'_ch : swapHistoryPrefix n₂ ν ∈ (uniformBranchingTree T b).children n₂ :=
      hIndep.tree_eq ▸ hMap hst ν hν
    change P.tree.transProb n₂ (swapHistoryPrefix n₂ ν) = P.tree.transProb n₁ ν
    rw [hIndep.tree_eq, transProb_uniformBranchingTree_of_mem_children hν'_ch,
      transProb_uniformBranchingTree_of_mem_children hν_ch]
  · have hν_ch : ν ∈ (uniformBranchingTree T b).children n₁ := hIndep.tree_eq ▸ hν
    rw [mem_children_uniformBranchingTree_iff] at hν_ch
    have hpos : 0 < ν.1.val := by omega
    refine P.subtreeIsomorphism_of_sameStageShock hIndep rfl hpos ?_
    have hnot : ¬ (ν.1.val - 1 < n₂.1.val) := by omega
    change ν.2 ⟨ν.1.val - 1, Nat.sub_lt hpos zero_lt_one⟩ =
      if hi : ν.1.val - 1 < n₂.1.val then n₂.2 ⟨ν.1.val - 1, hi⟩
      else ν.2 ⟨ν.1.val - 1, Nat.sub_lt hpos zero_lt_one⟩
    simp [hnot]

/-- Concrete 4-stage binary-branching DSMMCP instance whose stage demands depend on the current
stage shock (`0` or `1`), certifying multi-stage non-leaf `SubtreeIsomorphism` across distinct
ancestor histories. -/
noncomputable def fourStageIndepParams :
    DSMMCPParams 4 (Σ t : Fin 4, Fin t.val → Fin 2) Unit Unit (Fin 2) where
  tree := uniformBranchingTree 4 2
  servicePairs _ _ := True
  relocPairs _ _ := True
  modulesAtLevel _ l := l.val
  initLevel _ := 0
  demand _ x :=
    if hx : 0 < x.1.val then
      if x.2 ⟨x.1.val - 1, Nat.sub_lt hx zero_lt_one⟩ = 1 then 1 else 0
    else 0
  throughput _ _ := 1
  capCost _ _ l₂ _ := if l₂ = 1 then 4 else 0
  relocCost _ _ _ := 0
  transCost _ _ _ := 0
  outsourceCost _ := 10

/-- `fourStageIndepParams` satisfies stage-wise independence on `uniformBranchingTree 4 2`. -/
theorem fourStageIndepParams_isStagewiseIndependent :
    fourStageIndepParams.IsStagewiseIndependentUniform where
  tree_eq := rfl
  demand_indep m₁ m₂ h₁ h₂ _ hsh _ := by
    simp only [fourStageIndepParams, h₁, ↓reduceDIte, h₂, hsh]
  throughput_indep _ _ _ _ _ _ _ := rfl
  capCost_indep _ _ _ _ _ _ _ _ _ := rfl
  relocCost_indep _ _ _ _ _ _ _ _ := rfl
  transCost_indep _ _ _ _ _ _ _ _ := rfl
  outsourceCost_indep _ _ _ _ _ _ := rfl

/-- Distinct internal stage-2 nodes `x₁ ≠ x₂` in `fourStageIndepParams` (with nonempty stage-3
children carrying distinct demands `0` and `1`) inhabit `SubtreeIsomorphism` and share identical
Bellman value functions `dpNodeVal`. -/
theorem exists_nonleaf_subtreeIsomorphism_fourStageIndep :
    let x₁ : Σ t : Fin 4, Fin t.val → Fin 2 := ⟨2, fun i ↦ if i.val = 0 then 0 else 1⟩
    let x₂ : Σ t : Fin 4, Fin t.val → Fin 2 := ⟨2, fun _ ↦ 1⟩
    x₁ ≠ x₂ ∧ (fourStageIndepParams.tree.children x₁).Nonempty ∧
      Nonempty (fourStageIndepParams.SubtreeIsomorphism x₁ x₂) ∧
      ∀ w, fourStageIndepParams.dpNodeVal w x₁ = fourStageIndepParams.dpNodeVal w x₂ := by
  intro x₁ x₂
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have := sigma_uniform_apply_eq h 0 (by decide) (by decide)
    simp [x₁, x₂] at this
  have hch : (fourStageIndepParams.tree.children x₁).Nonempty := by
    obtain ⟨ν, hν1, hν2⟩ := fourStageIndepParams.tree.children_nonempty x₁ (by decide)
    exact ⟨ν, (fourStageIndepParams.tree.mem_children_iff x₁ ν).mpr ⟨hν1, hν2⟩⟩
  let iso : fourStageIndepParams.SubtreeIsomorphism x₁ x₂ :=
    fourStageIndepParams.subtreeIsomorphism_of_sameStageShock
      fourStageIndepParams_isStagewiseIndependent rfl (by decide) (by decide)
  exact ⟨hne, hch, ⟨iso⟩, fun w ↦ fourStageIndepParams.dpNodeVal_eq_of_stagewiseIndependent w iso⟩

end StagewiseIndependentUniform

end Papers.arxiv_2601_11107
