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
public import PaperLib.Optimization.Benders.IntegerLShaped
public import PaperLib.Optimization.Benders.MagnantiWong
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SDDiP Backward-Pass Cuts, Enhanced Magnanti–Wong Cuts, and Dominance

This module formalizes the four classical Stochastic Dual Dynamic integer Programming (SDDiP)
backward-pass optimality cuts, stage–node Papadakos core-point evolution, the four enhanced
Magnanti–Wong and strengthened cutting-plane families, Proposition 4.1 (dominance of strengthened
Pareto-optimal cuts) with the Appendix H.2 proof chain, and concrete two-stage DSMMCP witnesses for
strict cut dominance and coexisting fractional/integer LP optima under standard Lean axioms for
*Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks*
(`arXiv:2601.11107v1`).

## Main declarations

- **Child-weighted recourse bridge & classical SDDiP cuts (Section 4.2.2)**:
  `sum_children_transProb_eq_weightedRecourse`, `sddipBendersCut`, `sddipBendersCut_valid`,
  `DSMMCPParams.childLagrangianVal`, `sddipStrengthenedBendersCut`,
  `sddipStrengthenedBendersCut_le_expectedCostToGo`,
  `sddipBendersCut_le_sddipStrengthenedBendersCut`, `sddipIntegerOptimalityCut`,
  `sddipIntegerOptimalityCut_eq_integerOptimalityCut`, `sddipIntegerOptimalityCut_self`,
  `sddipIntegerOptimalityCut_le_of_ne`, `sddipIntegerOptimalityCut_le_expectedCostToGo`,
  `sddipLagrangianCut`, `sddipLagrangianCut_le_expectedCostToGo`,
  `exists_tight_childLagrangianCut`, `exists_tight_sddipLagrangianCut`, and
  `exists_tight_sddipLagrangianCut_rationalMIP`.
- **Core-point evolution, enhanced cuts & Proposition 4.1 (Section 4.3.1 & Appendix H.2)**:
  `updateNodeCorePoint`, `isUnitIntervalVec_updateNodeCorePoint`,
  `mem_Ioo_updateNodeCorePoint_half`, `sddipParetoOptimalCut`, `sddipIndepMagnantiWongCut`,
  `sddipStrengthenedParetoCut`, `sddipStrengthenedIndepMWCut`,
  `magnantiWong_rho_eq_shift_and_lagrangian`, `strengthenedParetoCut_ge_paretoOptimalCut`,
  `strengthenedParetoCut_ge_paretoOptimalCut_magnantiWong`,
  `strengthenedIndepMWCut_ge_indepMagnantiWongCut`,
  `sddipStrengthenedParetoCut_le_expectedCostToGo`,
  `sddipStrengthenedIndepMWCut_le_expectedCostToGo`,
  `sddipStrengthenedParetoCut_sub_paretoOptimalCut`,
  `paretoOptimalCut_lt_strengthenedParetoCut_iff`, and
  `strengthenedParetoCut_eq_paretoOptimalCut_of_intOpt`.
- **LP relaxation of DSMMCP child subproblems & 2-stage witnesses**:
  `LPNodeLocalDecision`, `DSMMCPParams.IsLPChildStepFeasible`,
  `DSMMCPParams.lpCopyChildFeasibleSet`, `embedIntToLP`, `strictDominanceDSMMCPParams`,
  `strictDominanceDSMMCP_pareto_lt_strengthened`, `altOptimaDSMMCPParams`, and
  `altOptimaDSMMCP_fractional_and_equal_cuts`.

## Source correspondence

- **Section 4.2.2 (, eqs. 23–24, lines 857–895)**: classical Benders, strengthened
  Benders, integer optimality, and Lagrangian cuts with binary-state zero duality gap.
- **Section 4.3.1 (, eqs. 27–30, Proposition 4.1 ) &
  Appendix H.2**: core-point evolution, Pareto-optimal
  and independent Magnanti–Wong cuts, strengthened dominance, vertical-shift identity, and strict
  dominance characterization.

## Formalization Notes

- **Appendix H.2, Remark `[Strict dominance]` (p. 45, lines 2309–2316) of `arXiv:2601.11107v1`**:
  The remark states that strict dominance $\eta_\nu^k + (\alpha_\nu^k)^\top Y^{\circ k}_n >
  \rho_\nu^k$ holds whenever the LP relaxation produces fractional values of $Y_\nu$ for at least
  one child node. When the LP relaxation admits both a fractional optimal solution and an integer
  optimal solution in the mixed-integer feasible set, the LP and MIP Lagrangian minimums coincide
  and the two cuts are equal (`strengthenedParetoCut_eq_paretoOptimalCut_of_intOpt`,
  `altOptimaDSMMCP_fractional_and_equal_cuts`). The exact strict-dominance condition is proved in
  `paretoOptimalCut_lt_strengthenedParetoCut_iff`.
-/

namespace Papers.arxiv_2601_11107

open Optimization
open PaperLib.Optimization (weightedRecourse)
open scoped Matrix

@[expose] public section

/-! ### 1. Child-weighted aggregation bridge (`P.tree.children n` vs. `weightedRecourse`) -/

section ChildAggregation

variable {T : ℕ} {Node X : Type*} [NeZero T] [Fintype Node]

/-- Summing `tree.transProb n ν * h ν` over `ν ∈ tree.children n` equals the sum over all `Node`. -/
@[simp]
theorem sum_children_transProb_mul_eq_sum_univ
    (tree : ScenarioTree T Node) (n : Node) (h : Node → ℝ) :
    (∑ ν ∈ tree.children n, tree.transProb n ν * h ν) = ∑ ν : Node, tree.transProb n ν * h ν := by
  refine Finset.sum_subset (Finset.subset_univ _) fun ν _ hnot ↦ ?_
  rw [tree.mem_children_iff] at hnot
  rw [tree.transProb_eq_zero_of_not_child n ν hnot, zero_mul]

/-- Child-sum aggregation over `tree.children n` equals
`Optimization.weightedRecourse (tree.transProb n) g y`. -/
theorem sum_children_transProb_eq_weightedRecourse
    (tree : ScenarioTree T Node) (n : Node) (g : Node → X → ℝ) (y : X) :
    (∑ ν ∈ tree.children n, tree.transProb n ν * g ν y) =
      weightedRecourse (tree.transProb n) g y := by
  rw [sum_children_transProb_mul_eq_sum_univ]; rfl

end ChildAggregation

/-! ### 2. Classical SDDiP backward-pass cuts (Section 4.2.2, eqs. 23–24 & lines 879–895) -/

section ClassicalCuts

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- `P.expectedCostToGo w n` expressed as `Optimization.weightedRecourse` over `P.dpNodeVal w`. -/
theorem DSMMCPParams.expectedCostToGo_eq_weightedRecourse
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (y : NodeState Facility Level) :
    P.expectedCostToGo w n y = weightedRecourse (P.tree.transProb n) (P.dpNodeVal w) y := by
  rw [DSMMCPParams.expectedCostToGo_def, sum_children_transProb_eq_weightedRecourse]

/-- When `phi` underestimates `P.expectedCostToGo w ν` on valid binary states,
`P.forwardChildSubproblemVal w ν phi y ≤ P.dpNodeVal w ν y` at every valid parent state `y`. -/
theorem DSMMCPParams.forwardChildSubproblemVal_le_dpNodeVal
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} {ν : Node} (hwν : 0 ≤ w (P.tree.stage ν))
    {phi : NodeState Facility Level → ℝ}
    (hPhi : ∀ z, IsValidParentState P z → phi z ≤ P.expectedCostToGo w ν z)
    {y : NodeState Facility Level} (hy : IsValidParentState P y) :
    P.forwardChildSubproblemVal w ν phi y ≤ P.dpNodeVal w ν y := by
  rw [DSMMCPParams.forwardChildSubproblemVal_def, copySubproblemVal_apply, P.dpNodeVal_eq]
  have hFiber : {loc | (loc, y) ∈ P.copyChildFeasibleSet w ν} =
      {loc | P.IsChildStepFeasible w ν y loc} := by
    ext loc; exact P.copyChildFeasibleSet_fiber_iff w ν hy.y_binary.isUnitIntervalVec loc
  rw [hFiber]
  obtain ⟨B, hB⟩ := exists_lowerBound_isBinaryVec phi
  have hBdd : BddBelow ((fun loc ↦ nodeStepCost P ν loc + phi loc.Y) ''
      {loc | P.IsChildStepFeasible w ν y loc}) :=
    ⟨nodeStepCostLowerBound P ν + B, by
      rintro _ ⟨loc, hloc, rfl⟩
      exact add_le_add (nodeStepCostLowerBound_le P hCost ν hloc.y_binary.isUnitIntervalVec
        hloc.x_nonneg hloc.r_nonneg) (hB loc.Y hloc.y_binary)⟩
  refine le_csInf ((P.childStepFeasible_nonempty hCov hwν hy).image _) ?_
  rintro _ ⟨loc, hloc, rfl⟩
  exact (csInf_le hBdd ⟨loc, hloc, rfl⟩).trans
    (add_le_add le_rfl (hPhi loc.Y hloc.isValidParentState))

/-- Classical SDDiP Benders cut $\sum_{\nu \in \mathcal{C}(n)} p_{n\nu} (\gamma_\nu + \pi_\nu^\top
(y - \hat{y}))$ (Section 4.2.2, eq. 23). -/
noncomputable def sddipBendersCut (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (gamma : Node → ℝ) (pi : Node → NodeState Facility Level)
    (yHat y : NodeState Facility Level) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * coreAffineCut (gamma ν) (pi ν) yHat y

theorem sddipBendersCut_def (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (gamma : Node → ℝ) (pi : Node → NodeState Facility Level)
    (yHat y : NodeState Facility Level) :
    sddipBendersCut P n gamma pi yHat y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * coreAffineCut (gamma ν) (pi ν) yHat y := rfl

/-- At `y = yHat`, `sddipBendersCut` evaluates to the child-weighted LP value. -/
theorem sddipBendersCut_self (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (gamma : Node → ℝ) (pi : Node → NodeState Facility Level) (yHat : NodeState Facility Level) :
    sddipBendersCut P n gamma pi yHat yHat =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * gamma ν := by
  rw [sddipBendersCut_def]; refine Finset.sum_congr rfl fun ν _ ↦ by rw [coreAffineCut_self]

/-- Validity of `sddipBendersCut` (eq. 23) under child-wise subgradient lower bounds against
`P.dpNodeVal w ν y`. -/
theorem sddipBendersCut_valid (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ) (n : Node) {gamma : Node → ℝ} {pi : Node → NodeState Facility Level}
    {yHat y : NodeState Facility Level}
    (hChild : ∀ ν ∈ P.tree.children n,
      coreAffineCut (gamma ν) (pi ν) yHat y ≤ P.dpNodeVal w ν y) :
    sddipBendersCut P n gamma pi yHat y ≤ P.expectedCostToGo w n y := by
  rw [sddipBendersCut_def, DSMMCPParams.expectedCostToGo_def]
  exact Finset.sum_le_sum fun ν hν ↦
    mul_le_mul_of_nonneg_left (hChild ν hν) (P.tree.transProb_nonneg n ν)

/-- Copy-variable Lagrangian relaxation optimal value $\eta_\nu$ at child node `ν` under multiplier
`pi` and surrogate `phi` (Section 4.2.2, line 874). -/
noncomputable def DSMMCPParams.childLagrangianVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (ν : Node)
    (phi : NodeState Facility Level → ℝ) (pi : NodeState Facility Level) : ℝ :=
  copyLagrangianVal (P.copyChildFeasibleSet w ν) (fun loc ↦ nodeStepCost P ν loc + phi loc.Y) pi

theorem DSMMCPParams.childLagrangianVal_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (ν : Node)
    (phi : NodeState Facility Level → ℝ) (pi : NodeState Facility Level) :
    P.childLagrangianVal w ν phi pi =
      copyLagrangianVal (P.copyChildFeasibleSet w ν)
        (fun loc ↦ nodeStepCost P ν loc + phi loc.Y) pi := rfl

private theorem dotProduct_le_sum_abs_of_unitInterval
    (pi yP : NodeState Facility Level) (hyP : IsUnitIntervalVec yP) :
    pi ⬝ᵥ yP ≤ ∑ idx : StateIdx Facility Level, |pi idx| := by
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  obtain ⟨h0, h1⟩ := hyP idx
  by_cases hpi : 0 ≤ pi idx
  · rw [abs_of_nonneg hpi]; nlinarith
  · push Not at hpi; linarith [mul_nonpos_of_nonpos_of_nonneg hpi.le h0, abs_nonneg (pi idx)]

/-- Under `HasNonnegVariableCosts`, the Lagrangian objective on `P.copyChildFeasibleSet w ν` is
bounded below for every multiplier `pi` and surrogate `phi`. -/
theorem DSMMCPParams.bddBelow_childLagrangianObj
    (P : DSMMCPParams T Node DemandLoc Facility Level) (hCost : P.HasNonnegVariableCosts)
    (w : Fin T → ℝ) (ν : Node) (phi : NodeState Facility Level → ℝ)
    (pi : NodeState Facility Level) :
    BddBelow ((fun p : NodeLocalDecision DemandLoc Facility Level × NodeState Facility Level ↦
      (nodeStepCost P ν p.1 + phi p.1.Y) - pi ⬝ᵥ p.2) '' P.copyChildFeasibleSet w ν) := by
  obtain ⟨B, hB⟩ := exists_lowerBound_isBinaryVec phi
  refine ⟨nodeStepCostLowerBound P ν + B - ∑ idx : StateIdx Facility Level, |pi idx|, ?_⟩
  rintro _ ⟨⟨loc, yP⟩, ⟨hyP, hloc⟩, rfl⟩
  linarith [nodeStepCostLowerBound_le P hCost ν hloc.y_binary.isUnitIntervalVec
    hloc.x_nonneg hloc.r_nonneg, hB loc.Y hloc.y_binary,
    dotProduct_le_sum_abs_of_unitInterval pi yP hyP]

/-- Strengthened SDDiP Benders cut $\sum_{\nu \in \mathcal{C}(n)} p_{n\nu} (\eta_\nu + \pi_\nu^\top
y)$ (Section 4.2.2, eq. 24). -/
noncomputable def sddipStrengthenedBendersCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (eta : Node → ℝ) (pi : Node → NodeState Facility Level) (y : NodeState Facility Level) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * strengthenedAffineCut (eta ν) (pi ν) y

theorem sddipStrengthenedBendersCut_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (eta : Node → ℝ) (pi : Node → NodeState Facility Level) (y : NodeState Facility Level) :
    sddipStrengthenedBendersCut P n eta pi y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * strengthenedAffineCut (eta ν) (pi ν) y := rfl

/-- Global Benders validity of `sddipStrengthenedBendersCut` (eq. 24) when `phi ν ≤
P.expectedCostToGo w ν` and `eta ν = P.childLagrangianVal w ν (phi ν) (pi ν)`. -/
theorem sddipStrengthenedBendersCut_le_expectedCostToGo
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) (n : Node)
    {phi : Node → NodeState Facility Level → ℝ}
    {eta : Node → ℝ} {pi : Node → NodeState Facility Level}
    (hPhi : ∀ ν ∈ P.tree.children n, phi ν ≤ P.expectedCostToGo w ν)
    (hEta : ∀ ν ∈ P.tree.children n, eta ν = P.childLagrangianVal w ν (phi ν) (pi ν))
    {y : NodeState Facility Level} (hy : IsValidParentState P y) :
    sddipStrengthenedBendersCut P n eta pi y ≤ P.expectedCostToGo w n y := by
  rw [sddipStrengthenedBendersCut_def, DSMMCPParams.expectedCostToGo_def]
  refine Finset.sum_le_sum fun ν hν ↦ mul_le_mul_of_nonneg_left ?_ (P.tree.transProb_nonneg n ν)
  rw [hEta ν hν, DSMMCPParams.childLagrangianVal_def]
  obtain ⟨loc₀, hloc₀⟩ := P.childStepFeasible_nonempty hCov (hw (P.tree.stage ν)) hy
  have hNe : {loc | (loc, y) ∈ P.copyChildFeasibleSet w ν}.Nonempty :=
    ⟨loc₀, hy.y_binary.isUnitIntervalVec, hloc₀⟩
  have hLagLe := strengthenedAffineCut_le_copySubproblemVal
    (f := fun loc ↦ nodeStepCost P ν loc + phi ν loc.Y)
    (P.bddBelow_childLagrangianObj hCost w ν (phi ν) (pi ν)) hNe
  rw [← DSMMCPParams.forwardChildSubproblemVal_def] at hLagLe
  exact hLagLe.trans (P.forwardChildSubproblemVal_le_dpNodeVal hCov hCost
    (hw (P.tree.stage ν)) (fun z _ ↦ hPhi ν hν z) hy)

/-- Dominance of `sddipStrengthenedBendersCut` over `sddipBendersCut` when
`gamma ν - pi ν ⬝ᵥ yHat ≤ eta ν` for all `ν ∈ P.tree.children n`. -/
theorem sddipBendersCut_le_sddipStrengthenedBendersCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {gamma eta : Node → ℝ} {pi : Node → NodeState Facility Level} {yHat : NodeState Facility Level}
    (hDom : ∀ ν ∈ P.tree.children n, gamma ν - pi ν ⬝ᵥ yHat ≤ eta ν)
    (y : NodeState Facility Level) :
    sddipBendersCut P n gamma pi yHat y ≤ sddipStrengthenedBendersCut P n eta pi y := by
  rw [sddipBendersCut_def, sddipStrengthenedBendersCut_def]
  refine Finset.sum_le_sum fun ν hν ↦ mul_le_mul_of_nonneg_left ?_ (P.tree.transProb_nonneg n ν)
  linarith [strengthenedAffineCut_sub_coreAffineCut (eta ν) (gamma ν) (pi ν) yHat y, hDom ν hν]

/-- Child-weighted subproblem value $\bar{\gamma}_n = \sum_{\nu \in \mathcal{C}(n)} p_{n\nu}
\gamma_\nu$ (Section 4.2.2, line 885). -/
noncomputable def childWeightedVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node) (gamma : Node → ℝ) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * gamma ν

/-- SDDiP integer optimality cut formulated via the paper's exact double sum over `(j, l₁, l₂)`
(Section 4.2.2, lines 879–885). -/
noncomputable def sddipIntegerOptimalityCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (gamma : Node → ℝ) (L : ℝ) (yHat y : NodeState Facility Level) : ℝ :=
  let gammaBar := childWeightedVal P n gamma
  gammaBar + (gammaBar - L) *
    ((∑ p : StateIdx Facility Level, (yHat p - 1) * y p) +
      (∑ p : StateIdx Facility Level, (y p - 1) * yHat p))

theorem sddipIntegerOptimalityCut_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (gamma : Node → ℝ) (L : ℝ) (yHat y : NodeState Facility Level) :
    sddipIntegerOptimalityCut P n gamma L yHat y =
      childWeightedVal P n gamma + (childWeightedVal P n gamma - L) *
        ((∑ p : StateIdx Facility Level, (yHat p - 1) * y p) +
          (∑ p : StateIdx Facility Level, (y p - 1) * yHat p)) := rfl

/-- Exact equivalence between `sddipIntegerOptimalityCut` and `Optimization.integerOptimalityCut`
for binary trial state `IsBinaryVec yHat`. -/
theorem sddipIntegerOptimalityCut_eq_integerOptimalityCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (gamma : Node → ℝ) (L : ℝ) {yHat : NodeState Facility Level}
    (hyHat : IsBinaryVec yHat) (y : NodeState Facility Level) :
    sddipIntegerOptimalityCut P n gamma L yHat y =
      integerOptimalityCut yHat (childWeightedVal P n gamma) L y := by
  rw [sddipIntegerOptimalityCut_def, integerOptimalityCut_apply, binaryHammingDist_apply]
  have hSum : (∑ p : StateIdx Facility Level, (yHat p - 1) * y p) +
      (∑ p : StateIdx Facility Level, (y p - 1) * yHat p) =
      -(∑ p : StateIdx Facility Level,
          @ite ℝ (yHat p = 1) (Classical.propDecidable _) (1 - y p) (y p)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases (isBinary_iff _).mp (hyHat p) with h | h <;> simp [h]
  rw [hSum]; ring

/-- At a binary trial state `yHat`, `sddipIntegerOptimalityCut` equals `childWeightedVal P n gamma`.
-/
theorem sddipIntegerOptimalityCut_self
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (gamma : Node → ℝ) (L : ℝ) {yHat : NodeState Facility Level} (hyHat : IsBinaryVec yHat) :
    sddipIntegerOptimalityCut P n gamma L yHat yHat = childWeightedVal P n gamma := by
  rw [sddipIntegerOptimalityCut_eq_integerOptimalityCut P n gamma L hyHat,
    integerOptimalityCut_self hyHat]

/-- At any binary `y ≠ yHat`, `sddipIntegerOptimalityCut ≤ L` whenever `L ≤ childWeightedVal`. -/
theorem sddipIntegerOptimalityCut_le_of_ne
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {gamma : Node → ℝ} {L : ℝ} {yHat y : NodeState Facility Level}
    (hyHat : IsBinaryVec yHat) (hy : IsBinaryVec y) (hne : y ≠ yHat)
    (hL : L ≤ childWeightedVal P n gamma) :
    sddipIntegerOptimalityCut P n gamma L yHat y ≤ L := by
  rw [sddipIntegerOptimalityCut_eq_integerOptimalityCut P n gamma L hyHat]
  exact integerOptimalityCut_le_of_ne hyHat hy hne hL

/-- Validity of `sddipIntegerOptimalityCut` against `P.expectedCostToGo w n y` on valid binary
parent states `IsValidParentState P y`. -/
theorem sddipIntegerOptimalityCut_le_expectedCostToGo
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    {gamma : Node → ℝ} {L : ℝ} {yHat y : NodeState Facility Level}
    (hyHat : IsBinaryVec yHat) (hy : IsValidParentState P y)
    (hLBar : L ≤ childWeightedVal P n gamma) (hLy : L ≤ P.expectedCostToGo w n y)
    (hGamma : ∀ ν ∈ P.tree.children n, gamma ν ≤ P.dpNodeVal w ν yHat) :
    sddipIntegerOptimalityCut P n gamma L yHat y ≤ P.expectedCostToGo w n y := by
  by_cases hEq : y = yHat
  · subst hEq
    rw [sddipIntegerOptimalityCut_self P n gamma L hyHat, childWeightedVal,
      DSMMCPParams.expectedCostToGo_def]
    exact Finset.sum_le_sum fun ν hν ↦
      mul_le_mul_of_nonneg_left (hGamma ν hν) (P.tree.transProb_nonneg n ν)
  · exact (sddipIntegerOptimalityCut_le_of_ne P n hyHat hy.y_binary hEq hLBar).trans hLy

/-- Binary-copy child feasible set `{p ∈ P.copyChildFeasibleSet w ν | IsBinaryVec p.2}`. -/
def DSMMCPParams.binaryCopyChildFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (ν : Node) :
    Set (NodeLocalDecision DemandLoc Facility Level × NodeState Facility Level) :=
  {p ∈ P.copyChildFeasibleSet w ν | IsBinaryVec p.2}

/-- Binary-copy Lagrangian relaxation value at child node `ν` under multiplier `lam`. -/
noncomputable def DSMMCPParams.binaryChildLagrangianVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (ν : Node)
    (phi : NodeState Facility Level → ℝ) (lam : NodeState Facility Level) : ℝ :=
  copyLagrangianVal (P.binaryCopyChildFeasibleSet w ν)
    (fun loc ↦ nodeStepCost P ν loc + phi loc.Y) lam

theorem DSMMCPParams.binaryChildLagrangianVal_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (ν : Node)
    (phi : NodeState Facility Level → ℝ) (lam : NodeState Facility Level) :
    P.binaryChildLagrangianVal w ν phi lam =
      copyLagrangianVal (P.binaryCopyChildFeasibleSet w ν)
        (fun loc ↦ nodeStepCost P ν loc + phi loc.Y) lam := rfl

/-- SDDiP Lagrangian cut $\sum_{\nu \in \mathcal{C}(n)} p_{n\nu} (\delta_\nu + \lambda_\nu^\top y)$
(Section 4.2.2, lines 888–895). -/
noncomputable def sddipLagrangianCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (delta : Node → ℝ) (lam : Node → NodeState Facility Level) (y : NodeState Facility Level) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * strengthenedAffineCut (delta ν) (lam ν) y

theorem sddipLagrangianCut_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (delta : Node → ℝ) (lam : Node → NodeState Facility Level) (y : NodeState Facility Level) :
    sddipLagrangianCut P n delta lam y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * strengthenedAffineCut (delta ν) (lam ν) y :=
  rfl

/-- Global validity of `sddipLagrangianCut` on all valid binary parent states `y`. -/
theorem sddipLagrangianCut_le_expectedCostToGo
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) (n : Node)
    {phi : Node → NodeState Facility Level → ℝ}
    {delta : Node → ℝ} {lam : Node → NodeState Facility Level}
    (hPhi : ∀ ν ∈ P.tree.children n, ∀ z, IsValidParentState P z →
      phi ν z ≤ P.expectedCostToGo w ν z)
    (hDelta : ∀ ν ∈ P.tree.children n, delta ν ≤ P.binaryChildLagrangianVal w ν (phi ν) (lam ν))
    {y : NodeState Facility Level} (hy : IsValidParentState P y) :
    sddipLagrangianCut P n delta lam y ≤ P.expectedCostToGo w n y := by
  rw [sddipLagrangianCut_def, DSMMCPParams.expectedCostToGo_def]
  refine Finset.sum_le_sum fun ν hν ↦ mul_le_mul_of_nonneg_left ?_ (P.tree.transProb_nonneg n ν)
  have hBddBin : BddBelow
      ((fun p : NodeLocalDecision DemandLoc Facility Level × NodeState Facility Level ↦
        (nodeStepCost P ν p.1 + phi ν p.1.Y) - lam ν ⬝ᵥ p.2) ''
        P.binaryCopyChildFeasibleSet w ν) :=
    (P.bddBelow_childLagrangianObj hCost w ν (phi ν) (lam ν)).mono
      (Set.image_mono fun _ hp ↦ hp.1)
  obtain ⟨loc₀, hloc₀⟩ := P.childStepFeasible_nonempty hCov (hw (P.tree.stage ν)) hy
  have hNeBin : {loc | (loc, y) ∈ P.binaryCopyChildFeasibleSet w ν}.Nonempty :=
    ⟨loc₀, ⟨hy.y_binary.isUnitIntervalVec, hloc₀⟩, hy.y_binary⟩
  have hFiberEq : copySubproblemVal (P.binaryCopyChildFeasibleSet w ν)
      (fun loc ↦ nodeStepCost P ν loc + phi ν loc.Y) y =
      P.forwardChildSubproblemVal w ν (phi ν) y := by
    rw [copySubproblemVal_apply, DSMMCPParams.forwardChildSubproblemVal_def,
      copySubproblemVal_apply]
    congr 2; ext loc; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy.y_binary⟩⟩
  have hMono : strengthenedAffineCut (delta ν) (lam ν) y ≤
      strengthenedAffineCut (P.binaryChildLagrangianVal w ν (phi ν) (lam ν)) (lam ν) y := by
    rw [strengthenedAffineCut_apply, strengthenedAffineCut_apply]; linarith [hDelta ν hν]
  have hWeak := strengthenedAffineCut_le_copySubproblemVal
    (f := fun loc ↦ nodeStepCost P ν loc + phi ν loc.Y) hBddBin hNeBin
  rw [← DSMMCPParams.binaryChildLagrangianVal_def, hFiberEq] at hWeak
  exact (hMono.trans hWeak).trans
    (P.forwardChildSubproblemVal_le_dpNodeVal hCov hCost (hw (P.tree.stage ν)) (hPhi ν hν) hy)

/-- Single-child binary-state Lagrangian tightness (Section 4.2.2, line 895; Zou–Ahmed–Sun 2019). -/
theorem exists_tight_childLagrangianCut
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} {ν : Node} (hwν : 0 ≤ w (P.tree.stage ν))
    (phi : NodeState Facility Level → ℝ)
    {yHat : NodeState Facility Level} (hyHat : IsValidParentState P yHat) :
    ∃ lam : NodeState Facility Level,
      strengthenedAffineCut (P.binaryChildLagrangianVal w ν phi lam) lam yHat =
        P.forwardChildSubproblemVal w ν phi yHat := by
  obtain ⟨B, hB⟩ := exists_lowerBound_isBinaryVec phi
  obtain ⟨loc₀, hloc₀⟩ := P.childStepFeasible_nonempty hCov hwν hyHat
  have hNe : {loc | (loc, yHat) ∈ P.binaryCopyChildFeasibleSet w ν}.Nonempty :=
    ⟨loc₀, ⟨hyHat.y_binary.isUnitIntervalVec, hloc₀⟩, hyHat.y_binary⟩
  have hL : ∀ p ∈ P.binaryCopyChildFeasibleSet w ν,
      nodeStepCostLowerBound P ν + B ≤ nodeStepCost P ν p.1 + phi p.1.Y := by
    rintro ⟨loc, _⟩ ⟨⟨_, hloc⟩, _⟩
    exact add_le_add (nodeStepCostLowerBound_le P hCost ν hloc.y_binary.isUnitIntervalVec
      hloc.x_nonneg hloc.r_nonneg) (hB loc.Y hloc.y_binary)
  obtain ⟨_, lam, hExact⟩ := exists_multiplier_binaryCopy_exact
    (F := P.binaryCopyChildFeasibleSet w ν)
    (f := fun loc ↦ nodeStepCost P ν loc + phi loc.Y) (fun _ hp ↦ hp.2) hyHat.y_binary hNe hL
  have hSubEq : copySubproblemVal (P.binaryCopyChildFeasibleSet w ν)
      (fun loc ↦ nodeStepCost P ν loc + phi loc.Y) yHat =
      P.forwardChildSubproblemVal w ν phi yHat := by
    rw [copySubproblemVal_apply, DSMMCPParams.forwardChildSubproblemVal_def,
      copySubproblemVal_apply]
    congr 2; ext loc; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hyHat.y_binary⟩⟩
  exact ⟨lam, by rw [DSMMCPParams.binaryChildLagrangianVal_def, hExact, hSubEq]⟩

/-- Zero Lagrangian duality gap at binary parent states `IsValidParentState P yHat` (Section 4.2.2,
line 895): there exist multipliers achieving `sddipLagrangianCut ... yHat =
P.expectedCostToGo w n yHat` while globally underestimating `P.expectedCostToGo w n` on all valid
binary states. -/
theorem exists_tight_sddipLagrangianCut
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) (n : Node)
    {yHat : NodeState Facility Level} (hyHat : IsValidParentState P yHat) :
    ∃ (delta : Node → ℝ) (lam : Node → NodeState Facility Level),
      (∀ y, IsValidParentState P y →
        sddipLagrangianCut P n delta lam y ≤ P.expectedCostToGo w n y) ∧
      sddipLagrangianCut P n delta lam yHat = P.expectedCostToGo w n yHat := by
  classical
  have hExChild : ∀ ν : Node, ∃ lamν : NodeState Facility Level,
      strengthenedAffineCut
          (P.binaryChildLagrangianVal w ν (P.expectedCostToGo w ν) lamν) lamν yHat =
        P.dpNodeVal w ν yHat := fun ν ↦ by
    obtain ⟨lamν, hlamν⟩ := exists_tight_childLagrangianCut P hCov hCost
      (hw (P.tree.stage ν)) (P.expectedCostToGo w ν) hyHat
    rw [P.forwardChildSubproblemVal_eq_dpNodeVal w ν hyHat.y_binary.isUnitIntervalVec] at hlamν
    exact ⟨lamν, hlamν⟩
  let lam : Node → NodeState Facility Level := fun ν ↦ (hExChild ν).choose
  let delta : Node → ℝ :=
    fun ν ↦ P.binaryChildLagrangianVal w ν (P.expectedCostToGo w ν) (lam ν)
  refine ⟨delta, lam, fun y hy ↦ sddipLagrangianCut_le_expectedCostToGo P hCov hCost hw n
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hy, ?_⟩
  rw [sddipLagrangianCut_def, DSMMCPParams.expectedCostToGo_def]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [(hExChild ν).choose_spec]

/-- Rational polyhedral mixed-integer continuous-copy Lagrangian tightness bridge via
`Optimization.exists_multiplier_mixedIntCopy_exact`. -/
theorem exists_tight_sddipLagrangianCut_rationalMIP {Var : Type*} [Fintype Var]
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {J : Node → Set (Var ⊕ StateIdx Facility Level)}
    {Q : Node → Set ((Var ⊕ StateIdx Facility Level) → ℝ)}
    {c : Node → Var → ℝ} {yHat : NodeState Facility Level} (hyHat : IsBinaryVec yHat)
    (hRat : ∀ ν ∈ P.tree.children n,
      TauCeti.IsRationalPolyhedron
        (Pi.isIntegralLatticeInt (Var ⊕ StateIdx Facility Level)) (Q ν))
    (hUnit : ∀ ν ∈ P.tree.children n, ∀ z ∈ Q ν ∩ mixedIntPoints (J ν),
      IsUnitIntervalVec (z ∘ Sum.inr))
    (hBdd : ∀ ν ∈ P.tree.children n,
      BddBelow ((fun z : (Var ⊕ StateIdx Facility Level) → ℝ ↦ c ν ⬝ᵥ (z ∘ Sum.inl)) ''
        (Q ν ∩ mixedIntPoints (J ν))))
    (hNe : ∀ ν ∈ P.tree.children n,
      {x : Var → ℝ | Sum.elim x yHat ∈ Q ν ∩ mixedIntPoints (J ν)}.Nonempty) :
    let F : Node → Set ((Var → ℝ) × NodeState Facility Level) :=
      fun ν ↦ {p | Sum.elim p.1 p.2 ∈ Q ν ∩ mixedIntPoints (J ν)}
    ∃ (delta : Node → ℝ) (lam : Node → NodeState Facility Level),
      (∀ y : NodeState Facility Level,
        (∀ ν ∈ P.tree.children n, {x : Var → ℝ | (x, y) ∈ F ν}.Nonempty) →
        sddipLagrangianCut P n delta lam y ≤
          ∑ ν ∈ P.tree.children n, P.tree.transProb n ν *
            copySubproblemVal (F ν) (fun x ↦ c ν ⬝ᵥ x) y) ∧
      sddipLagrangianCut P n delta lam yHat =
        ∑ ν ∈ P.tree.children n, P.tree.transProb n ν *
          copySubproblemVal (F ν) (fun x ↦ c ν ⬝ᵥ x) yHat := by
  classical
  intro F
  let lam : Node → NodeState Facility Level := fun ν ↦
    if hν : ν ∈ P.tree.children n then
      (exists_multiplier_mixedIntCopy_exact (hRat ν hν) (hUnit ν hν) (hBdd ν hν) hyHat
        (hNe ν hν)).choose
    else 0
  let delta : Node → ℝ := fun ν ↦ copyLagrangianVal (F ν) (fun x ↦ c ν ⬝ᵥ x) (lam ν)
  refine ⟨delta, lam, fun y hyFeas ↦ ?_, ?_⟩
  · rw [sddipLagrangianCut_def]
    refine Finset.sum_le_sum fun ν hν ↦ mul_le_mul_of_nonneg_left ?_ (P.tree.transProb_nonneg n ν)
    obtain ⟨B, hB⟩ := hBdd ν hν
    have hBddLag : BddBelow
        ((fun p : (Var → ℝ) × NodeState Facility Level ↦ c ν ⬝ᵥ p.1 - lam ν ⬝ᵥ p.2) '' F ν) := by
      refine ⟨B - ∑ idx : StateIdx Facility Level, |lam ν idx|, ?_⟩
      rintro _ ⟨⟨x, yP⟩, hp, rfl⟩; dsimp only
      have hx : B ≤ c ν ⬝ᵥ x := hB ⟨Sum.elim x yP, hp, rfl⟩
      have hyP : IsUnitIntervalVec yP := hUnit ν hν (Sum.elim x yP) hp
      linarith [dotProduct_le_sum_abs_of_unitInterval (lam ν) yP hyP]
    exact strengthenedAffineCut_le_copySubproblemVal (f := fun x ↦ c ν ⬝ᵥ x) hBddLag (hyFeas ν hν)
  · rw [sddipLagrangianCut_def]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hlamEq : lam ν =
        (exists_multiplier_mixedIntCopy_exact (hRat ν hν) (hUnit ν hν) (hBdd ν hν) hyHat
          (hNe ν hν)).choose := dite_eq_left_of_eq_true (eq_true hν)
    have hSpec := (exists_multiplier_mixedIntCopy_exact (hRat ν hν) (hUnit ν hν) (hBdd ν hν)
      hyHat (hNe ν hν)).choose_spec
    change P.tree.transProb n ν *
        strengthenedAffineCut (copyLagrangianVal (F ν) (fun x ↦ c ν ⬝ᵥ x) (lam ν)) (lam ν) yHat = _
    rw [hlamEq, hSpec]

end ClassicalCuts

/-! ### 3. Stage–node core-point evolution (Section 4.3.1, line 903) -/

section CorePointEvolution

variable {Facility Level : Type*}

/-- Stage–node Papadakos core-point evolution: initializes to `yHat` when `none`, and updates via
`Optimization.corePointUpdate lam yOld yHat` when `some yOld` (Section 4.3.1, line 903). -/
def updateNodeCorePoint (lam : ℝ) (coreOpt : Option (NodeState Facility Level))
    (yHat : NodeState Facility Level) : NodeState Facility Level :=
  match coreOpt with
  | none => yHat
  | some yOld => corePointUpdate lam yOld yHat

@[simp, grind =]
theorem updateNodeCorePoint_none (lam : ℝ) (yHat : NodeState Facility Level) :
    updateNodeCorePoint lam none yHat = yHat := rfl

@[simp, grind =]
theorem updateNodeCorePoint_some (lam : ℝ) (yOld yHat : NodeState Facility Level) :
    updateNodeCorePoint lam (some yOld) yHat = corePointUpdate lam yOld yHat := rfl

/-- For `0 ≤ lam ≤ 1`, `updateNodeCorePoint` preserves unit-hypercube bounds `IsUnitIntervalVec`. -/
theorem isUnitIntervalVec_updateNodeCorePoint
    {lam : ℝ} {coreOpt : Option (NodeState Facility Level)} {yHat : NodeState Facility Level}
    (hOld : ∀ yOld, coreOpt = some yOld → IsUnitIntervalVec yOld)
    (hyHat : IsUnitIntervalVec yHat) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsUnitIntervalVec (updateNodeCorePoint lam coreOpt yHat) := by
  cases coreOpt with
  | none => exact hyHat
  | some yOld => exact isUnitIntervalVec_corePointUpdate (hOld yOld rfl) hyHat hlam0 hlam1

/-- Midpoint update (`lam = 1 / 2`) preserves strict interiority in `(0, 1)^{J × L × L}` whenever
`coreOpt = some yOld` with `yOld p ∈ (0, 1)`. -/
theorem mem_Ioo_updateNodeCorePoint_half
    {coreOpt : Option (NodeState Facility Level)} {yOld yHat : NodeState Facility Level}
    (hCore : coreOpt = some yOld)
    (hyOld : ∀ p : StateIdx Facility Level, yOld p ∈ Set.Ioo (0 : ℝ) 1)
    (hyHat : IsUnitIntervalVec yHat) (p : StateIdx Facility Level) :
    updateNodeCorePoint (1 / 2) coreOpt yHat p ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [hCore, updateNodeCorePoint_some]; exact mem_Ioo_corePointUpdate_half hyOld hyHat p

end CorePointEvolution

/-! ### 4. Enhanced Magnanti–Wong cuts, Proposition 4.1, and Appendix H.2 (Section 4.3.1) -/

section EnhancedCutsAndDominance

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- SDDiP Pareto-optimal cut $\sum_{\nu \in \mathcal{C}(n)} p_{n\nu} (\rho_\nu + \alpha_\nu^\top
(y - y^{\circ}))$ (Section 4.3.1, eq. 27). -/
noncomputable def sddipParetoOptimalCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (rho : Node → ℝ) (alpha : Node → NodeState Facility Level)
    (yCore y : NodeState Facility Level) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * coreAffineCut (rho ν) (alpha ν) yCore y

theorem sddipParetoOptimalCut_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (rho : Node → ℝ) (alpha : Node → NodeState Facility Level)
    (yCore y : NodeState Facility Level) :
    sddipParetoOptimalCut P n rho alpha yCore y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * coreAffineCut (rho ν) (alpha ν) yCore y := rfl

/-- SDDiP independent Magnanti–Wong cut $\sum_{\nu \in \mathcal{C}(n)} p_{n\nu} (\zeta_\nu +
\beta_\nu^\top (y - y^{\circ}))$ (Section 4.3.1, eq. 28). -/
noncomputable def sddipIndepMagnantiWongCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (zeta : Node → ℝ) (beta : Node → NodeState Facility Level)
    (yCore y : NodeState Facility Level) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * coreAffineCut (zeta ν) (beta ν) yCore y

theorem sddipIndepMagnantiWongCut_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (zeta : Node → ℝ) (beta : Node → NodeState Facility Level)
    (yCore y : NodeState Facility Level) :
    sddipIndepMagnantiWongCut P n zeta beta yCore y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * coreAffineCut (zeta ν) (beta ν) yCore y := rfl

/-- Strengthened SDDiP Pareto-optimal cut $\sum_{\nu \in \mathcal{C}(n)} p_{n\nu} (\eta_\nu +
\alpha_\nu^\top y)$ (Section 4.3.1, eq. 29). -/
noncomputable def sddipStrengthenedParetoCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (eta : Node → ℝ) (alpha : Node → NodeState Facility Level) (y : NodeState Facility Level) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * strengthenedAffineCut (eta ν) (alpha ν) y

theorem sddipStrengthenedParetoCut_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (eta : Node → ℝ) (alpha : Node → NodeState Facility Level) (y : NodeState Facility Level) :
    sddipStrengthenedParetoCut P n eta alpha y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * strengthenedAffineCut (eta ν) (alpha ν) y :=
  rfl

/-- Strengthened SDDiP independent Magnanti–Wong cut $\sum_{\nu \in \mathcal{C}(n)} p_{n\nu}
(\eta_\nu + \beta_\nu^\top y)$ (Section 4.3.1, eq. 30). -/
noncomputable def sddipStrengthenedIndepMWCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (eta : Node → ℝ) (beta : Node → NodeState Facility Level) (y : NodeState Facility Level) : ℝ :=
  ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * strengthenedAffineCut (eta ν) (beta ν) y

theorem sddipStrengthenedIndepMWCut_def
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (eta : Node → ℝ) (beta : Node → NodeState Facility Level) (y : NodeState Facility Level) :
    sddipStrengthenedIndepMWCut P n eta beta y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * strengthenedAffineCut (eta ν) (beta ν) y :=
  rfl

/-- Appendix H.2 LP-Lagrangian identity (lines 2271–2279): for Magnanti–Wong dual optimal
`(pi, alpha, mu, nu)` tight at `(xHat, yHat) ∈ copyLPFeasibleSet A B b` with `sigma = c ⬝ᵥ xHat`,
`rho = copyLPDualObj b yCore pi alpha nu` equals `sigma + alpha ⬝ᵥ (yCore - yHat)` and
`copyLagrangianVal (copyLPFeasibleSet A B b) (fun x ↦ c ⬝ᵥ x) alpha + alpha ⬝ᵥ yCore`. -/
theorem magnantiWong_rho_eq_shift_and_lagrangian {Row Col : Type*} [Fintype Row] [Fintype Col]
    {A : Matrix Row Col ℝ} {B : Matrix Row (StateIdx Facility Level) ℝ}
    {b : Row → ℝ} {c xHat : Col → ℝ} {yHat yCore : NodeState Facility Level}
    {sigma : ℝ} {pi : Row → ℝ} {alpha mu nu : NodeState Facility Level}
    (hMW : IsMagnantiWongDualOptimal A B b c yHat yCore sigma pi alpha mu nu)
    (hPrimal : (xHat, yHat) ∈ copyLPFeasibleSet A B b) (hSigma : sigma = c ⬝ᵥ xHat) :
    let rho := copyLPDualObj b yCore pi alpha nu
    rho = sigma + alpha ⬝ᵥ (yCore - yHat) ∧
      rho = copyLagrangianVal (copyLPFeasibleSet A B b) (fun x ↦ c ⬝ᵥ x) alpha +
        alpha ⬝ᵥ yCore := by
  obtain ⟨hDual, hAtHat, _⟩ := isMagnantiWongDualOptimal_iff.mp hMW
  refine ⟨?_, magnantiWong_eq_copyLagrangianVal hDual hPrimal (hAtHat.trans hSigma) yCore⟩
  rw [← hAtHat, copyLPDualObj_apply, copyLPDualObj_apply, dotProduct_sub,
    dotProduct_comm yCore alpha, dotProduct_comm yHat alpha]; ring

/-- Geometric vertical-shift identity (Appendix H.2, Remark `[Geometric insight]`, lines 2318–2327):
`sddipStrengthenedParetoCut` minus `sddipParetoOptimalCut` is a constant upward shift independent
of `y`. -/
theorem sddipStrengthenedParetoCut_sub_paretoOptimalCut
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (eta rho : Node → ℝ) (alpha : Node → NodeState Facility Level)
    (yCore y : NodeState Facility Level) :
    sddipStrengthenedParetoCut P n eta alpha y -
        sddipParetoOptimalCut P n rho alpha yCore y =
      ∑ ν ∈ P.tree.children n, P.tree.transProb n ν * ((eta ν + alpha ν ⬝ᵥ yCore) - rho ν) := by
  rw [sddipStrengthenedParetoCut_def, sddipParetoOptimalCut_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [← mul_sub, strengthenedAffineCut_sub_coreAffineCut]

/-- Child-wise intercept dominance implies global dominance of `sddipStrengthenedParetoCut`. -/
theorem paretoOptimalCut_le_strengthenedParetoCut_of_intercept
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {rho eta : Node → ℝ} {alpha : Node → NodeState Facility Level}
    {yCore : NodeState Facility Level}
    (hDom : ∀ ν ∈ P.tree.children n, rho ν - alpha ν ⬝ᵥ yCore ≤ eta ν)
    (y : NodeState Facility Level) :
    sddipParetoOptimalCut P n rho alpha yCore y ≤
      sddipStrengthenedParetoCut P n eta alpha y := by
  have hSub := sddipStrengthenedParetoCut_sub_paretoOptimalCut P n eta rho alpha yCore y
  have hNonneg : 0 ≤ ∑ ν ∈ P.tree.children n,
      P.tree.transProb n ν * ((eta ν + alpha ν ⬝ᵥ yCore) - rho ν) :=
    Finset.sum_nonneg fun ν hν ↦
      mul_nonneg (P.tree.transProb_nonneg n ν) (by linarith [hDom ν hν])
  linarith

/-- Proposition 4.1 (, general LP-relaxation subset form): whenever each
child MIP set `F_INT ν` is a nonempty subset of `F_LP ν`, `eta ν = copyLagrangianVal (F_INT ν) ...`,
and `rho ν ≤ copyLagrangianVal (F_LP ν) ... + alpha ν ⬝ᵥ yCore`, the strengthened Pareto-optimal
cut dominates the classical Pareto-optimal cut at every `y`. -/
theorem strengthenedParetoCut_ge_paretoOptimalCut {X : Type*}
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {F_INT F_LP : Node → Set (X × NodeState Facility Level)}
    {f : Node → X → ℝ} {rho eta : Node → ℝ} {alpha : Node → NodeState Facility Level}
    {yCore : NodeState Facility Level}
    (hSub : ∀ ν ∈ P.tree.children n, F_INT ν ⊆ F_LP ν)
    (hNe : ∀ ν ∈ P.tree.children n, (F_INT ν).Nonempty)
    (hBdd : ∀ ν ∈ P.tree.children n,
      BddBelow ((fun p : X × NodeState Facility Level ↦ f ν p.1 - alpha ν ⬝ᵥ p.2) '' F_LP ν))
    (hRho : ∀ ν ∈ P.tree.children n,
      rho ν ≤ copyLagrangianVal (F_LP ν) (f ν) (alpha ν) + alpha ν ⬝ᵥ yCore)
    (hEta : ∀ ν ∈ P.tree.children n, eta ν = copyLagrangianVal (F_INT ν) (f ν) (alpha ν))
    (y : NodeState Facility Level) :
    sddipParetoOptimalCut P n rho alpha yCore y ≤
      sddipStrengthenedParetoCut P n eta alpha y := by
  refine paretoOptimalCut_le_strengthenedParetoCut_of_intercept P n (fun ν hν ↦ ?_) y
  linarith [le_copyLagrangianVal_of_subset (hSub ν hν) (hNe ν hν) (hBdd ν hν),
    hRho ν hν, hEta ν hν]

/-- Proposition 4.1 (, explicit Magnanti–Wong dual matrix form). -/
theorem strengthenedParetoCut_ge_paretoOptimalCut_magnantiWong
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {A : Node → Matrix Row Col ℝ} {B : Node → Matrix Row (StateIdx Facility Level) ℝ}
    {b : Node → Row → ℝ} {c : Node → Col → ℝ}
    {yHat yCore : NodeState Facility Level} {sigma rho eta : Node → ℝ}
    {pi : Node → Row → ℝ} {alpha mu nu : Node → NodeState Facility Level}
    {F_INT : Node → Set ((Col → ℝ) × NodeState Facility Level)}
    (hMW : ∀ ν ∈ P.tree.children n,
      IsMagnantiWongDualOptimal (A ν) (B ν) (b ν) (c ν) yHat yCore (sigma ν)
        (pi ν) (alpha ν) (mu ν) (nu ν))
    (hSub : ∀ ν ∈ P.tree.children n, F_INT ν ⊆ copyLPFeasibleSet (A ν) (B ν) (b ν))
    (hNe : ∀ ν ∈ P.tree.children n, (F_INT ν).Nonempty)
    (hRho : ∀ ν ∈ P.tree.children n,
      rho ν = copyLPDualObj (b ν) yCore (pi ν) (alpha ν) (nu ν))
    (hEta : ∀ ν ∈ P.tree.children n,
      eta ν = copyLagrangianVal (F_INT ν) (fun x ↦ c ν ⬝ᵥ x) (alpha ν))
    (y : NodeState Facility Level) :
    sddipParetoOptimalCut P n rho alpha yCore y ≤
      sddipStrengthenedParetoCut P n eta alpha y := by
  refine paretoOptimalCut_le_strengthenedParetoCut_of_intercept P n (fun ν hν ↦ ?_) y
  have hDual := (isMagnantiWongDualOptimal_iff.mp (hMW ν hν)).1
  rw [hRho ν hν, hEta ν hν]
  exact (coreAffineCut_le_strengthenedAffineCut hDual (hSub ν hν) (hNe ν hν) yCore).1

/-- Dominance of `sddipStrengthenedIndepMWCut` over `sddipIndepMagnantiWongCut` (Section 4.3.1,
line 965). -/
theorem strengthenedIndepMWCut_ge_indepMagnantiWongCut {X : Type*}
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {F_INT F_LP : Node → Set (X × NodeState Facility Level)}
    {f : Node → X → ℝ} {zeta eta : Node → ℝ} {beta : Node → NodeState Facility Level}
    {yCore : NodeState Facility Level}
    (hSub : ∀ ν ∈ P.tree.children n, F_INT ν ⊆ F_LP ν)
    (hNe : ∀ ν ∈ P.tree.children n, (F_INT ν).Nonempty)
    (hBdd : ∀ ν ∈ P.tree.children n,
      BddBelow ((fun p : X × NodeState Facility Level ↦ f ν p.1 - beta ν ⬝ᵥ p.2) '' F_LP ν))
    (hZeta : ∀ ν ∈ P.tree.children n,
      zeta ν ≤ copyLagrangianVal (F_LP ν) (f ν) (beta ν) + beta ν ⬝ᵥ yCore)
    (hEta : ∀ ν ∈ P.tree.children n, eta ν = copyLagrangianVal (F_INT ν) (f ν) (beta ν))
    (y : NodeState Facility Level) :
    sddipIndepMagnantiWongCut P n zeta beta yCore y ≤
      sddipStrengthenedIndepMWCut P n eta beta y :=
  strengthenedParetoCut_ge_paretoOptimalCut P n hSub hNe hBdd hZeta hEta y

/-- Global validity of `sddipStrengthenedParetoCut` (eq. 29) against `P.expectedCostToGo w n y`
on valid binary parent states `y` (Section 4.3.1, `Validity for Strengthened Cuts`, lines 944–965).
-/
theorem sddipStrengthenedParetoCut_le_expectedCostToGo
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) (n : Node)
    {phi : Node → NodeState Facility Level → ℝ}
    {eta : Node → ℝ} {alpha : Node → NodeState Facility Level}
    (hPhi : ∀ ν ∈ P.tree.children n, phi ν ≤ P.expectedCostToGo w ν)
    (hEta : ∀ ν ∈ P.tree.children n, eta ν = P.childLagrangianVal w ν (phi ν) (alpha ν))
    {y : NodeState Facility Level} (hy : IsValidParentState P y) :
    sddipStrengthenedParetoCut P n eta alpha y ≤ P.expectedCostToGo w n y :=
  sddipStrengthenedBendersCut_le_expectedCostToGo P hCov hCost hw n hPhi hEta hy

/-- Global validity of `sddipStrengthenedIndepMWCut` (eq. 30) against `P.expectedCostToGo w n y`
on valid binary parent states `y` (Section 4.3.1, `Validity for Strengthened Cuts`, lines 944–965).
-/
theorem sddipStrengthenedIndepMWCut_le_expectedCostToGo
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) (hCost : P.HasNonnegVariableCosts)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) (n : Node)
    {phi : Node → NodeState Facility Level → ℝ}
    {eta : Node → ℝ} {beta : Node → NodeState Facility Level}
    (hPhi : ∀ ν ∈ P.tree.children n, phi ν ≤ P.expectedCostToGo w ν)
    (hEta : ∀ ν ∈ P.tree.children n, eta ν = P.childLagrangianVal w ν (phi ν) (beta ν))
    {y : NodeState Facility Level} (hy : IsValidParentState P y) :
    sddipStrengthenedIndepMWCut P n eta beta y ≤ P.expectedCostToGo w n y :=
  sddipStrengthenedBendersCut_le_expectedCostToGo P hCov hCost hw n hPhi hEta hy

/-- Necessary and sufficient strict-dominance characterization: under child-wise intercept
dominance, strict inequality holds at `y` iff some positive-probability child node has
`rho ν < eta ν + alpha ν ⬝ᵥ yCore`. -/
theorem paretoOptimalCut_lt_strengthenedParetoCut_iff
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {rho eta : Node → ℝ} {alpha : Node → NodeState Facility Level}
    {yCore : NodeState Facility Level}
    (hDom : ∀ ν ∈ P.tree.children n, rho ν - alpha ν ⬝ᵥ yCore ≤ eta ν)
    (y : NodeState Facility Level) :
    sddipParetoOptimalCut P n rho alpha yCore y <
        sddipStrengthenedParetoCut P n eta alpha y ↔
      ∃ ν ∈ P.tree.children n, 0 < P.tree.transProb n ν ∧ rho ν < eta ν + alpha ν ⬝ᵥ yCore := by
  rw [← sub_pos, sddipStrengthenedParetoCut_sub_paretoOptimalCut]
  have hTermNonneg : ∀ ν ∈ P.tree.children n,
      0 ≤ P.tree.transProb n ν * ((eta ν + alpha ν ⬝ᵥ yCore) - rho ν) :=
    fun ν hν ↦ mul_nonneg (P.tree.transProb_nonneg n ν) (by linarith [hDom ν hν])
  refine ⟨fun hPos ↦ ?_, fun ⟨ν₀, hν₀, hpPos, hGap⟩ ↦
    lt_of_lt_of_le (mul_pos hpPos (by linarith)) (Finset.single_le_sum hTermNonneg hν₀)⟩
  by_contra hNone; push Not at hNone
  have hZero : (∑ ν ∈ P.tree.children n,
      P.tree.transProb n ν * ((eta ν + alpha ν ⬝ᵥ yCore) - rho ν)) = 0 := by
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rcases (P.tree.transProb_nonneg n ν).eq_or_lt with hp0 | hpPos
    · rw [← hp0, zero_mul]
    · have hEq : (eta ν + alpha ν ⬝ᵥ yCore) - rho ν = 0 :=
        le_antisymm (by linarith [hNone ν hν hpPos]) (by linarith [hDom ν hν])
      rw [hEq, mul_zero]
  linarith

/-- When every child `ν ∈ P.tree.children n` admits a mixed-integer optimal solution
`(xInt ν, yHat) ∈ F_INT ν ⊆ F_LP ν` attaining `copySubproblemVal (F_LP ν) (f ν) yHat`, any LP-tight
multiplier `alpha ν` yields `sddipStrengthenedParetoCut = sddipParetoOptimalCut`. -/
theorem strengthenedParetoCut_eq_paretoOptimalCut_of_intOpt {X : Type*}
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    {F_INT F_LP : Node → Set (X × NodeState Facility Level)}
    {f : Node → X → ℝ} {xInt : Node → X}
    {rho eta : Node → ℝ} {alpha : Node → NodeState Facility Level}
    {yHat yCore : NodeState Facility Level}
    (hSub : ∀ ν ∈ P.tree.children n, F_INT ν ⊆ F_LP ν)
    (hBdd : ∀ ν ∈ P.tree.children n,
      BddBelow ((fun p : X × NodeState Facility Level ↦ f ν p.1 - alpha ν ⬝ᵥ p.2) '' F_LP ν))
    (hIntMem : ∀ ν ∈ P.tree.children n, (xInt ν, yHat) ∈ F_INT ν)
    (hIntOpt : ∀ ν ∈ P.tree.children n, f ν (xInt ν) = copySubproblemVal (F_LP ν) (f ν) yHat)
    (hTight : ∀ ν ∈ P.tree.children n,
      copyLagrangianVal (F_LP ν) (f ν) (alpha ν) + alpha ν ⬝ᵥ yHat =
        copySubproblemVal (F_LP ν) (f ν) yHat)
    (hRho : ∀ ν ∈ P.tree.children n,
      rho ν = copyLagrangianVal (F_LP ν) (f ν) (alpha ν) + alpha ν ⬝ᵥ yCore)
    (hEta : ∀ ν ∈ P.tree.children n, eta ν = copyLagrangianVal (F_INT ν) (f ν) (alpha ν))
    (y : NodeState Facility Level) :
    sddipStrengthenedParetoCut P n eta alpha y =
      sddipParetoOptimalCut P n rho alpha yCore y := by
  rw [← sub_eq_zero, sddipStrengthenedParetoCut_sub_paretoOptimalCut]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  have hBddInt : BddBelow
      ((fun p : X × NodeState Facility Level ↦ f ν p.1 - alpha ν ⬝ᵥ p.2) '' F_INT ν) :=
    (hBdd ν hν).mono (Set.image_mono (hSub ν hν))
  have hGe := le_copyLagrangianVal_of_subset (hSub ν hν) ⟨(xInt ν, yHat), hIntMem ν hν⟩ (hBdd ν hν)
  have hLe : copyLagrangianVal (F_INT ν) (f ν) (alpha ν) ≤
      copyLagrangianVal (F_LP ν) (f ν) (alpha ν) := by
    linarith [copyLagrangianVal_le (f := f ν) hBddInt (hIntMem ν hν), hIntOpt ν hν, hTight ν hν]
  have hShiftZero : (eta ν + alpha ν ⬝ᵥ yCore) - rho ν = 0 := by
    linarith [le_antisymm hLe hGe, hEta ν hν, hRho ν hν]
  rw [hShiftZero, mul_zero]

end EnhancedCutsAndDominance

/-! ### 5. Continuous LP relaxation of DSMMCP child subproblems and 2-stage witnesses -/

/-- Continuous (LP-relaxed) single-node decision `(Y, F, S, X, R)` relaxing `Y` to `[0, 1]` and
`F, S` from `ℕ` to `ℝ` (Section 4.2.2, $R_\nu^k$). -/
@[ext]
structure LPNodeLocalDecision (DemandLoc Facility Level : Type*) where
  /-- Relaxed capacity-level transition state vector $Y_n \in [0, 1]^{J \times L \times L}$. -/
  Y : NodeState Facility Level
  /-- Continuous relaxed module relocation/rental/return flow $F_{a, b, n} \ge 0$. -/
  F : Option Facility → Option Facility → ℝ
  /-- Continuous relaxed deployed module count $S_{j, n} \ge 0$. -/
  S : Facility → ℝ
  /-- Continuous customer demand assignment volume $X_{i, j, n} \ge 0$. -/
  X : DemandLoc → Facility → ℝ
  /-- Continuous outsourced demand volume $R_{j, n} \ge 0$. -/
  R : Facility → ℝ

/-- Canonical embedding of a mixed-integer `NodeLocalDecision` into `LPNodeLocalDecision`. -/
def embedIntLocalToLP {DemandLoc Facility Level : Type*}
    (loc : NodeLocalDecision DemandLoc Facility Level) :
    LPNodeLocalDecision DemandLoc Facility Level :=
  { Y := loc.Y, F := fun a b ↦ (loc.F a b : ℝ), S := fun j ↦ (loc.S j : ℝ),
    X := loc.X, R := loc.R }

/-- Canonical embedding of a mixed-integer copy pair `(loc, yP)` into the LP-relaxed copy space. -/
def embedIntToLP {DemandLoc Facility Level : Type*}
    (p : NodeLocalDecision DemandLoc Facility Level × NodeState Facility Level) :
    LPNodeLocalDecision DemandLoc Facility Level × NodeState Facility Level :=
  (embedIntLocalToLP p.1, p.2)

section LPRelaxation

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Net module relocation inflow into facility `j` for an LP-relaxed local decision `loc`. -/
noncomputable def netLPLocalRelocInflow
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (loc : LPNodeLocalDecision DemandLoc Facility Level) (j : Facility) : ℝ :=
  (∑ a : Option Facility,
      @ite ℝ (P.relocPairs a (some j)) (Classical.propDecidable _) (loc.F a (some j)) 0) -
    (∑ b : Option Facility,
      @ite ℝ (P.relocPairs (some j) b) (Classical.propDecidable _) (loc.F (some j) b) 0)

/-- Single-node immediate cost of an LP-relaxed local decision `loc` at scenario node `n`. -/
noncomputable def lpNodeStepCost
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (loc : LPNodeLocalDecision DemandLoc Facility Level) : ℝ :=
  (∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, P.capCost j l₁ l₂ n * loc.Y (j, l₁, l₂)) +
    (∑ a : Option Facility, ∑ b : Option Facility,
      @ite ℝ (P.relocPairs a b) (Classical.propDecidable _) (P.relocCost a b n * loc.F a b) 0) +
    (∑ i : DemandLoc, ∑ j : Facility,
      @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (P.transCost i j n * loc.X i j) 0) +
    (∑ j : Facility, P.outsourceCost n * loc.R j)

theorem lpNodeStepCost_def (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (loc : LPNodeLocalDecision DemandLoc Facility Level) :
    lpNodeStepCost P n loc =
      (∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, P.capCost j l₁ l₂ n * loc.Y (j, l₁, l₂)) +
        (∑ a : Option Facility, ∑ b : Option Facility,
          @ite ℝ (P.relocPairs a b) (Classical.propDecidable _) (P.relocCost a b n * loc.F a b) 0) +
        (∑ i : DemandLoc, ∑ j : Facility,
          @ite ℝ (P.servicePairs i j) (Classical.propDecidable _)
            (P.transCost i j n * loc.X i j) 0) +
        (∑ j : Facility, P.outsourceCost n * loc.R j) := rfl

@[simp, grind =]
theorem lpNodeStepCost_embedIntLocalToLP
    (P : DSMMCPParams T Node DemandLoc Facility Level) (n : Node)
    (loc : NodeLocalDecision DemandLoc Facility Level) :
    lpNodeStepCost P n (embedIntLocalToLP loc) = nodeStepCost P n loc := rfl

/-- LP-relaxed child-step feasibility at node `n` (eqs. 2, 4, 5.5, 6, 8.5, 9, 10, 22). -/
structure DSMMCPParams.IsLPChildStepFeasible
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (n : Node)
    (yParent : NodeState Facility Level)
    (loc : LPNodeLocalDecision DemandLoc Facility Level) : Prop where
  /-- Customer demand satisfaction constraint (eq. 2). -/
  demand_sat : ∀ i, P.demand i n ≤
    ∑ j : Facility, @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0
  /-- Facility throughput plus outsourcing capacity constraint (eq. 4). -/
  cap_outsource : ∀ j, (∑ i : DemandLoc,
    @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (loc.X i j) 0) ≤
    P.throughput j n * loc.S j + loc.R j
  /-- Copy-variable module flow conservation constraint (eq. 5.5). -/
  flow_step : ∀ j, loc.S j = modulesFromState P yParent j + netLPLocalRelocInflow P loc j
  /-- Deployed module count linking constraint (eq. 6). -/
  modules_link : ∀ j, loc.S j = modulesFromState P loc.Y j
  /-- Copy-variable capacity-level transition conservation constraint (eq. 8.5). -/
  level_conservation : ∀ j l, ∑ l₁ : Level, yParent (j, l₁, l) = ∑ l₂ : Level, loc.Y (j, l, l₂)
  /-- Unique transition sum constraint (eq. 9). -/
  unique_transition : ∀ j, ∑ l₁ : Level, ∑ l₂ : Level, loc.Y (j, l₁, l₂) = 1
  /-- Revision-schedule bound constraint (eq. 10). -/
  revision_bound : ∀ j l₁ l₂, l₁ ≠ l₂ → loc.Y (j, l₁, l₂) ≤ w (P.tree.stage n)
  /-- Relaxed unit-interval bound $Y_n \in [0, 1]$ on state transitions. -/
  y_unit : IsUnitIntervalVec loc.Y
  /-- Zero flow outside admissible relocation arcs `P.relocPairs`. -/
  f_support : ∀ a b, ¬ P.relocPairs a b → loc.F a b = 0
  /-- Nonnegativity of relaxed module flows $F \ge 0$. -/
  f_nonneg : ∀ a b, 0 ≤ loc.F a b
  /-- Nonnegativity of relaxed module counts $S \ge 0$. -/
  s_nonneg : ∀ j, 0 ≤ loc.S j
  /-- Zero demand assignment outside admissible service pairs `P.servicePairs`. -/
  x_support : ∀ i j, ¬ P.servicePairs i j → loc.X i j = 0
  /-- Nonnegativity of customer demand assignments $X \ge 0$. -/
  x_nonneg : ∀ i j, 0 ≤ loc.X i j
  /-- Nonnegativity of outsourced demand volumes $R \ge 0$. -/
  r_nonneg : ∀ j, 0 ≤ loc.R j

/-- Joint feasible set of `(loc, yP)` for the LP relaxation $R_\nu$ of `P.copyChildFeasibleSet`. -/
def DSMMCPParams.lpCopyChildFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (ν : Node) :
    Set (LPNodeLocalDecision DemandLoc Facility Level × NodeState Facility Level) :=
  {p | IsUnitIntervalVec p.2 ∧ P.IsLPChildStepFeasible w ν p.2 p.1}

/-- `embedIntToLP` embeds `P.copyChildFeasibleSet w ν` into `P.lpCopyChildFeasibleSet w ν`. -/
theorem embedIntToLP_image_subset_lpCopyChildFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (ν : Node) :
    embedIntToLP '' P.copyChildFeasibleSet w ν ⊆ P.lpCopyChildFeasibleSet w ν := by
  rintro _ ⟨⟨loc, yP⟩, ⟨hyP, hloc⟩, rfl⟩
  exact ⟨hyP, ⟨hloc.demand_sat, hloc.cap_outsource, hloc.flow_step, hloc.modules_link,
    hloc.level_conservation, hloc.unique_transition, hloc.revision_bound,
    hloc.y_binary.isUnitIntervalVec,
    fun a b hab ↦ show (loc.F a b : ℝ) = 0 by exact_mod_cast hloc.f_support a b hab,
    fun _ _ ↦ Nat.cast_nonneg _, fun _ ↦ Nat.cast_nonneg _,
    hloc.x_support, hloc.x_nonneg, hloc.r_nonneg⟩⟩

/-- `copyLagrangianVal` on `embedIntToLP '' P.copyChildFeasibleSet w ν` equals
`P.childLagrangianVal w ν phi alpha`. -/
theorem copyLagrangianVal_embedIntToLP_eq_childLagrangianVal
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) (ν : Node)
    (phi : NodeState Facility Level → ℝ) (alpha : NodeState Facility Level) :
    copyLagrangianVal (embedIntToLP '' P.copyChildFeasibleSet w ν)
        (fun loc ↦ lpNodeStepCost P ν loc + phi loc.Y) alpha =
      P.childLagrangianVal w ν phi alpha := by
  rw [copyLagrangianVal_apply, DSMMCPParams.childLagrangianVal_def, copyLagrangianVal_apply,
    Set.image_image]; rfl

/-- Under `HasNonnegVariableCosts`, `nodeStepCostLowerBound P n ≤ lpNodeStepCost P n loc`. -/
theorem nodeStepCostLowerBound_le_lpNodeStepCost
    (P : DSMMCPParams T Node DemandLoc Facility Level) (hCost : P.HasNonnegVariableCosts)
    (w : Fin T → ℝ) (n : Node) {yP : NodeState Facility Level}
    {loc : LPNodeLocalDecision DemandLoc Facility Level}
    (hFeas : P.IsLPChildStepFeasible w n yP loc) :
    nodeStepCostLowerBound P n ≤ lpNodeStepCost P n loc := by
  let loc0 : NodeLocalDecision DemandLoc Facility Level :=
    { Y := loc.Y, F := fun _ _ ↦ 0, S := fun _ ↦ 0, X := loc.X, R := loc.R }
  have h0 := nodeStepCostLowerBound_le P hCost n (loc := loc0) hFeas.y_unit hFeas.x_nonneg
    hFeas.r_nonneg
  have hRelGe : 0 ≤ ∑ a : Option Facility, ∑ b : Option Facility,
      @ite ℝ (P.relocPairs a b) (Classical.propDecidable _) (P.relocCost a b n * loc.F a b) 0 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
      split_ifs; exacts [mul_nonneg (hCost.1 a b n) (hFeas.f_nonneg a b), le_rfl]
  have hRel0 : (∑ a : Option Facility, ∑ b : Option Facility,
      @ite ℝ (P.relocPairs a b) (Classical.propDecidable _)
        (P.relocCost a b n * (loc0.F a b : ℝ)) 0) = 0 := by
    simp [loc0]
  rw [nodeStepCost_def] at h0
  rw [lpNodeStepCost_def]
  dsimp only [loc0] at h0 hRel0
  linarith

end LPRelaxation

section ConcreteDSMMCPWitnesses

/-- Two-stage DSMMCP family on `deterministicChain 2` with module throughput `2`, unit stage-2
demand, active-level cost `4`, zero relocation/transport cost, and outsourcing penalty `cOut`. -/
def twoStageModularParams (cOut : ℝ) : DSMMCPParams 2 (Fin 2) Unit Unit (Fin 2) where
  tree := deterministicChain 2
  servicePairs _ _ := True
  relocPairs a b := (a = none ∧ b = some ()) ∨ (a = some () ∧ b = none)
  modulesAtLevel _ l := l.val
  initLevel _ := 0
  demand _ n := if n = 0 then 0 else 1
  throughput _ _ := 2
  capCost _ _ l₂ _ := if l₂ = 1 then 4 else 0
  relocCost _ _ _ := 0
  transCost _ _ _ := 0
  outsourceCost _ := cOut

/-- Concrete 2-stage DSMMCP instance (`cOut = 5`) exhibiting strict cut dominance (`2 < 4`). -/
abbrev strictDominanceDSMMCPParams : DSMMCPParams 2 (Fin 2) Unit Unit (Fin 2) :=
  twoStageModularParams 5

/-- Concrete 2-stage DSMMCP instance (`cOut = 2`) exhibiting coexisting fractional and integer LP
optima with equal strengthened and Pareto-optimal cuts. -/
abbrev altOptimaDSMMCPParams : DSMMCPParams 2 (Fin 2) Unit Unit (Fin 2) :=
  twoStageModularParams 2

private def witnessYClosed : NodeState Unit (Fin 2) :=
  fun ⟨_, l₁, l₂⟩ ↦ if l₁ = 0 ∧ l₂ = 0 then 1 else 0

private noncomputable def witnessYCore : NodeState Unit (Fin 2) := fun _ ↦ 1 / 4

private noncomputable def witnessLocFrac : LPNodeLocalDecision Unit Unit (Fin 2) :=
  { Y := fun ⟨_, l₁, _⟩ ↦ if l₁ = 0 then 1 / 2 else 0
    F := fun a b ↦ if a = none ∧ b = some () then 1 / 2 else 0
    S := fun _ ↦ 1 / 2, X := fun _ _ ↦ 1, R := fun _ ↦ 0 }

private def witnessLocBin (openFac : Bool) : NodeLocalDecision Unit Unit (Fin 2) :=
  { Y := fun ⟨_, l₁, l₂⟩ ↦ if l₁ = 0 ∧ l₂ = (if openFac then 1 else 0) then 1 else 0
    F := fun a b ↦ if openFac ∧ a = none ∧ b = some () then 1 else 0
    S := fun _ ↦ if openFac then 1 else 0, X := fun _ _ ↦ 1
    R := fun _ ↦ if openFac then 0 else 1 }

private theorem twoStageModular_children0 (cOut : ℝ) :
    (twoStageModularParams cOut).tree.children 0 = {1} := by
  have hRoot0 : (twoStageModularParams cOut).tree.root = 0 := rfl
  have hPar1 : (twoStageModularParams cOut).tree.parent 1 = 0 := rfl
  ext ν; rw [ScenarioTree.mem_children_iff, Finset.mem_singleton, hRoot0]
  fin_cases ν
  · simp
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, hPar1⟩⟩

private theorem twoStageModular_lpStepCost1 (cOut : ℝ)
    (loc : LPNodeLocalDecision Unit Unit (Fin 2)) :
    lpNodeStepCost (twoStageModularParams cOut) 1 loc =
      4 * modulesFromState (twoStageModularParams cOut) loc.Y () + cOut * loc.R () := by
  rw [lpNodeStepCost_def, modulesFromState_def]
  simp [twoStageModularParams, Fin.sum_univ_two]; ring

private theorem twoStageModular_base (cOut : ℝ) (hcOut : 2 ≤ cOut) :
    let P := twoStageModularParams cOut
    let w := msspSchedule 2
    P.HasCompleteServiceCoverage ∧ P.HasNonnegVariableCosts ∧
      IsValidParentState P witnessYClosed ∧
      (∀ p : StateIdx Unit (Fin 2), witnessYCore p ∈ Set.Ioo (0 : ℝ) 1) ∧
      (witnessLocFrac, witnessYClosed) ∈ P.lpCopyChildFeasibleSet w 1 ∧
      ¬ IsBinaryVec witnessLocFrac.Y ∧ lpNodeStepCost P 1 witnessLocFrac = 2 ∧
      copySubproblemVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) witnessYClosed = 2 ∧
      copyLagrangianVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) 0 = 2 ∧
      ∀ openFac : Bool, (witnessLocBin openFac, witnessYClosed) ∈ P.copyChildFeasibleSet w 1 ∧
        nodeStepCost P 1 (witnessLocBin openFac) = if openFac then 4 else cOut := by
  let P := twoStageModularParams cOut
  let w := msspSchedule 2
  have hw1 (t : Fin 2) : w t = 1 := rfl
  have hClosedBin : IsBinaryVec witnessYClosed := by
    rintro ⟨_, l₁, l₂⟩; fin_cases l₁ <;> fin_cases l₂ <;>
      [exact isBinary_one; exact isBinary_zero; exact isBinary_zero; exact isBinary_zero]
  have hClosedValid : IsValidParentState P witnessYClosed :=
    ⟨hClosedBin, fun _ ↦ by rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [witnessYClosed]⟩
  have hModClosed : modulesFromState P witnessYClosed () = 0 := by
    rw [modulesFromState_def]; simp [P, twoStageModularParams, witnessYClosed, Fin.sum_univ_two]
  have hModFrac : modulesFromState P witnessLocFrac.Y () = 1 / 2 := by
    rw [modulesFromState_def]; simp [P, twoStageModularParams, witnessLocFrac, Fin.sum_univ_two]
  have hFlowFrac : netLPLocalRelocInflow P witnessLocFrac () = 1 / 2 := by
    simp [netLPLocalRelocInflow, P, twoStageModularParams, witnessLocFrac]
  have hFracFeas : (witnessLocFrac, witnessYClosed) ∈ P.lpCopyChildFeasibleSet w 1 :=
    ⟨hClosedBin.isUnitIntervalVec,
      ⟨fun _ ↦ by norm_num [P, twoStageModularParams, witnessLocFrac],
        fun _ ↦ by norm_num [P, twoStageModularParams, witnessLocFrac],
        fun _ ↦ by rw [hModClosed, hFlowFrac]; norm_num [witnessLocFrac],
        fun _ ↦ by rw [hModFrac]; rfl,
        fun _ l ↦ by
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          fin_cases l <;> norm_num [witnessYClosed, witnessLocFrac],
        fun _ ↦ by rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [witnessLocFrac],
        fun _ l₁ l₂ _ ↦ by
          rw [hw1]; fin_cases l₁ <;> fin_cases l₂ <;> norm_num [witnessLocFrac],
        fun ⟨_, l₁, l₂⟩ ↦ by fin_cases l₁ <;> fin_cases l₂ <;>
          (simp only [witnessLocFrac]; constructor <;> norm_num),
        fun a b hab ↦ by
          simp only [P, twoStageModularParams] at hab
          simp only [witnessLocFrac, ite_eq_right_iff]; intro h; exact (hab (Or.inl h)).elim,
        fun a b ↦ by simp only [witnessLocFrac]; split_ifs <;> norm_num,
        fun _ ↦ by norm_num [witnessLocFrac], fun _ _ h ↦ (h trivial).elim,
        fun _ _ ↦ by norm_num [witnessLocFrac], fun _ ↦ by norm_num [witnessLocFrac]⟩⟩
  have hNotBin : ¬ IsBinaryVec witnessLocFrac.Y := fun hBin ↦ by
    rcases (isBinary_iff _).mp (hBin ((), 0, 1)) with h | h <;> norm_num [witnessLocFrac] at h
  have hFracCost : lpNodeStepCost P 1 witnessLocFrac = 2 := by
    rw [twoStageModular_lpStepCost1, hModFrac]; norm_num [witnessLocFrac]
  have hLowerLP : ∀ p ∈ P.lpCopyChildFeasibleSet w 1, (2 : ℝ) ≤ lpNodeStepCost P 1 p.1 := by
    rintro ⟨loc, _⟩ ⟨_, hloc⟩; dsimp only at hloc ⊢
    have hDem : 1 ≤ loc.X () () := by simpa [P, twoStageModularParams] using hloc.demand_sat ()
    have hCap : loc.X () () ≤ 2 * loc.S () + loc.R () := by
      simpa [P, twoStageModularParams] using hloc.cap_outsource ()
    have hStep := twoStageModular_lpStepCost1 cOut loc
    rw [← hloc.modules_link ()] at hStep
    change 2 ≤ lpNodeStepCost (twoStageModularParams cOut) 1 loc
    nlinarith [hloc.r_nonneg ()]
  have hLPVal : copySubproblemVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1)
      witnessYClosed = 2 :=
    le_antisymm
      ((copySubproblemVal_le ⟨2, by rintro _ ⟨loc, h, rfl⟩; exact hLowerLP (loc, _) h⟩
        hFracFeas).trans_eq hFracCost)
      (le_copySubproblemVal ⟨witnessLocFrac, hFracFeas⟩ fun loc h ↦ hLowerLP (loc, _) h)
  have hLagZero : copyLagrangianVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) 0 = 2 := by
    apply le_antisymm
    · have hBdd : BddBelow ((fun p : LPNodeLocalDecision Unit Unit (Fin 2) × _ ↦
          lpNodeStepCost P 1 p.1 - (0 : NodeState Unit (Fin 2)) ⬝ᵥ p.2) ''
          P.lpCopyChildFeasibleSet w 1) :=
        ⟨2, by
          rintro _ ⟨p, hp, rfl⟩; dsimp only
          rw [zero_dotProduct, sub_zero]; exact hLowerLP p hp⟩
      have hLe := copyLagrangianVal_le (f := lpNodeStepCost P 1) hBdd hFracFeas
      rw [zero_dotProduct, sub_zero] at hLe; exact hLe.trans_eq hFracCost
    · exact le_copyLagrangianVal ⟨_, hFracFeas⟩ fun p hp ↦ by
        rw [zero_dotProduct, sub_zero]; exact hLowerLP p hp
  have hBinProp : ∀ openFac : Bool,
      (witnessLocBin openFac, witnessYClosed) ∈ P.copyChildFeasibleSet w 1 ∧
        nodeStepCost P 1 (witnessLocBin openFac) = if openFac then 4 else cOut := fun openFac ↦ by
    have hModB : modulesFromState P (witnessLocBin openFac).Y () = if openFac then 1 else 0 := by
      rw [modulesFromState_def]
      cases openFac <;> simp [P, twoStageModularParams, witnessLocBin, Fin.sum_univ_two]
    have hFlowB : netLocalRelocInflow P (witnessLocBin openFac) () = if openFac then 1 else 0 := by
      rw [netLocalRelocInflow_def]
      cases openFac <;> simp [P, twoStageModularParams, witnessLocBin]
    refine ⟨⟨hClosedBin.isUnitIntervalVec,
      ⟨fun _ ↦ by norm_num [P, twoStageModularParams, witnessLocBin],
        fun _ ↦ by cases openFac <;> norm_num [P, twoStageModularParams, witnessLocBin],
        fun _ ↦ by rw [hModClosed, hFlowB]; cases openFac <;> norm_num [witnessLocBin],
        fun _ ↦ by rw [hModB]; cases openFac <;> norm_num [witnessLocBin],
        fun _ l ↦ by
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          cases openFac <;> fin_cases l <;> norm_num [witnessYClosed, witnessLocBin],
        fun _ ↦ by
          rw [Fin.sum_univ_two, Fin.sum_univ_two]; cases openFac <;> norm_num [witnessLocBin],
        fun _ l₁ l₂ _ ↦ by
          rw [hw1]; cases openFac <;> fin_cases l₁ <;> fin_cases l₂ <;> norm_num [witnessLocBin],
        fun ⟨_, l₁, l₂⟩ ↦ by
          by_cases h : l₁ = 0 ∧ l₂ = (if openFac then 1 else 0) <;> simp [witnessLocBin, h],
        fun a b hab ↦ by
          simp only [P, twoStageModularParams] at hab
          simp only [witnessLocBin, ite_eq_right_iff]
          rintro ⟨_, h⟩; exact (hab (Or.inl h)).elim,
        fun _ _ h ↦ (h trivial).elim,
        fun _ _ ↦ by norm_num [witnessLocBin],
        fun _ ↦ by cases openFac <;> norm_num [witnessLocBin]⟩⟩, ?_⟩
    rw [← lpNodeStepCost_embedIntLocalToLP, twoStageModular_lpStepCost1]
    change 4 * modulesFromState P (witnessLocBin openFac).Y () +
      cOut * (witnessLocBin openFac).R () = _
    rw [hModB]; cases openFac <;> simp [witnessLocBin]
  exact ⟨fun _ ↦ ⟨(), trivial⟩,
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ ↦ show 0 ≤ cOut by linarith⟩,
    hClosedValid, fun p ↦ by rw [Set.mem_Ioo, witnessYCore]; norm_num,
    hFracFeas, hNotBin, hFracCost, hLPVal, hLagZero, hBinProp⟩

/-- Strict-dominance DSMMCP witness: on `strictDominanceDSMMCPParams` (`HasCompleteServiceCoverage`,
`HasNonnegVariableCosts`) at interior core point `yCore ∈ (0, 1)^4`, the LP-relaxed child
Lagrangian value is `2` while the MIP child Lagrangian value is `4`, certifying
`sddipParetoOptimalCut ... yCore < sddipStrengthenedParetoCut ... yCore`. -/
theorem strictDominanceDSMMCP_pareto_lt_strengthened :
    let P := strictDominanceDSMMCPParams
    let w := msspSchedule 2
    P.HasCompleteServiceCoverage ∧ P.HasNonnegVariableCosts ∧
      ∃ (yHat yCore : NodeState Unit (Fin 2)) (rho eta : Fin 2 → ℝ)
          (alpha : Fin 2 → NodeState Unit (Fin 2)),
        IsValidParentState P yHat ∧ (∀ p, yCore p ∈ Set.Ioo (0 : ℝ) 1) ∧ alpha 1 = 0 ∧
        rho 1 = copyLagrangianVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) (alpha 1) +
          alpha 1 ⬝ᵥ yCore ∧
        rho 1 = copySubproblemVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) yHat ∧
        eta 1 = P.childLagrangianVal w 1 (fun _ ↦ 0) (alpha 1) ∧
        sddipParetoOptimalCut P 0 rho alpha yCore yCore <
          sddipStrengthenedParetoCut P 0 eta alpha yCore := by
  obtain ⟨hCov, hCost, hClosedValid, hCoreIoo, _, _, _, hLPVal, hLagZero, hBinProp⟩ :=
    twoStageModular_base 5 (by norm_num)
  let P := strictDominanceDSMMCPParams
  let w := msspSchedule 2
  refine ⟨hCov, hCost, witnessYClosed, witnessYCore, (fun _ ↦ 2), (fun _ ↦ 4), (fun _ ↦ 0),
    hClosedValid, hCoreIoo, rfl, by rw [hLagZero, zero_dotProduct, add_zero], hLPVal.symm, ?_, ?_⟩
  · symm; rw [DSMMCPParams.childLagrangianVal_def]
    obtain ⟨hIntFeas, hIntCost⟩ := hBinProp true
    have hLowerInt : ∀ p ∈ P.copyChildFeasibleSet w 1,
        (4 : ℝ) ≤ (nodeStepCost P 1 p.1 + 0) - (0 : NodeState Unit (Fin 2)) ⬝ᵥ p.2 := by
      rintro ⟨loc, yP⟩ ⟨_, hloc⟩; dsimp only at hloc ⊢
      have hDem : 1 ≤ loc.X () () := by
        simpa [P, strictDominanceDSMMCPParams, twoStageModularParams] using hloc.demand_sat ()
      have hStep := twoStageModular_lpStepCost1 5 (embedIntLocalToLP loc)
      rw [lpNodeStepCost_embedIntLocalToLP] at hStep
      change nodeStepCost P 1 loc = 4 * modulesFromState P loc.Y () + 5 * loc.R () at hStep
      rw [← hloc.modules_link ()] at hStep
      rw [add_zero, zero_dotProduct, sub_zero, hStep]
      rcases Nat.eq_zero_or_pos (loc.S ()) with hS0 | hSPos
      · have hCap : loc.X () () ≤ loc.R () := by
          simpa [P, strictDominanceDSMMCPParams, twoStageModularParams, hS0] using
            hloc.cap_outsource ()
        rw [hS0]; norm_num; linarith
      · have hSGe1 : (1 : ℝ) ≤ (loc.S () : ℝ) := by exact_mod_cast hSPos
        linarith [hloc.r_nonneg ()]
    apply le_antisymm
    · have hLe := copyLagrangianVal_le (f := fun loc ↦ nodeStepCost P 1 loc + 0)
        (P.bddBelow_childLagrangianObj hCost w 1 (fun _ ↦ 0) 0) hIntFeas
      dsimp only at hLe; rw [add_zero, zero_dotProduct, sub_zero] at hLe
      exact hLe.trans_eq (by simpa using hIntCost)
    · exact le_copyLagrangianVal ⟨_, hIntFeas⟩ hLowerInt
  · rw [sddipParetoOptimalCut_def, sddipStrengthenedParetoCut_def, twoStageModular_children0,
      Finset.sum_singleton, Finset.sum_singleton, coreAffineCut_self, strengthenedAffineCut_apply,
      zero_dotProduct, add_zero]
    have hTrans : P.tree.transProb 0 1 = 1 := rfl
    rw [hTrans]; norm_num

/-- Counterexample to Appendix H.2, Remark `[Strict dominance]` (lines 2309–2316): on
`altOptimaDSMMCPParams` (`deterministicChain 2`), the LP relaxation at child `ν = 1` admits a
fractional optimal solution `locFrac` (`¬ IsBinaryVec locFrac.Y`) AND an integer optimal solution
in `embedIntToLP '' P.copyChildFeasibleSet w 1`, so `rho 1 = eta 1 + alpha 1 ⬝ᵥ yCore` and
`sddipStrengthenedParetoCut P 0 eta alpha yCore = sddipParetoOptimalCut P 0 rho alpha yCore yCore`
for every LP-tight multiplier `alpha` (including `alpha = 0`). -/
theorem altOptimaDSMMCP_fractional_and_equal_cuts :
    let P := altOptimaDSMMCPParams
    let w := msspSchedule 2
    P.HasCompleteServiceCoverage ∧ P.HasNonnegVariableCosts ∧
      ∃ (yHat yCore : NodeState Unit (Fin 2))
          (locFrac : LPNodeLocalDecision Unit Unit (Fin 2))
          (locInt : NodeLocalDecision Unit Unit (Fin 2)),
        IsValidParentState P yHat ∧ (∀ p, yCore p ∈ Set.Ioo (0 : ℝ) 1) ∧
        (locFrac, yHat) ∈ P.lpCopyChildFeasibleSet w 1 ∧ ¬ IsBinaryVec locFrac.Y ∧
        lpNodeStepCost P 1 locFrac =
          copySubproblemVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) yHat ∧
        embedIntToLP (locInt, yHat) ∈ embedIntToLP '' P.copyChildFeasibleSet w 1 ∧
        lpNodeStepCost P 1 (embedIntLocalToLP locInt) =
          copySubproblemVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) yHat ∧
        copyLagrangianVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) 0 + 0 ⬝ᵥ yHat =
          copySubproblemVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) yHat ∧
        ∀ (alpha : Fin 2 → NodeState Unit (Fin 2)),
          copyLagrangianVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) (alpha 1) +
              alpha 1 ⬝ᵥ yHat =
            copySubproblemVal (P.lpCopyChildFeasibleSet w 1) (lpNodeStepCost P 1) yHat →
          let rho : Fin 2 → ℝ := fun ν ↦
            copyLagrangianVal (P.lpCopyChildFeasibleSet w ν) (lpNodeStepCost P ν) (alpha ν) +
              alpha ν ⬝ᵥ yCore
          let eta : Fin 2 → ℝ := fun ν ↦ P.childLagrangianVal w ν (fun _ ↦ 0) (alpha ν)
          rho 1 = eta 1 + alpha 1 ⬝ᵥ yCore ∧
            sddipStrengthenedParetoCut P 0 eta alpha yCore =
              sddipParetoOptimalCut P 0 rho alpha yCore yCore := by
  obtain ⟨hCov, hCost, hClosedValid, hCoreIoo, hFracFeas, hNotBin, hFracCost, hLPVal, hLagZero,
    hBinProp⟩ := twoStageModular_base 2 le_rfl
  let P := altOptimaDSMMCPParams
  let w := msspSchedule 2
  obtain ⟨hOutFeas, hOutCost0⟩ := hBinProp false
  have hOutCost : lpNodeStepCost P 1 (embedIntLocalToLP (witnessLocBin false)) = 2 := by
    rw [lpNodeStepCost_embedIntLocalToLP]; simpa using hOutCost0
  refine ⟨hCov, hCost, witnessYClosed, witnessYCore, witnessLocFrac, witnessLocBin false,
    hClosedValid, hCoreIoo, hFracFeas, hNotBin, hFracCost.trans hLPVal.symm,
    ⟨(witnessLocBin false, witnessYClosed), hOutFeas, rfl⟩, hOutCost.trans hLPVal.symm,
    by rw [hLagZero, zero_dotProduct, add_zero, hLPVal], fun alpha hTight ↦ ?_⟩
  intro rho eta
  have hBddLP : ∀ ν ∈ P.tree.children 0,
      BddBelow ((fun p : LPNodeLocalDecision Unit Unit (Fin 2) × _ ↦
        lpNodeStepCost P ν p.1 - alpha ν ⬝ᵥ p.2) '' P.lpCopyChildFeasibleSet w ν) := by
    intro ν _
    refine ⟨nodeStepCostLowerBound P ν - ∑ idx : StateIdx Unit (Fin 2), |alpha ν idx|, ?_⟩
    rintro _ ⟨⟨loc, yP⟩, ⟨hyP, hloc⟩, rfl⟩
    linarith [nodeStepCostLowerBound_le_lpNodeStepCost P hCost w ν hloc,
      dotProduct_le_sum_abs_of_unitInterval (alpha ν) yP hyP]
  have hEtaEmbed : ∀ ν, eta ν = copyLagrangianVal (embedIntToLP '' P.copyChildFeasibleSet w ν)
      (lpNodeStepCost P ν) (alpha ν) := fun ν ↦ by
    have hAdd0 : (fun loc : LPNodeLocalDecision Unit Unit (Fin 2) ↦ lpNodeStepCost P ν loc + 0) =
        lpNodeStepCost P ν := by ext loc; exact add_zero _
    change P.childLagrangianVal w ν (fun _ ↦ 0) (alpha ν) = _
    rw [← copyLagrangianVal_embedIntToLP_eq_childLagrangianVal P w ν (fun _ ↦ 0) (alpha ν), hAdd0]
  have hEqCut := strengthenedParetoCut_eq_paretoOptimalCut_of_intOpt P 0
    (F_INT := fun ν ↦ embedIntToLP '' P.copyChildFeasibleSet w ν)
    (F_LP := fun ν ↦ P.lpCopyChildFeasibleSet w ν)
    (f := fun ν ↦ lpNodeStepCost P ν) (xInt := fun _ ↦ embedIntLocalToLP (witnessLocBin false))
    (yHat := witnessYClosed) (yCore := witnessYCore)
    (fun ν _ ↦ embedIntToLP_image_subset_lpCopyChildFeasibleSet P w ν) hBddLP
    (fun ν hν ↦ by
      rw [twoStageModular_children0, Finset.mem_singleton] at hν; subst hν
      exact ⟨(witnessLocBin false, witnessYClosed), hOutFeas, rfl⟩)
    (fun ν hν ↦ by
      rw [twoStageModular_children0, Finset.mem_singleton] at hν; subst hν
      exact hOutCost.trans hLPVal.symm)
    (fun ν hν ↦ by
      rw [twoStageModular_children0, Finset.mem_singleton] at hν; subst hν; exact hTight)
    (fun _ _ ↦ rfl) (fun ν _ ↦ hEtaEmbed ν) witnessYCore
  refine ⟨?_, hEqCut⟩
  have hSub := sddipStrengthenedParetoCut_sub_paretoOptimalCut P 0 eta rho alpha
    witnessYCore witnessYCore
  rw [hEqCut, sub_self, twoStageModular_children0, Finset.sum_singleton] at hSub
  have hTrans : P.tree.transProb 0 1 = 1 := rfl
  rw [hTrans, one_mul] at hSub; linarith

end ConcreteDSMMCPWitnesses

end

end Papers.arxiv_2601_11107
