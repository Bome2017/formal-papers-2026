module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Walid Klibi, Benoit Montreuil,
"Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks",
arXiv:2601.11107 (v1), https://arxiv.org/abs/2601.11107. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_11107.ScenarioTree
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partially Adaptive Multi-Stage Stochastic Capacity Planning (PAMSSP)

This module formalizes the Dynamic Stochastic Modular and Mobile Capacity Planning (DSMMCP)
problem and its Partially Adaptive Multi-Stage Stochastic Programming (PAMSSP) formulation under
standard Lean axioms for *Modular and Mobile Capacity Planning for Hyperconnected Supply Chain
Networks* (`arXiv:2601.11107v1`).

## Main declarations

- **Parameters, piecewise costs, and decisions**:
  - `Papers.arxiv_2601_11107.DSMMCPParams`: full network, capacity-level, scenario-tree, demand,
    throughput, and cost parameters of DSMMCP, modeling $\boldsymbol{J} \cup \{0\}$ canonically via
    `Option Facility` (`none` = depot $0$, `some j` = facility $j$).
  - `Papers.arxiv_2601_11107.facilityTransitionCost` and `moduleRelocationCost`: five-regime
    piecewise facility transition cost (open, close, expand, reduce, maintain) and three-regime
    module deployment/relocation cost (depot rental, depot return, inter-facility transport).
  - `Papers.arxiv_2601_11107.DSMMCPDecision`, `nodeCost`, `expectedTotalCost`, and
    `IsScheduleFeasible`: multi-stage decision tuple $(Y, F, S, X, R)$, expected multi-period cost
    objective, and full constraint system under a revision schedule $w$.
- **Structural properties, nonanticipativity, and monotone adaptivity**:
  - `Papers.arxiv_2601_11107.DSMMCPParams.stationaryOutsourcingDecision`,
    `scheduleFeasibleSet_nonempty`, and `bddBelow_expectedTotalCost_msspFeasibleSet`: complete
    continuous recourse via outsourcing and lower-boundedness under nonnegative variable costs.
  - `Papers.arxiv_2601_11107.IsScheduleFeasible.eq_zero_of_stage_no_revision`,
    `diag_eq_parent_activeLevel_of_no_revision`, `modules_eq_parent_of_no_revision`, and
    `tssp_activeLevel_eq_root`: compressed-block nonanticipativity when $w_t = 0$.
  - `Papers.arxiv_2601_11107.revisionSchedules`, `pamsspFeasibleSet`, `tsspFeasibleSet`,
    `msspFeasibleSet`, `zPAMSSP`, `zTSSP`, `zMSSP`, `zMSSP_le_zPAMSSP_le_zTSSP`, and
    `zPAMSSP_sub_succ_nonneg`: admissible revision schedules $\mathcal{W}(a)$, endpoint reductions
    to TSSP ($a = 1$) and MSSP ($a = T$), and the monotone value of partial adaptivity.

## Source correspondence

- **Section 3.3, Proposition 3.1, &
  Appendix H.1**: `revisionSchedules`, `tsspSchedule`,
  `msspSchedule`, `pamsspFeasibleSet`, `tsspFeasibleSet`, `msspFeasibleSet`,
  `pamsspFeasibleSet_one_eq_tsspFeasibleSet`, `pamsspFeasibleSet_top_eq_msspFeasibleSet`,
  `pamsspFeasibleSet_mono`, `zPAMSSP`, `zTSSP`, `zMSSP`, `zMSSP_le_zPAMSSP_le_zTSSP`,
  `zMSSP_le_zPAMSSP_le_zTSSP_of_feas`, and `zPAMSSP_sub_succ_nonneg`.
- **Section 3.4 (, –) & Appendix A**: `DSMMCPParams`, `DSMMCPDecision`, `netRelocInflow`,
  `netRelocInflow_eq_filtered_of_symmetric`, `nodeCost`, `expectedTotalCost`,
  `IsScheduleFeasible`, `scheduleFeasibleSet`, `diag_eq_parent_activeLevel_of_no_revision`,
  `modules_eq_parent_of_no_revision`, and `tssp_activeLevel_eq_root`.
- **Section 4.2 (`Complete continuous recourse`)**: `stationaryOutsourcingDecision`,
  `isScheduleFeasible_stationaryOutsourcingDecision`, and `scheduleFeasibleSet_nonempty`.
- **Appendix D.9**: `facilityTransitionCost` and `moduleRelocationCost`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_11107

open Optimization

@[expose] public section

/-! ### 1. Piecewise cost constructors (Appendix D.9) -/

section PiecewiseCosts

/-- Five-regime combined facility capacity transition cost $c^F_{j, l_1, l_2}$ over capacity levels
`Fin (K + 1)` (`0` = closed facility, `1..K` = active capacity levels): opening (`l₁ = 0 < l₂`),
closing (`l₁ > 0 = l₂`), expanding (`0 < l₁ < l₂`), reducing (`0 < l₂ < l₁`), and maintaining
(`l₁ = l₂`). -/
def facilityTransitionCost {Facility : Type*} {K : ℕ}
    (cC cD cE cR cM : Facility → Fin (K + 1) → ℝ)
    (j : Facility) (l₁ l₂ : Fin (K + 1)) : ℝ :=
  if l₁.val = 0 ∧ 0 < l₂.val then
    cC j l₂ + cM j l₂
  else if 0 < l₁.val ∧ l₂.val = 0 then
    cD j l₁
  else if 0 < l₁.val ∧ l₁.val < l₂.val then
    cE j ⟨l₂.val - l₁.val, (Nat.sub_le l₂.val l₁.val).trans_lt l₂.isLt⟩ + cM j l₂
  else if 0 < l₂.val ∧ l₂.val < l₁.val then
    cR j ⟨l₁.val - l₂.val, (Nat.sub_le l₁.val l₂.val).trans_lt l₁.isLt⟩ + cM j l₂
  else
    cM j l₂

theorem facilityTransitionCost_open {Facility : Type*} {K : ℕ}
    (cC cD cE cR cM : Facility → Fin (K + 1) → ℝ)
    (j : Facility) {l₁ l₂ : Fin (K + 1)} (hl₁ : l₁.val = 0) (hl₂ : 0 < l₂.val) :
    facilityTransitionCost cC cD cE cR cM j l₁ l₂ = cC j l₂ + cM j l₂ := by
  unfold facilityTransitionCost
  split_ifs
  · rfl
  all_goals omega

theorem facilityTransitionCost_close {Facility : Type*} {K : ℕ}
    (cC cD cE cR cM : Facility → Fin (K + 1) → ℝ)
    (j : Facility) {l₁ l₂ : Fin (K + 1)} (hl₁ : 0 < l₁.val) (hl₂ : l₂.val = 0) :
    facilityTransitionCost cC cD cE cR cM j l₁ l₂ = cD j l₁ := by
  unfold facilityTransitionCost
  split_ifs
  · omega
  · rfl
  all_goals omega

theorem facilityTransitionCost_expand {Facility : Type*} {K : ℕ}
    (cC cD cE cR cM : Facility → Fin (K + 1) → ℝ)
    (j : Facility) {l₁ l₂ : Fin (K + 1)} (hl₁ : 0 < l₁.val) (hlt : l₁.val < l₂.val) :
    facilityTransitionCost cC cD cE cR cM j l₁ l₂ =
      cE j ⟨l₂.val - l₁.val, (Nat.sub_le l₂.val l₁.val).trans_lt l₂.isLt⟩ + cM j l₂ := by
  unfold facilityTransitionCost
  split_ifs
  · omega
  · omega
  · rfl
  all_goals omega

theorem facilityTransitionCost_reduce {Facility : Type*} {K : ℕ}
    (cC cD cE cR cM : Facility → Fin (K + 1) → ℝ)
    (j : Facility) {l₁ l₂ : Fin (K + 1)} (hl₂ : 0 < l₂.val) (hlt : l₂.val < l₁.val) :
    facilityTransitionCost cC cD cE cR cM j l₁ l₂ =
      cR j ⟨l₁.val - l₂.val, (Nat.sub_le l₁.val l₂.val).trans_lt l₁.isLt⟩ + cM j l₂ := by
  unfold facilityTransitionCost
  split_ifs
  · omega
  · omega
  · omega
  · rfl
  · omega

@[simp, grind =]
theorem facilityTransitionCost_maintain {Facility : Type*} {K : ℕ}
    (cC cD cE cR cM : Facility → Fin (K + 1) → ℝ) (j : Facility) (l : Fin (K + 1)) :
    facilityTransitionCost cC cD cE cR cM j l l = cM j l := by
  unfold facilityTransitionCost
  split_ifs <;> first | rfl | omega

/-- Combined allocation and relocation cost $c^A_{a, b}$ on `Option Facility` (`none` = depot `0`,
`some j` = facility `j`): new rental `cP` from depot, return `cS` to depot, and inter-facility
relocation cost `cU j j'` between facilities `j` and `j'`. -/
def moduleRelocationCost {Facility : Type*}
    (cP cS : ℝ) (cU : Facility → Facility → ℝ) :
    Option Facility → Option Facility → ℝ
  | none, some _ => cP
  | some _, none => cS
  | some j, some j' => cU j j'
  | none, none => 0

@[simp, grind =]
theorem moduleRelocationCost_rent {Facility : Type*}
    (cP cS : ℝ) (cU : Facility → Facility → ℝ) (j : Facility) :
    moduleRelocationCost cP cS cU none (some j) = cP := rfl

@[simp, grind =]
theorem moduleRelocationCost_return {Facility : Type*}
    (cP cS : ℝ) (cU : Facility → Facility → ℝ) (j : Facility) :
    moduleRelocationCost cP cS cU (some j) none = cS := rfl

@[simp, grind =]
theorem moduleRelocationCost_reloc {Facility : Type*}
    (cP cS : ℝ) (cU : Facility → Facility → ℝ) (j j' : Facility) :
    moduleRelocationCost cP cS cU (some j) (some j') = cU j j' := rfl

@[simp, grind =]
theorem moduleRelocationCost_depot_self {Facility : Type*}
    (cP cS : ℝ) (cU : Facility → Facility → ℝ) :
    moduleRelocationCost cP cS cU none none = 0 := rfl

end PiecewiseCosts

/-! ### 2. DSMMCP parameters, decisions, objective, and PAMSSP constraints -/

section Formulation

/-- Complete problem parameters for the Dynamic Stochastic Modular and Mobile Capacity Planning
(DSMMCP) model over a `T`-stage scenario tree `tree`, demand locations `DemandLoc`, candidate
facilities `Facility` (with `Option Facility` representing $\boldsymbol{J} \cup \{0\}$), and
discrete capacity levels `Level`. -/
@[ext]
structure DSMMCPParams (T : ℕ) (Node DemandLoc Facility Level : Type*)
    [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level] where
  /-- Underlying `T`-stage scenario tree $\boldsymbol{\mathcal{T}}$. -/
  tree : ScenarioTree T Node
  /-- Feasible customer-facility service relation $\boldsymbol{IJ} \subseteq \boldsymbol{I} \times
  \boldsymbol{J}$. -/
  servicePairs : DemandLoc → Facility → Prop
  /-- Feasible module deployment/relocation relation $\boldsymbol{JJ}$ on $\boldsymbol{J} \cup
  \{0\}$. -/
  relocPairs : Option Facility → Option Facility → Prop
  /-- Number of capacity modules $u_{j, l} \in \mathbb{N}$ at facility $j$ under level $l$. -/
  modulesAtLevel : Facility → Level → ℕ
  /-- Initial capacity level $v_j \in \boldsymbol{L}$ of facility $j$ prior to stage $1$. -/
  initLevel : Facility → Level
  /-- Realized customer demand $d_{i, n}$ at demand location $i$ and scenario node $n$. -/
  demand : DemandLoc → Node → ℝ
  /-- Effective throughput rate $k_{j, n}$ per capacity module at facility $j$ and node $n$. -/
  throughput : Facility → Node → ℝ
  /-- Facility capacity-level transition cost $c^F_{j, l_1, l_2, n}$. -/
  capCost : Facility → Level → Level → Node → ℝ
  /-- Module deployment and relocation unit cost $c^A_{a, b, n}$ on $\boldsymbol{J} \cup \{0\}$. -/
  relocCost : Option Facility → Option Facility → Node → ℝ
  /-- Unit demand transportation cost $c^T_{i, j, n}$ from facility $j$ to location $i$. -/
  transCost : DemandLoc → Facility → Node → ℝ
  /-- Unit demand outsourcing penalty cost $c^O_n$ at scenario node $n$. -/
  outsourceCost : Node → ℝ

/-- Multi-stage decision variables $(Y, F, S, X, R)$ of the DSMMCP model across scenario-tree
nodes `Node`, with $F_{a, b, n}, S_{j, n} \in \mathbb{N}$ encoding $\mathbb{Z}_{\ge 0}$
integrality structurally. -/
@[ext]
structure DSMMCPDecision (Node DemandLoc Facility Level : Type*) where
  /-- Binary capacity-level transition variable $Y_{j, l_1, l_2, n}$. -/
  Y : Facility → Level → Level → Node → ℝ
  /-- Nonnegative integer module relocation/rental/return flow $F_{a, b, n} \in \mathbb{N}$. -/
  F : Option Facility → Option Facility → Node → ℕ
  /-- Nonnegative integer number of deployed modules $S_{j, n} \in \mathbb{N}$. -/
  S : Facility → Node → ℕ
  /-- Continuous customer-demand assignment volume $X_{i, j, n} \in \mathbb{R}$. -/
  X : DemandLoc → Facility → Node → ℝ
  /-- Continuous outsourced demand volume $R_{j, n} \in \mathbb{R}$. -/
  R : Facility → Node → ℝ

section ModelDefs

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Net module inflow into facility `j` at node `n` along admissible arcs in `P.relocPairs`. -/
noncomputable def netRelocInflow
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (j : Facility) (n : Node) : ℝ :=
  (∑ a : Option Facility,
      @ite ℝ (P.relocPairs a (some j)) (Classical.propDecidable _) (dec.F a (some j) n : ℝ) 0) -
    (∑ b : Option Facility,
      @ite ℝ (P.relocPairs (some j) b) (Classical.propDecidable _) (dec.F (some j) b n : ℝ) 0)

theorem netRelocInflow_def
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (j : Facility) (n : Node) :
    netRelocInflow P dec j n =
      (∑ a : Option Facility,
          @ite ℝ (P.relocPairs a (some j)) (Classical.propDecidable _)
            (dec.F a (some j) n : ℝ) 0) -
        (∑ b : Option Facility,
          @ite ℝ (P.relocPairs (some j) b) (Classical.propDecidable _)
            (dec.F (some j) b n : ℝ) 0) := rfl

/-- When `P.relocPairs` is symmetric (as in distance-thresholded networks with depot rental and
return), `netRelocInflow` coincides with the single filtered sum
`∑ j' with relocPairs (some j) j', (F j' (some j) n - F (some j) j' n)`. -/
theorem netRelocInflow_eq_filtered_of_symmetric
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hSymm : ∀ a b, P.relocPairs a b → P.relocPairs b a)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (j : Facility) (n : Node) :
    netRelocInflow P dec j n =
      ∑ j' ∈ @Finset.filter (Option Facility) (fun j' ↦ P.relocPairs (some j) j')
          (Classical.decPred _) Finset.univ,
        ((dec.F j' (some j) n : ℝ) - (dec.F (some j) j' n : ℝ)) := by
  rw [netRelocInflow_def, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hiff : P.relocPairs j' (some j) ↔ P.relocPairs (some j) j' :=
      ⟨hSymm j' (some j), hSymm (some j) j'⟩
    by_cases h : P.relocPairs (some j) j'
    · have h' : P.relocPairs j' (some j) := hiff.mpr h
      simp [h, h']
    · have h' : ¬ P.relocPairs j' (some j) := fun hc ↦ h (hiff.mp hc)
      simp [h, h']
  · rw [Finset.sum_filter]

/-- Single-node immediate cost combining facility capacity transition cost, module relocation cost,
customer transportation cost, and outsourcing penalty cost at scenario node `n`. -/
noncomputable def nodeCost
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (n : Node) : ℝ :=
  (∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, P.capCost j l₁ l₂ n * dec.Y j l₁ l₂ n) +
    (∑ a : Option Facility, ∑ b : Option Facility,
      @ite ℝ (P.relocPairs a b) (Classical.propDecidable _)
        (P.relocCost a b n * (dec.F a b n : ℝ)) 0) +
    (∑ i : DemandLoc, ∑ j : Facility,
      @ite ℝ (P.servicePairs i j) (Classical.propDecidable _)
        (P.transCost i j n * dec.X i j n) 0) +
    (∑ j : Facility, P.outsourceCost n * dec.R j n)

theorem nodeCost_def
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) (n : Node) :
    nodeCost P dec n =
      (∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, P.capCost j l₁ l₂ n * dec.Y j l₁ l₂ n) +
        (∑ a : Option Facility, ∑ b : Option Facility,
          @ite ℝ (P.relocPairs a b) (Classical.propDecidable _)
            (P.relocCost a b n * (dec.F a b n : ℝ)) 0) +
        (∑ i : DemandLoc, ∑ j : Facility,
          @ite ℝ (P.servicePairs i j) (Classical.propDecidable _)
            (P.transCost i j n * dec.X i j n) 0) +
        (∑ j : Facility, P.outsourceCost n * dec.R j n) := rfl

/-- Expected multi-period total cost $\sum_{n \in \mathcal{T}} p_n \, \mathrm{nodeCost}(n)$ across
the scenario tree. -/
noncomputable def DSMMCPParams.expectedTotalCost
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) : ℝ :=
  ∑ n : Node, P.tree.prob n * nodeCost P dec n

theorem DSMMCPParams.expectedTotalCost_def
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) :
    P.expectedTotalCost dec = ∑ n : Node, P.tree.prob n * nodeCost P dec n := rfl

/-- Full constraint system of the DSMMCP PAMSSP model under a fixed revision schedule
`w : Fin T → ℝ`. -/
structure DSMMCPParams.IsScheduleFeasible
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (w : Fin T → ℝ)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) : Prop where
  /-- Customer demand satisfaction at every location `i` and node `n`. -/
  demand_sat :
    ∀ i n, P.demand i n ≤
      ∑ j : Facility,
        @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (dec.X i j n) 0
  /-- Facility production plus outsourcing covers assigned customer demand. -/
  cap_outsource :
    ∀ j n,
      (∑ i : DemandLoc,
          @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (dec.X i j n) 0) ≤
        P.throughput j n * (dec.S j n : ℝ) + dec.R j n
  /-- Root-stage module flow conservation from initial capacity level `initLevel j`. -/
  flow_root :
    ∀ j, (dec.S j P.tree.root : ℝ) =
      (P.modulesAtLevel j (P.initLevel j) : ℝ) + netRelocInflow P dec j P.tree.root
  /-- Inter-stage module flow conservation from parent node `tree.parent n` to `n ≠ root`. -/
  flow_step :
    ∀ j n, n ≠ P.tree.root →
      (dec.S j n : ℝ) = (dec.S j (P.tree.parent n) : ℝ) + netRelocInflow P dec j n
  /-- Module count coupling $S_{j, n} = \sum_{l_1, l_2} u_{j, l_2} Y_{j, l_1, l_2, n}$. -/
  modules_link :
    ∀ j n, (dec.S j n : ℝ) =
      ∑ l₁ : Level, ∑ l₂ : Level, (P.modulesAtLevel j l₂ : ℝ) * dec.Y j l₁ l₂ n
  /-- Initial capacity-level transition from `initLevel j` at `tree.root`. -/
  init_transition :
    ∀ j, ∑ l : Level, dec.Y j (P.initLevel j) l P.tree.root = 1
  /-- Consecutive capacity-level conservation between `tree.parent n` and `n ≠ root`. -/
  level_conservation :
    ∀ j l n, n ≠ P.tree.root →
      ∑ l₁ : Level, dec.Y j l₁ l (P.tree.parent n) = ∑ l₂ : Level, dec.Y j l l₂ n
  /-- Exactly one transition pair `(l₁, l₂)` is selected per facility and node. -/
  unique_transition :
    ∀ j n, ∑ l₁ : Level, ∑ l₂ : Level, dec.Y j l₁ l₂ n = 1
  /-- Capacity level changes ($l_1 \neq l_2$) are bounded by the stage revision indicator $w_t$. -/
  revision_bound :
    ∀ j l₁ l₂ n, l₁ ≠ l₂ → dec.Y j l₁ l₂ n ≤ w (P.tree.stage n)
  /-- Binary integrality $Y_{j, l_1, l_2, n} \in \{0, 1\}$. -/
  y_binary :
    ∀ j l₁ l₂ n, IsBinary (dec.Y j l₁ l₂ n)
  /-- Relocation flows vanish outside admissible pairs `relocPairs`. -/
  f_support :
    ∀ a b n, ¬ P.relocPairs a b → dec.F a b n = 0
  /-- Demand assignments vanish outside admissible service pairs `servicePairs`. -/
  x_support :
    ∀ i j n, ¬ P.servicePairs i j → dec.X i j n = 0
  /-- Nonnegativity of demand assignments $X_{i, j, n} \ge 0$. -/
  x_nonneg :
    ∀ i j n, 0 ≤ dec.X i j n
  /-- Nonnegativity of outsourced demand volumes $R_{j, n} \ge 0$. -/
  r_nonneg :
    ∀ j n, 0 ≤ dec.R j n

/-- Feasible set $\mathcal{F}(\boldsymbol{w})$ of DSMMCP decisions under revision schedule `w`. -/
def DSMMCPParams.scheduleFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) :
    Set (DSMMCPDecision Node DemandLoc Facility Level) :=
  {dec | P.IsScheduleFeasible w dec}

@[simp, grind =]
theorem DSMMCPParams.mem_scheduleFeasibleSet_iff
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ)
    (dec : DSMMCPDecision Node DemandLoc Facility Level) :
    dec ∈ P.scheduleFeasibleSet w ↔ P.IsScheduleFeasible w dec := Iff.rfl

/-- Pointwise dominance of revision schedules `w₁ ≤ w₂` enlarges `scheduleFeasibleSet`. -/
theorem DSMMCPParams.scheduleFeasibleSet_mono
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    {w₁ w₂ : Fin T → ℝ} (hw : ∀ t : Fin T, w₁ t ≤ w₂ t) :
    P.scheduleFeasibleSet w₁ ⊆ P.scheduleFeasibleSet w₂ := by
  intro dec hdec
  exact
    { hdec with
      revision_bound := fun j l₁ l₂ n hne ↦
        (hdec.revision_bound j l₁ l₂ n hne).trans (hw (P.tree.stage n)) }

/-! ### 3. Compressed-block nonanticipativity under `w_t = 0` -/

/-- When `w (tree.stage n) = 0`, every off-diagonal transition $Y_{j, l_1, l_2, n}$ ($l_1 \neq l_2$)
vanishes. -/
theorem DSMMCPParams.IsScheduleFeasible.eq_zero_of_stage_no_revision
    {P : DSMMCPParams T Node DemandLoc Facility Level}
    {w : Fin T → ℝ} {dec : DSMMCPDecision Node DemandLoc Facility Level}
    (hFeas : P.IsScheduleFeasible w dec) {n : Node}
    (hw : w (P.tree.stage n) = 0) (j : Facility) {l₁ l₂ : Level} (hne : l₁ ≠ l₂) :
    dec.Y j l₁ l₂ n = 0 := by
  have hle : dec.Y j l₁ l₂ n ≤ 0 := hw ▸ hFeas.revision_bound j l₁ l₂ n hne
  have hge : 0 ≤ dec.Y j l₁ l₂ n := (hFeas.y_binary j l₁ l₂ n).nonneg
  exact le_antisymm hle hge

/-- When `w (tree.stage n) = 0` at a non-root node `n`, the diagonal entry $Y_{j, l, l, n}$ equals
the parent node's active-level indicator $\sum_{l_1} Y_{j, l_1, l, a(n)}$, and the active-level
indicator at `n` coincides with that of `parent n`. -/
theorem DSMMCPParams.IsScheduleFeasible.diag_eq_parent_activeLevel_of_no_revision
    {P : DSMMCPParams T Node DemandLoc Facility Level}
    {w : Fin T → ℝ} {dec : DSMMCPDecision Node DemandLoc Facility Level}
    (hFeas : P.IsScheduleFeasible w dec) {n : Node} (hn : n ≠ P.tree.root)
    (hw : w (P.tree.stage n) = 0) (j : Facility) (l : Level) :
    dec.Y j l l n = ∑ l₁ : Level, dec.Y j l₁ l (P.tree.parent n) ∧
      (∑ l₁ : Level, dec.Y j l₁ l n) = ∑ l₁ : Level, dec.Y j l₁ l (P.tree.parent n) := by
  classical
  have hRow : ∑ l₂ : Level, dec.Y j l l₂ n = dec.Y j l l n := by
    rw [Finset.sum_eq_single l]
    · intro l₂ _ hne
      exact hFeas.eq_zero_of_stage_no_revision hw j hne.symm
    · intro hnot
      exact (hnot (Finset.mem_univ l)).elim
  have hCol : ∑ l₁ : Level, dec.Y j l₁ l n = dec.Y j l l n := by
    rw [Finset.sum_eq_single l]
    · intro l₁ _ hne
      exact hFeas.eq_zero_of_stage_no_revision hw j hne
    · intro hnot
      exact (hnot (Finset.mem_univ l)).elim
  have hCons := hFeas.level_conservation j l n hn
  exact ⟨hRow.symm.trans hCons.symm, hCol.trans (hRow.symm.trans hCons.symm)⟩

/-- When `w (tree.stage n) = 0` at a non-root node `n`, the deployed module count $S_{j, n}$
inherits the parent module count $S_{j, a(n)}$ without change. -/
theorem DSMMCPParams.IsScheduleFeasible.modules_eq_parent_of_no_revision
    {P : DSMMCPParams T Node DemandLoc Facility Level}
    {w : Fin T → ℝ} {dec : DSMMCPDecision Node DemandLoc Facility Level}
    (hFeas : P.IsScheduleFeasible w dec) {n : Node} (hn : n ≠ P.tree.root)
    (hw : w (P.tree.stage n) = 0) (j : Facility) :
    dec.S j n = dec.S j (P.tree.parent n) := by
  classical
  have hCast : (dec.S j n : ℝ) = (dec.S j (P.tree.parent n) : ℝ) := by
    rw [hFeas.modules_link j n, hFeas.modules_link j (P.tree.parent n), Finset.sum_comm]
    nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hCol : ∑ l₁ : Level, dec.Y j l₁ l₂ n = ∑ l₁ : Level, dec.Y j l₁ l₂ (P.tree.parent n) :=
      (hFeas.diag_eq_parent_activeLevel_of_no_revision hn hw j l₂).2
    rw [hCol]
  exact_mod_cast hCast

/-! ### 4. Complete continuous recourse and lower-boundedness -/

/-- Every customer location is reachable from at least one candidate facility in `servicePairs`. -/
def DSMMCPParams.HasCompleteServiceCoverage
    (P : DSMMCPParams T Node DemandLoc Facility Level) : Prop :=
  ∀ i : DemandLoc, ∃ j : Facility, P.servicePairs i j

/-- Nonnegativity of variable relocation, transportation, and outsourcing unit costs. -/
def DSMMCPParams.HasNonnegVariableCosts
    (P : DSMMCPParams T Node DemandLoc Facility Level) : Prop :=
  (∀ a b n, 0 ≤ P.relocCost a b n) ∧
    (∀ i j n, 0 ≤ P.transCost i j n) ∧
    (∀ n, 0 ≤ P.outsourceCost n)

/-- Stationary-capacity continuous-recourse policy keeping every facility at `initLevel j` with
zero module relocations (`F = 0`), assigning each customer's positive demand to a reachable
facility, and covering any capacity shortfall via outsourcing `R`. -/
noncomputable def DSMMCPParams.stationaryOutsourcingDecision
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage) :
    DSMMCPDecision Node DemandLoc Facility Level := by
  classical
  let chosenFac : DemandLoc → Facility := fun i ↦ (hCov i).choose
  let Xval : DemandLoc → Facility → Node → ℝ :=
    fun i j n ↦ if j = chosenFac i then max (P.demand i n) 0 else 0
  exact
    { Y := fun j l₁ l₂ _ ↦ if l₁ = P.initLevel j ∧ l₂ = P.initLevel j then 1 else 0
      F := fun _ _ _ ↦ 0
      S := fun j _ ↦ P.modulesAtLevel j (P.initLevel j)
      X := Xval
      R := fun j n ↦
        max 0 ((∑ i : DemandLoc,
          @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (Xval i j n) 0) -
          P.throughput j n * (P.modulesAtLevel j (P.initLevel j) : ℝ)) }

/-- Complete continuous recourse: whenever every demand location has at least one serving facility,
`stationaryOutsourcingDecision` is feasible under any nonnegative revision schedule `w ≥ 0`. -/
theorem DSMMCPParams.isScheduleFeasible_stationaryOutsourcingDecision
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) :
    P.IsScheduleFeasible w (P.stationaryOutsourcingDecision hCov) := by
  classical
  set dec := P.stationaryOutsourcingDecision hCov
  let chosenFac : DemandLoc → Facility := fun i ↦ (hCov i).choose
  have hChosen (i : DemandLoc) : P.servicePairs i (chosenFac i) := (hCov i).choose_spec
  have hX (i : DemandLoc) (j : Facility) (n : Node) :
      dec.X i j n = if j = chosenFac i then max (P.demand i n) 0 else 0 := rfl
  have hY (j : Facility) (l₁ l₂ : Level) (n : Node) :
      dec.Y j l₁ l₂ n = if l₁ = P.initLevel j ∧ l₂ = P.initLevel j then 1 else 0 := rfl
  refine
    { demand_sat := fun i n ↦ ?_
      cap_outsource := fun j n ↦ ?_
      flow_root := fun j ↦ ?_
      flow_step := fun j n _ ↦ ?_
      modules_link := fun j n ↦ ?_
      init_transition := fun j ↦ ?_
      level_conservation := fun j l n _ ↦ ?_
      unique_transition := fun j n ↦ ?_
      revision_bound := fun j l₁ l₂ n hne ↦ ?_
      y_binary := fun j l₁ l₂ n ↦ ?_
      f_support := fun _ _ _ _ ↦ rfl
      x_support := fun i j n hnot ↦ ?_
      x_nonneg := fun i j n ↦ ?_
      r_nonneg := fun j n ↦ le_max_left 0 _ }
  · have hSingle :
        (∑ j : Facility,
            @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (dec.X i j n) 0) =
          max (P.demand i n) 0 := by
      rw [Finset.sum_eq_single (chosenFac i)]
      · have hServ : P.servicePairs i (chosenFac i) := hChosen i
        simp [hX, hServ]
      · intro j _ hj
        simp [hX, hj]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hSingle]
    exact le_max_left _ _
  · have hR :
        (∑ i : DemandLoc,
            @ite ℝ (P.servicePairs i j) (Classical.propDecidable _) (dec.X i j n) 0) -
          P.throughput j n * (dec.S j n : ℝ) ≤ dec.R j n :=
      le_max_right 0 _
    linarith
  · simp [netRelocInflow_def, dec, DSMMCPParams.stationaryOutsourcingDecision]
  · simp [netRelocInflow_def, dec, DSMMCPParams.stationaryOutsourcingDecision]
  · have hOuter :
        (∑ l₁ : Level, ∑ l₂ : Level, (P.modulesAtLevel j l₂ : ℝ) * dec.Y j l₁ l₂ n) =
          (P.modulesAtLevel j (P.initLevel j) : ℝ) := by
      rw [Finset.sum_eq_single (P.initLevel j)]
      · rw [Finset.sum_eq_single (P.initLevel j)]
        · simp [hY]
        · intro l₂ _ hl₂
          simp [hY, hl₂]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · intro l₁ _ hl₁
        refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
        simp [hY, hl₁]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hOuter]
    rfl
  · rw [Finset.sum_eq_single (P.initLevel j)]
    · simp [hY]
    · intro l _ hl
      simp [hY, hl]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · by_cases hl : l = P.initLevel j
    · subst hl
      have hL : (∑ l₁ : Level, dec.Y j l₁ (P.initLevel j) (P.tree.parent n)) = 1 := by
        rw [Finset.sum_eq_single (P.initLevel j)]
        · simp [hY]
        · intro l₁ _ hl₁
          simp [hY, hl₁]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      have hR : (∑ l₂ : Level, dec.Y j (P.initLevel j) l₂ n) = 1 := by
        rw [Finset.sum_eq_single (P.initLevel j)]
        · simp [hY]
        · intro l₂ _ hl₂
          simp [hY, hl₂]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      rw [hL, hR]
    · have hL : (∑ l₁ : Level, dec.Y j l₁ l (P.tree.parent n)) = 0 :=
        Finset.sum_eq_zero fun l₁ _ ↦ by simp [hY, hl]
      have hR : (∑ l₂ : Level, dec.Y j l l₂ n) = 0 :=
        Finset.sum_eq_zero fun l₂ _ ↦ by simp [hY, hl]
      rw [hL, hR]
  · rw [Finset.sum_eq_single (P.initLevel j)]
    · rw [Finset.sum_eq_single (P.initLevel j)]
      · simp [hY]
      · intro l₂ _ hl₂
        simp [hY, hl₂]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    · intro l₁ _ hl₁
      exact Finset.sum_eq_zero fun l₂ _ ↦ by simp [hY, hl₁]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · have hZero : dec.Y j l₁ l₂ n = 0 := by
      rw [hY, ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact (hne rfl).elim
    rw [hZero]
    exact hw (P.tree.stage n)
  · rw [hY]
    split_ifs
    · exact isBinary_one
    · exact isBinary_zero
  · rw [hX, ite_eq_right_iff]
    rintro rfl
    exact (hnot (hChosen i)).elim
  · rw [hX]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl

/-- Under `HasCompleteServiceCoverage`, `scheduleFeasibleSet P w` is nonempty for every nonnegative
revision schedule `w ≥ 0`. -/
theorem DSMMCPParams.scheduleFeasibleSet_nonempty
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage)
    {w : Fin T → ℝ} (hw : ∀ t : Fin T, 0 ≤ w t) :
    (P.scheduleFeasibleSet w).Nonempty :=
  ⟨P.stationaryOutsourcingDecision hCov, P.isScheduleFeasible_stationaryOutsourcingDecision hCov hw⟩

/-- Under `HasNonnegVariableCosts`, `expectedTotalCost P` is bounded below across all feasible
decisions under any revision schedule `w` (with explicit lower bound summing `- |capCost|`). -/
theorem DSMMCPParams.bddBelow_expectedTotalCost_of_nonnegVariableCosts
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCost : P.HasNonnegVariableCosts)
    (S : Set (DSMMCPDecision Node DemandLoc Facility Level))
    (hBin : ∀ dec ∈ S, (∀ j l₁ l₂ n, IsBinary (dec.Y j l₁ l₂ n)) ∧
      (∀ i j n, 0 ≤ dec.X i j n) ∧ (∀ j n, 0 ≤ dec.R j n)) :
    BddBelow (P.expectedTotalCost '' S) := by
  let B : ℝ :=
    -(∑ n : Node, P.tree.prob n *
      ∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, |P.capCost j l₁ l₂ n|)
  refine ⟨B, ?_⟩
  rintro _ ⟨dec, hdec, rfl⟩
  obtain ⟨hYBin, hX0, hR0⟩ := hBin dec hdec
  obtain ⟨hReloc, hTrans, hOut⟩ := hCost
  rw [DSMMCPParams.expectedTotalCost_def]
  have hB : B = ∑ n : Node, P.tree.prob n *
      (-(∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, |P.capCost j l₁ l₂ n|)) := by
    simp [B, mul_neg, Finset.sum_neg_distrib]
  rw [hB]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (P.tree.prob_nonneg n)
  rw [nodeCost_def]
  have hCapGe :
      -(∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, |P.capCost j l₁ l₂ n|) ≤
        ∑ j : Facility, ∑ l₁ : Level, ∑ l₂ : Level, P.capCost j l₁ l₂ n * dec.Y j l₁ l₂ n := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l₁ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l₂ _ ↦ ?_
    rcases (isBinary_iff _).mp (hYBin j l₁ l₂ n) with h0 | h1
    · rw [h0, mul_zero]
      linarith [abs_nonneg (P.capCost j l₁ l₂ n)]
    · rw [h1, mul_one]
      exact neg_abs_le (P.capCost j l₁ l₂ n)
  have hRelGe :
      0 ≤ ∑ a : Option Facility, ∑ b : Option Facility,
        @ite ℝ (P.relocPairs a b) (Classical.propDecidable _)
          (P.relocCost a b n * (dec.F a b n : ℝ)) 0 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
      split_ifs
      · exact mul_nonneg (hReloc a b n) (Nat.cast_nonneg _)
      · exact le_rfl
  have hTrGe :
      0 ≤ ∑ i : DemandLoc, ∑ j : Facility,
        @ite ℝ (P.servicePairs i j) (Classical.propDecidable _)
          (P.transCost i j n * dec.X i j n) 0 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact mul_nonneg (hTrans i j n) (hX0 i j n)
      · exact le_rfl
  have hOutGe : 0 ≤ ∑ j : Facility, P.outsourceCost n * dec.R j n :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hOut n) (hR0 j n)
  linarith

end ModelDefs

/-! ### 5. Revision schedules, TSSP/PAMSSP/MSSP feasible sets, and Proposition 3.1 -/

/-- Admissible revision schedules $\mathcal{W}(a) = \{w \in \{0, 1\}^T : w_1 = 1,\ \sum_t w_t \le
a\}$ allowing at most `a` capacity revisions over the `T`-stage horizon. -/
def revisionSchedules (T a : ℕ) [NeZero T] : Set (Fin T → ℝ) :=
  {w | IsBinaryVec w ∧ w 0 = 1 ∧ ∑ t : Fin T, w t ≤ (a : ℝ)}

@[simp, grind =]
theorem mem_revisionSchedules_iff {T a : ℕ} [NeZero T] {w : Fin T → ℝ} :
    w ∈ revisionSchedules T a ↔ IsBinaryVec w ∧ w 0 = 1 ∧ ∑ t : Fin T, w t ≤ (a : ℝ) :=
  Iff.rfl

/-- Canonical two-stage revision schedule $w^{\mathsf{TSSP}} = (1, 0, \dots, 0)$ allowing capacity
selection only at stage `0` (period $1$). -/
def tsspSchedule (T : ℕ) [NeZero T] : Fin T → ℝ :=
  fun t ↦ if t = 0 then 1 else 0

/-- Canonical fully adaptive multistage revision schedule $w^{\mathsf{MSSP}} = (1, 1, \dots, 1)$
allowing capacity revisions at every stage. -/
def msspSchedule (T : ℕ) : Fin T → ℝ :=
  fun _ ↦ 1

/-- Increasing the revision budget `a₁ ≤ a₂` enlarges `revisionSchedules T`. -/
theorem revisionSchedules_mono {T a₁ a₂ : ℕ} [NeZero T] (ha : a₁ ≤ a₂) :
    revisionSchedules T a₁ ⊆ revisionSchedules T a₂ := by
  rintro w ⟨hBin, hw0, hSum⟩
  exact ⟨hBin, hw0, hSum.trans (Nat.cast_le.mpr ha)⟩

/-- `tsspSchedule T` belongs to `revisionSchedules T a` for every `1 ≤ a`. -/
theorem tsspSchedule_mem_revisionSchedules {T a : ℕ} [NeZero T] (ha : 1 ≤ a) :
    tsspSchedule T ∈ revisionSchedules T a := by
  refine ⟨fun t ↦ ?_, by simp [tsspSchedule], ?_⟩
  · dsimp [tsspSchedule]
    split_ifs
    · exact isBinary_one
    · exact isBinary_zero
  · have hSum : (∑ t : Fin T, tsspSchedule T t) = 1 := by
      simp [tsspSchedule]
    rw [hSum]
    exact_mod_cast ha

/-- With revision budget `a = 1`, `tsspSchedule T` is the unique admissible revision schedule:
$\mathcal{W}(1) = \{w^{\mathsf{TSSP}}\}$. -/
theorem revisionSchedules_one_eq_singleton (T : ℕ) [NeZero T] :
    revisionSchedules T 1 = {tsspSchedule T} := by
  ext w
  simp only [mem_revisionSchedules_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hEq ↦ hEq ▸ tsspSchedule_mem_revisionSchedules (T := T) le_rfl⟩
  rintro ⟨hBin, hw0, hSum⟩
  ext t
  by_cases ht : t = 0
  · subst ht
    simpa [tsspSchedule] using hw0
  · dsimp [tsspSchedule]
    rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    have hSplit :
        (∑ s : Fin T, w s) = w 0 + ∑ s ∈ Finset.univ.erase 0, w s := by
      rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ 0)]
    have hNonneg : ∀ s ∈ Finset.univ.erase (0 : Fin T), 0 ≤ w s :=
      fun s _ ↦ (hBin s).nonneg
    have hRestZero : ∑ s ∈ Finset.univ.erase (0 : Fin T), w s ≤ 0 := by
      rw [Nat.cast_one] at hSum
      linarith [hSum, hSplit, hw0]
    have htMem : t ∈ Finset.univ.erase (0 : Fin T) := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩
    have hwtLe : w t ≤ ∑ s ∈ Finset.univ.erase (0 : Fin T), w s :=
      Finset.single_le_sum hNonneg htMem
    exact le_antisymm (hwtLe.trans hRestZero) (hBin t).nonneg

/-- `msspSchedule T` belongs to `revisionSchedules T T`. -/
theorem msspSchedule_mem_revisionSchedules_top (T : ℕ) [NeZero T] :
    msspSchedule T ∈ revisionSchedules T T := by
  refine ⟨fun _ ↦ isBinary_one, rfl, ?_⟩
  simp [msspSchedule]

section Adaptivity

variable {T : ℕ} {Node DemandLoc Facility Level : Type*}
  [NeZero T] [Fintype Node] [Fintype DemandLoc] [Fintype Facility] [Fintype Level]

/-- Partially adaptive feasible set $\mathcal{F}^{\mathsf{PAMSSP}}(a) = \bigcup_{w \in
\mathcal{W}(a)} \mathcal{F}(w)$. -/
def DSMMCPParams.pamsspFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) (a : ℕ) :
    Set (DSMMCPDecision Node DemandLoc Facility Level) :=
  ⋃ w ∈ revisionSchedules T a, P.scheduleFeasibleSet w

/-- Two-stage static feasible set $\mathcal{F}^{\mathsf{TSSP}} = \mathcal{F}(w^{\mathsf{TSSP}})$.
-/
def DSMMCPParams.tsspFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) :
    Set (DSMMCPDecision Node DemandLoc Facility Level) :=
  P.scheduleFeasibleSet (tsspSchedule T)

/-- Fully adaptive multistage feasible set $\mathcal{F}^{\mathsf{MSSP}} =
\mathcal{F}(w^{\mathsf{MSSP}})$. -/
def DSMMCPParams.msspFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) :
    Set (DSMMCPDecision Node DemandLoc Facility Level) :=
  P.scheduleFeasibleSet (msspSchedule T)

/-- Endpoint identity $\mathcal{F}^{\mathsf{PAMSSP}}(1) = \mathcal{F}^{\mathsf{TSSP}}$. -/
theorem DSMMCPParams.pamsspFeasibleSet_one_eq_tsspFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) :
    P.pamsspFeasibleSet 1 = P.tsspFeasibleSet := by
  simp [DSMMCPParams.pamsspFeasibleSet, DSMMCPParams.tsspFeasibleSet,
    revisionSchedules_one_eq_singleton]

/-- Endpoint identity $\mathcal{F}^{\mathsf{PAMSSP}}(T) = \mathcal{F}^{\mathsf{MSSP}}$. -/
theorem DSMMCPParams.pamsspFeasibleSet_top_eq_msspFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level) :
    P.pamsspFeasibleSet T = P.msspFeasibleSet := by
  apply Set.Subset.antisymm
  · intro dec hdec
    simp only [DSMMCPParams.pamsspFeasibleSet, Set.mem_iUnion] at hdec
    rcases hdec with ⟨w, ⟨hBin, _, _⟩, hFeas⟩
    exact P.scheduleFeasibleSet_mono (fun t ↦ (hBin t).le_one) hFeas
  · intro dec hdec
    simp only [DSMMCPParams.pamsspFeasibleSet, Set.mem_iUnion]
    exact ⟨msspSchedule T, msspSchedule_mem_revisionSchedules_top T, hdec⟩

/-- Monotonicity of PAMSSP feasible sets: $a_1 \le a_2 \implies \mathcal{F}^{\mathsf{PAMSSP}}(a_1)
\subseteq \mathcal{F}^{\mathsf{PAMSSP}}(a_2)$. -/
theorem DSMMCPParams.pamsspFeasibleSet_mono
    (P : DSMMCPParams T Node DemandLoc Facility Level) {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    P.pamsspFeasibleSet a₁ ⊆ P.pamsspFeasibleSet a₂ := by
  intro dec hdec
  simp only [DSMMCPParams.pamsspFeasibleSet, Set.mem_iUnion] at hdec ⊢
  rcases hdec with ⟨w, hw, hFeas⟩
  exact ⟨w, revisionSchedules_mono ha hw, hFeas⟩

/-- Full feasible-set nesting $\mathcal{F}^{\mathsf{TSSP}} \subseteq
\mathcal{F}^{\mathsf{PAMSSP}}(a_1) \subseteq \mathcal{F}^{\mathsf{PAMSSP}}(a_2) \subseteq
\mathcal{F}^{\mathsf{MSSP}}$ for $1 \le a_1 \le a_2 \le T$. -/
theorem DSMMCPParams.tssp_subset_pamssp_subset_mssp
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂T : a₂ ≤ T) :
    P.tsspFeasibleSet ⊆ P.pamsspFeasibleSet a₁ ∧
      P.pamsspFeasibleSet a₁ ⊆ P.pamsspFeasibleSet a₂ ∧
      P.pamsspFeasibleSet a₂ ⊆ P.msspFeasibleSet := by
  refine ⟨?_, P.pamsspFeasibleSet_mono ha₁₂, ?_⟩
  · rw [← P.pamsspFeasibleSet_one_eq_tsspFeasibleSet]
    exact P.pamsspFeasibleSet_mono ha₁
  · rw [← P.pamsspFeasibleSet_top_eq_msspFeasibleSet]
    exact P.pamsspFeasibleSet_mono ha₂T

/-- Under TSSP (`dec ∈ P.tsspFeasibleSet`), every node `n` in the scenario tree inherits the exact
active capacity-level indicator and module count of `tree.root`. -/
theorem DSMMCPParams.tssp_activeLevel_eq_root
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    {dec : DSMMCPDecision Node DemandLoc Facility Level}
    (hFeas : dec ∈ P.tsspFeasibleSet) (j : Facility) (n : Node) :
    (∀ l : Level, (∑ l₁ : Level, dec.Y j l₁ l n) = ∑ l₁ : Level, dec.Y j l₁ l P.tree.root) ∧
      dec.S j n = dec.S j P.tree.root := by
  have hFeas' : P.IsScheduleFeasible (tsspSchedule T) dec := hFeas
  suffices ∀ k : ℕ, ∀ m : Node, (P.tree.stage m).val = k →
      (∀ l : Level, (∑ l₁ : Level, dec.Y j l₁ l m) = ∑ l₁ : Level, dec.Y j l₁ l P.tree.root) ∧
        dec.S j m = dec.S j P.tree.root from
    this (P.tree.stage n).val n rfl
  intro k
  induction k with
  | zero =>
    intro m hm
    have h0 : P.tree.stage m = 0 := by ext; exact hm
    rw [(P.tree.stage_eq_zero_iff m).mp h0]
    exact ⟨fun _ ↦ rfl, rfl⟩
  | succ k ih =>
    intro m hm
    have hmNe : m ≠ P.tree.root := by
      intro hRoot
      rw [hRoot, P.tree.stage_root, Fin.val_zero] at hm
      omega
    have hStNe : P.tree.stage m ≠ 0 := fun h0 ↦ hmNe ((P.tree.stage_eq_zero_iff m).mp h0)
    have hw0 : tsspSchedule T (P.tree.stage m) = 0 := by simp [tsspSchedule, hStNe]
    have hParStage : (P.tree.stage (P.tree.parent m)).val = k := by
      have hp := P.tree.stage_parent m hmNe
      omega
    obtain ⟨ihY, ihS⟩ := ih (P.tree.parent m) hParStage
    refine ⟨fun l ↦ ?_, (hFeas'.modules_eq_parent_of_no_revision hmNe hw0 j).trans ihS⟩
    exact (hFeas'.diag_eq_parent_activeLevel_of_no_revision hmNe hw0 j l).2.trans (ihY l)

/-- Under `HasNonnegVariableCosts`, `expectedTotalCost P` is bounded below on `msspFeasibleSet P`.
-/
theorem DSMMCPParams.bddBelow_expectedTotalCost_msspFeasibleSet
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCost : P.HasNonnegVariableCosts) :
    BddBelow (P.expectedTotalCost '' P.msspFeasibleSet) :=
  P.bddBelow_expectedTotalCost_of_nonnegVariableCosts hCost P.msspFeasibleSet
    fun _ hdec ↦ ⟨hdec.y_binary, hdec.x_nonneg, hdec.r_nonneg⟩

/-- Optimal value $z^*(\boldsymbol{w})$ of DSMMCP under a fixed revision schedule `w`. -/
noncomputable def DSMMCPParams.zFixedSchedule
    (P : DSMMCPParams T Node DemandLoc Facility Level) (w : Fin T → ℝ) : ℝ :=
  sInf (P.expectedTotalCost '' P.scheduleFeasibleSet w)

/-- Optimal value $z^{\mathsf{PAMSSP}}(a)$ of the partially adaptive model with at most `a`
revision points. -/
noncomputable def DSMMCPParams.zPAMSSP
    (P : DSMMCPParams T Node DemandLoc Facility Level) (a : ℕ) : ℝ :=
  sInf (P.expectedTotalCost '' P.pamsspFeasibleSet a)

/-- Optimal value $z^{\mathsf{TSSP}}$ of the two-stage static model. -/
noncomputable def DSMMCPParams.zTSSP
    (P : DSMMCPParams T Node DemandLoc Facility Level) : ℝ :=
  sInf (P.expectedTotalCost '' P.tsspFeasibleSet)

/-- Optimal value $z^{\mathsf{MSSP}}$ of the fully adaptive multistage model. -/
noncomputable def DSMMCPParams.zMSSP
    (P : DSMMCPParams T Node DemandLoc Facility Level) : ℝ :=
  sInf (P.expectedTotalCost '' P.msspFeasibleSet)

/-- Endpoint value identity $z^{\mathsf{PAMSSP}}(1) = z^{\mathsf{TSSP}}$. -/
@[simp, grind =]
theorem DSMMCPParams.zPAMSSP_one_eq_zTSSP
    (P : DSMMCPParams T Node DemandLoc Facility Level) :
    P.zPAMSSP 1 = P.zTSSP := by
  rw [DSMMCPParams.zPAMSSP, DSMMCPParams.zTSSP, P.pamsspFeasibleSet_one_eq_tsspFeasibleSet]

/-- Endpoint value identity $z^{\mathsf{PAMSSP}}(T) = z^{\mathsf{MSSP}}$. -/
@[simp, grind =]
theorem DSMMCPParams.zPAMSSP_top_eq_zMSSP
    (P : DSMMCPParams T Node DemandLoc Facility Level) :
    P.zPAMSSP T = P.zMSSP := by
  rw [DSMMCPParams.zPAMSSP, DSMMCPParams.zMSSP, P.pamsspFeasibleSet_top_eq_msspFeasibleSet]

/-- Monotone Value of Partial Adaptivity (general feasibility/boundedness form): for any integers
$1 \le a_1 \le a_2 \le T$, $z^{\mathsf{MSSP}} \le z^{\mathsf{PAMSSP}}(a_2) \le
z^{\mathsf{PAMSSP}}(a_1) \le z^{\mathsf{TSSP}}$. -/
theorem DSMMCPParams.zMSSP_le_zPAMSSP_le_zTSSP_of_feas
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hFeas : P.tsspFeasibleSet.Nonempty)
    (hBdd : BddBelow (P.expectedTotalCost '' P.msspFeasibleSet))
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂T : a₂ ≤ T) :
    P.zMSSP ≤ P.zPAMSSP a₂ ∧ P.zPAMSSP a₂ ≤ P.zPAMSSP a₁ ∧ P.zPAMSSP a₁ ≤ P.zTSSP := by
  obtain ⟨hSub₁, hSub₁₂, hSub₂⟩ := P.tssp_subset_pamssp_subset_mssp ha₁ ha₁₂ ha₂T
  have hNe₁ : (P.pamsspFeasibleSet a₁).Nonempty := hFeas.mono hSub₁
  have hNe₂ : (P.pamsspFeasibleSet a₂).Nonempty := hNe₁.mono hSub₁₂
  have hBdd₂ : BddBelow (P.expectedTotalCost '' P.pamsspFeasibleSet a₂) :=
    hBdd.mono (Set.image_mono hSub₂)
  have hBdd₁ : BddBelow (P.expectedTotalCost '' P.pamsspFeasibleSet a₁) :=
    hBdd₂.mono (Set.image_mono hSub₁₂)
  refine ⟨?_, ?_, ?_⟩
  · exact csInf_le_csInf hBdd (hNe₂.image _) (Set.image_mono hSub₂)
  · exact csInf_le_csInf hBdd₂ (hNe₁.image _) (Set.image_mono hSub₁₂)
  · exact csInf_le_csInf hBdd₁ (hFeas.image _) (Set.image_mono hSub₁)

/-- Monotone Value of Partial Adaptivity under standard DSMMCP service coverage and nonnegative
variable costs: for any integers $1 \le a_1 \le a_2 \le T$,
$z^{\mathsf{MSSP}} \le z^{\mathsf{PAMSSP}}(a_2) \le z^{\mathsf{PAMSSP}}(a_1) \le
z^{\mathsf{TSSP}}$. -/
theorem DSMMCPParams.zMSSP_le_zPAMSSP_le_zTSSP
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage)
    (hCost : P.HasNonnegVariableCosts)
    {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂T : a₂ ≤ T) :
    P.zMSSP ≤ P.zPAMSSP a₂ ∧ P.zPAMSSP a₂ ≤ P.zPAMSSP a₁ ∧ P.zPAMSSP a₁ ≤ P.zTSSP := by
  have hw0 : ∀ t : Fin T, 0 ≤ tsspSchedule T t := fun t ↦ by
    dsimp [tsspSchedule]; split_ifs <;> norm_num
  exact P.zMSSP_le_zPAMSSP_le_zTSSP_of_feas
    (P.scheduleFeasibleSet_nonempty hCov hw0)
    (P.bddBelow_expectedTotalCost_msspFeasibleSet hCost)
    ha₁ ha₁₂ ha₂T

/-- Marginal value of an additional revision point: for any $1 \le a < T$,
$z^{\mathsf{PAMSSP}}(a) - z^{\mathsf{PAMSSP}}(a + 1) \ge 0$. -/
theorem DSMMCPParams.zPAMSSP_sub_succ_nonneg
    (P : DSMMCPParams T Node DemandLoc Facility Level)
    (hCov : P.HasCompleteServiceCoverage)
    (hCost : P.HasNonnegVariableCosts)
    {a : ℕ} (ha₁ : 1 ≤ a) (haT : a < T) :
    0 ≤ P.zPAMSSP a - P.zPAMSSP (a + 1) := by
  have hChain := P.zMSSP_le_zPAMSSP_le_zTSSP hCov hCost ha₁ (Nat.le_succ a) haT
  linarith [hChain.2.1]

end Adaptivity

end Formulation

end

end Papers.arxiv_2601_11107
